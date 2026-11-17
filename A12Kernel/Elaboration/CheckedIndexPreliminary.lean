module

public import A12Kernel.Elaboration.CheckedGroupPresence
public import A12Kernel.Elaboration.CheckedRequired
public import A12Kernel.Elaboration.StarPath
public import A12Kernel.Semantics.RepetitionNotUnique

public section

/-! # Checked full and partial generated-preliminary findings

This boundary derives generated index mandatory and uniqueness findings from one immutable checked document. One declaration/row/cell eligibility projection stages an Enumeration S-value in the full validation view, and in a computation call where that call's own non-repeatable check fires, and turns the same address into cause-free silent unavailability in partial validation. The partial view selects index candidates before duplicate construction and combines the generated required evaluator without merging their roles. An empty ordinary required field remains computation-ignored, while an empty index key carries `indexRequired`, which a computation reading it treats as poison and reports among its formal operand errors.
-/

namespace A12Kernel

inductive IndexPreliminaryKind where
  | mandatory
  | unique
  deriving Repr, DecidableEq

namespace IndexPreliminaryKind

def cause : IndexPreliminaryKind → FormalCause
  | .mandatory => .indexRequired
  | .unique => .duplicateIndex

def verdict : IndexPreliminaryKind → Verdict
  | .mandatory => .fired .omission
  | .unique => .fired .value

def errorCode : IndexPreliminaryKind → String
  | .mandatory => "mandatoryField"
  | .unique => "uniqueIndex"

end IndexPreliminaryKind

structure IndexPreliminaryFinding where
  address : CellAddr
  kind : IndexPreliminaryKind
  deriving Repr, DecidableEq

/-- One model-certified stored default injected only into a validation-stage view. It is not a physical document cell. -/
structure CheckedIndexDefault where
  address : CellAddr
  stored : String
  deriving Repr, DecidableEq

inductive CheckedIndexPreliminaryError where
  | document (error : CheckedDocumentError)
  | model (error : ResolveError)
  | required (error : CheckedRequiredError)
  | unknownRelevantEntity (path : List String)
  | relevantIndexArity (path : List String) (expected actual : Nat)
  | zeroRelevantIndex (path : List String) (position : Nat)
  | nonRelevantAddress (address : CellAddr)
  | missingStoredValue (address : CellAddr)
  | incoherentValueKind (address : CellAddr)
  deriving Repr, DecidableEq

/-- A preliminary's defaults and findings filed by address. -/
structure PreliminaryTables where
  slots : Nat
  defaults : Array (List CheckedIndexDefault)
  findings : Array (List IndexPreliminaryFinding)

def PreliminaryTables.of (defaulted : List CheckedIndexDefault) (findings : List IndexPreliminaryFinding) :
    PreliminaryTables :=
  let slots := defaulted.length + findings.length + 1
  { slots
    defaults := slotted slots (·.address.slotKey) defaulted
    findings := slotted slots (·.address.slotKey) findings }

/-- The default staged at `address`, read from its slot. -/
def PreliminaryTables.defaultAt? (tables : PreliminaryTables) (address : CellAddr) : Option CheckedIndexDefault :=
  (tables.defaults.getD (address.slotKey % tables.slots) []).find? fun defaulted => defaulted.address == address

theorem PreliminaryTables.defaultAt?_of (defaulted : List CheckedIndexDefault)
    (findings : List IndexPreliminaryFinding) (address : CellAddr) :
    (PreliminaryTables.of defaulted findings).defaultAt? address =
      defaulted.find? fun input => input.address == address := by
  unfold PreliminaryTables.defaultAt? PreliminaryTables.of
  dsimp only
  simp only [← List.head?_filter]
  rw [slotted_filter _ _ _ (Nat.succ_pos _) (fun _ same => by rw [beq_iff_eq.mp same])]

def CheckedIndexDefault.cell (defaulted : CheckedIndexDefault) :
    CheckedCell :=
  checkAdmittedRawCell (.parsed (.enum defaulted.stored))

/-- The cells a preliminary's view places: each document cell with its staged default and finding, each
default the document holds no cell for, and an absent cell for each finding placed nowhere else. Defaults
and findings are read through `tables`, which `CheckedIndexPreliminary` files once from the same lists, and
a list that holds nothing is answered before hashing an address. -/
def preliminaryPlacements (base : CheckedDocument model) (defaulted : List CheckedIndexDefault)
    (findings : List IndexPreliminaryFinding) (tables : PreliminaryTables) : List CheckedCellPlacement :=
  let findingAt? (address : CellAddr) : Option IndexPreliminaryFinding :=
    if findings.isEmpty then none else
    (tables.findings.getD (address.slotKey % tables.slots) []).find? fun finding => finding.address == address
  let annotate (address : CellAddr) (cell : CheckedCell) : CheckedCell :=
    match findingAt? address with
    | none => cell
    | some finding => cell.withFinding finding.kind.cause
  let placed := base.checkedCells.map fun placement =>
    let staged? := if defaulted.isEmpty then none else tables.defaultAt? placement.address
    { placement with
      cell := annotate placement.address (match staged? with | some staged => staged.cell | none => placement.cell)
      storedText := (staged?.map (·.stored)).or placement.storedText }
  -- Addresses are tested against tables built once: tested against the lists, every default and finding
  -- cost the document's cells. A preliminary with nothing to test builds no table.
  let injected := if defaulted.isEmpty then [] else
    let cells := base.checkedCells
    let cellSlots := cells.length + 1
    let cellAt := slotted cellSlots (·.address.slotKey) cells
    defaulted.filterMap fun staged =>
      if (cellAt.getD (staged.address.slotKey % cellSlots) []).any fun placement =>
          placement.address == staged.address then
        none
      else
        some {
          address := staged.address
          cell := annotate staged.address staged.cell
          storedText := some staged.stored }
  let staged := placed ++ injected
  let absent := if findings.isEmpty then [] else
    let stagedSlots := staged.length + 1
    let stagedAt := slotted stagedSlots (·.address.slotKey) staged
    findings.filterMap fun finding =>
      if (stagedAt.getD (finding.address.slotKey % stagedSlots) []).any fun placement =>
          placement.address == finding.address then
        none
      else
        some {
          address := finding.address
          cell := (checkAdmittedRawCell .empty).withFinding finding.kind.cause
        }
  staged ++ absent

/-- One later full-validation view over the exact immutable checked input. Defaults and findings are extensional by address and payload; list order is not a public message-order contract. -/
structure CheckedIndexPreliminary (model : FlatModel) where
  private mk ::
  base : CheckedDocument model
  defaulted : List CheckedIndexDefault
  findings : List IndexPreliminaryFinding
  /-- The defaults and findings filed by address, built when first read. Looked up in the lists, every
  cell a view placed cost the findings, so a document with an empty key per parent grew with its parents
  squared (scaling guard `selected`, 2026-11-16). -/
  byAddress : Thunk PreliminaryTables := Thunk.mk fun _ => .of defaulted findings
  byAddress_eq : byAddress.get = .of defaulted findings := by rfl
  /-- Group-presence tables over the view's cells, built when first read: each group read filtered every cell
  of the document, so a parallel rule reading a group per joined row grew with the document squared (scaling
  guard, 2026-11-16). -/
  presence : Thunk {tables : GroupPresenceTables model //
      tables.cells = preliminaryPlacements base defaulted findings byAddress.get ∧
        tables.rows = base.source.instantiatedRows} :=
    Thunk.mk fun _ => ⟨.of model (preliminaryPlacements base defaulted findings byAddress.get)
      base.source.instantiatedRows, rfl, rfl⟩

private structure CheckedIndexCandidate where
  address : CellAddr
  resolved : ResolvedRepetitionKeyRow

private def storedAt? (checked : CheckedDocument model)
    (defaulted : PreliminaryTables) (address : CellAddr) :
    Option String :=
  match defaulted.defaultAt? address with
  | some input => some input.stored
  -- An overlaid document, a staged default included, carries its spelling on the placement, so a
  -- preliminary derived again from such a view reads it there before the authored source.
  | none => (checked.storedTextAt address).orElse fun _ =>
      (checked.source.cells.find? fun input =>
        input.address == address).map (·.stored)

private def CheckedDocument.indexComponentAt (checked : CheckedDocument model)
    (defaulted : PreliminaryTables)
    (declaration : FlatFieldDecl) (address : CellAddr) :
    Except CheckedIndexPreliminaryError RepetitionKeyComponent := do
  let cell ← match defaulted.defaultAt? address with
    | some input => pure input.cell
    | none => checked.read address |>.mapError .document
  match declaration.policy.kind, observeCell .validation cell with
  | _, .empty => pure .empty
  | _, .unknown cause | _, .poison cause =>
      -- A key its registered validator rejected still meets the uniqueness check by its stored text, so a
      -- duplicate draws `uniqueIndex` beside the rejection on every row (a12-dmkits
      -- `CustomTestRangeLawsTest` at `1124b523f`, KF669). Other formal invalidity keeps the key unknown.
      let customRejected := !cell.findings.isEmpty && cell.findings.all fun
        | .registeredCustomValidation _ => true
        | _ => false
      match customRejected, storedAt? checked defaulted address with
      | true, some stored => pure (.present (.token (normalizeEvaluatedString stored)))
      | _, _ => pure (.unknown cause)
  | .number _, .value (.num value) => pure (.present (.number value))
  | .number _, .value _ => throw (.incoherentValueKind address)
  | _, .value _ =>
      match storedAt? checked defaulted address with
      | some stored => pure (.present (.token (normalizeEvaluatedString stored)))
      | none => throw (.missingStoredValue address)

private def CheckedDocument.indexCandidates
    (checked : CheckedDocument model) (group : RepeatableGroupDecl)
    (defaulted : PreliminaryTables)
    (silentlyUnavailable : List CellAddr)
    (declaration : FlatFieldDecl) (relevance : ValidationRelevanceScope) :
    Except CheckedIndexPreliminaryError (List CheckedIndexCandidate) :=
  ((checked.source.rowsAtLevel group.level).filter fun row =>
      let environment :=
        (model.repeatableScopeForGroupPath group.path).zip row.path
      let address : CellAddr := { field := declaration.id, path := row.path }
      relevance.coversCell model declaration.path environment &&
        !silentlyUnavailable.contains address).mapM fun row => do
    let address := { field := declaration.id, path := row.path }
    let component ← checked.indexComponentAt defaulted declaration address
    pure {
      address
      resolved := {
        row := (model.repeatableScopeForGroupPath group.path).zip row.path
        key := [component]
      }
    }

/-- The elements of `xs` grouped by their parent path, the groups in the order their first element appears
and each group's elements in order. The parents are filed by hash: listing the distinct parents by
scanning those seen so far, and then filtering every element per parent, made an index's preliminary
grow with its parent rows squared (scaling guard `selected`, 2026-11-16). -/
private def byParent (parentOf : α → List Nat) (xs : List α) : List (List α) := Id.run do
  let slots := xs.length + 1
  let mut positions : Array (List (List Nat × Nat)) := Array.replicate slots []
  let mut groups : Array (Array α) := #[]
  for x in xs do
    let parent := parentOf x
    let slot := (hash parent).toNat % slots
    match ((positions.getD slot []).find? (·.1 == parent)) with
    | some (_, position) => groups := groups.modify position (·.push x)
    | none =>
        positions := positions.modify slot ((parent, groups.size) :: ·)
        groups := groups.push #[x]
  return groups.toList.map (·.toList)

private def FlatFieldDecl.indexDefaultStored? (declaration : FlatFieldDecl) :
    Option String :=
  match declaration.policy.kind, declaration.enumeration,
      declaration.requiredness with
  | .enumeration, some source, none => do
      let checked ← (elaborateEnumeration source).toOption
      checked.declaration.defaultStoredToken
  | _, _, _ => none

/-- Share singleton and declaration eligibility while keeping cache admission separate from authored readability (spec/08 §4.3). -/
private def CheckedDocument.indexDefaultsForGroup
    (checked : CheckedDocument model) (group : RepeatableGroupDecl)
    (accepts : CheckedCell → Bool) :
    List CheckedIndexDefault :=
  match group.indexField with
  | none => []
  | some field =>
      match model.lookupUniqueId field with
      | .error _ => []
      | .ok declaration =>
          match declaration.indexDefaultStored? with
          | none => []
          | some stored =>
              byParent (·.path.dropLast) (checked.source.rowsAtLevel group.level) |>.filterMap fun
                | [row] =>
                    let address : CellAddr :=
                      { field := declaration.id, path := row.path }
                    match checked.read address with
                    | .ok cell =>
                        if accepts cell then
                          some { address, stored }
                        else
                          none
                    | .error _ => none
                | _ => none

private def CheckedDocument.indexDefaults
    (checked : CheckedDocument model) :
    List RepeatableGroupDecl → List CheckedIndexDefault
  | [] => []
  | group :: groups =>
      checked.indexDefaultsForGroup group (fun cell => observeCell .validation cell == .empty) ++
        checked.indexDefaults groups

/-- Full message associations receive singleton defaults even when formal invalidity keeps the index unavailable to authored rules. The original population and the immutable document remain unchanged (spec/08 §4.3). -/
def CheckedDocument.indexCacheDefaults (checked : CheckedDocument model) : List CheckedIndexDefault :=
  model.repeatableGroups.flatMap fun group =>
    checked.indexDefaultsForGroup group fun cell =>
      match observeCell .validation cell with
      | .unknown .overRepetition => false
      | .empty | .unknown _ => true
      | _ => false

/-- The findings of the candidates under one parent. -/
private def indexFindingsForParent (selected : List CheckedIndexCandidate) :
    List IndexPreliminaryFinding :=
  let results := evalRepetitionNotUnique (selected.map (·.resolved))
  (selected.zip results).filterMap fun pair =>
    match pair.1.resolved.key, pair.2.verdict with
    | [.empty], _ => some { address := pair.1.address, kind := .mandatory }
    | _, .fired _ => some { address := pair.1.address, kind := .unique }
    | _, _ => none

private def indexFindingsForGroup
    (candidates : List CheckedIndexCandidate) :
    List IndexPreliminaryFinding :=
  (byParent (·.address.path.dropLast) candidates).flatMap indexFindingsForParent

private def CheckedDocument.indexFindings
    (checked : CheckedDocument model)
    (defaulted : PreliminaryTables)
    (silentlyUnavailable : List CellAddr)
    (relevance : ValidationRelevanceScope) :
    List RepeatableGroupDecl →
      Except CheckedIndexPreliminaryError (List IndexPreliminaryFinding)
  | [] => pure []
  | group :: groups => do
      let current ← match group.indexField with
        | none => pure []
        | some field => do
            let declaration ← model.lookupUniqueId field |>.mapError .model
            match declaration.policy.kind with
            | .number _ | .boolean | .confirm | .string | .enumeration
            | .temporal _ _ | .dateRange =>
                pure (indexFindingsForGroup
                  (← checked.indexCandidates group defaulted
                    silentlyUnavailable declaration relevance))
      pure (current ++ (← checked.indexFindings defaulted
        silentlyUnavailable relevance groups))

/-- The generated mandatory finding of every index field nominated in a non-repeatable group. The
check is the generated requirement relative to the nominating group: it fires at an empty key only
while that group's instance holds admitted content, so a cover without a `Detail` draws none. No
uniqueness arm exists there. Measured on the three-engine
`NonRepeatableIndexFieldGeneratedChecksDiffTest` rows at a12-dmkits `fecf8552`
([inbound](../../docs/sources/inbound-handbacks.md#src-inbound-2026-10-27)): a present `Holder` or
`Detail` with an empty key fires, a repeated `DetailKey` and an absent `Detail` do not. A present group
holding nothing, or only the key as `null`, fires nothing either, and a computation reading the empty key
of a group holding other content reports the finding among its operand errors and stores nothing
(runtime-open-cells-2026-10-28, `hold-*`), when a computation references that content: a compute call
passes only the cells of referenced fields here (fc1b-table-admission-2026-11-15, the `Gate` models). The
`.indexRequired` cell annotation is the repeatable index
arm's, applied here unchanged. `rows` and `cells` are the call's group-presence slice, as
`requiredEvaluations` takes them; `selected` names the index fields the call checks. -/
private def CheckedDocument.nonrepeatableIndexFindings (checked : CheckedDocument model)
    (relevance : ValidationRelevanceScope) (rows : List RowAddr)
    (cells : List CheckedCellPlacement) (selected : FieldId → Bool := fun _ => true) :
    Except CheckedIndexPreliminaryError (List IndexPreliminaryFinding) :=
  (model.nonrepeatableIndexFields.filter (selected ·.2)).flatMapM fun (groupPath, field) => do
    let declaration ← model.lookupUniqueId field |>.mapError .model
    let evaluations ← checked.requiredEvaluationsFor relevance rows cells declaration
      (.relativeTo groupPath) |>.mapError .required
    pure ((RequiredEvaluation.mandatoryAddresses evaluations).map fun address =>
      { address, kind := .mandatory })

namespace CheckedIndexPreliminary

def defaultStoredAt? (preliminary : CheckedIndexPreliminary model)
    (address : CellAddr) : Option String :=
  (preliminary.defaulted.find? fun defaulted =>
    defaulted.address == address).map (·.stored)

def findingAt? (preliminary : CheckedIndexPreliminary model)
    (address : CellAddr) : Option IndexPreliminaryFinding :=
  preliminary.findings.find? fun finding => finding.address == address

/-- `findingAt?` read from its slot. Most documents stage no finding, and every cell is read, so an empty
list is answered before hashing the address: hashing cost the population replay 3% (2026-11-16). -/
def findingAtFast? (preliminary : CheckedIndexPreliminary model) (address : CellAddr) :
    Option IndexPreliminaryFinding :=
  if preliminary.findings.isEmpty then none else
  let tables := preliminary.byAddress.get
  (tables.findings.getD (address.slotKey % tables.slots) []).find? fun finding => finding.address == address

@[csimp] theorem findingAt?_eq_fast : @findingAt? = @findingAtFast? := by
  funext model preliminary address
  unfold findingAt? findingAtFast?
  split
  · rename_i empty
    rw [List.isEmpty_iff.mp empty]
    rfl
  rw [preliminary.byAddress_eq, PreliminaryTables.of]
  dsimp only
  simp only [← List.head?_filter]
  rw [slotted_filter _ _ _ (Nat.succ_pos _) (fun _ same => by rw [beq_iff_eq.mp same])]

def findingKindAt? (preliminary : CheckedIndexPreliminary model)
    (address : CellAddr) : Option IndexPreliminaryKind :=
  (preliminary.findingAt? address).map (·.kind)

/-- The default at `address`, read from its slot, and answered before hashing when none is staged, as in
`A12Kernel.CheckedIndexPreliminary.findingAtFast?`. -/
def defaultAtFast? (preliminary : CheckedIndexPreliminary model) (address : CellAddr) :
    Option CheckedIndexDefault :=
  if preliminary.defaulted.isEmpty then none else preliminary.byAddress.get.defaultAt? address

theorem defaultAtFast?_eq (preliminary : CheckedIndexPreliminary model) (address : CellAddr) :
    preliminary.defaultAtFast? address = preliminary.defaulted.find? fun defaulted => defaulted.address == address := by
  unfold defaultAtFast?
  split
  · rename_i empty
    rw [List.isEmpty_iff.mp empty]
    rfl
  rw [preliminary.byAddress_eq, PreliminaryTables.defaultAt?_of]

/-- `defaultStoredAt?` read from its slot. -/
def defaultStoredAtFast? (preliminary : CheckedIndexPreliminary model) (address : CellAddr) : Option String :=
  (preliminary.defaultAtFast? address).map (·.stored)

@[csimp] theorem defaultStoredAt?_eq_fast : @defaultStoredAt? = @defaultStoredAtFast? := by
  funext model preliminary address
  rw [defaultStoredAtFast?, defaultAtFast?_eq, defaultStoredAt?]

/-- Apply this exact addressed preliminary finding to one base cell without changing its placement or parsed payload. -/
def annotateCell (preliminary : CheckedIndexPreliminary model)
    (address : CellAddr) (cell : CheckedCell) : CheckedCell :=
  match preliminary.findingAt? address with
  | none => cell
  | some finding => cell.withFinding finding.kind.cause

/-- Resolve one full-validation cell through the transient default overlay without changing the immutable base. -/
def stagedCell (preliminary : CheckedIndexPreliminary model)
    (address : CellAddr) (base : CheckedCell) : CheckedCell :=
  match preliminary.defaulted.find? fun defaulted =>
      defaulted.address == address with
  | some defaulted => defaulted.cell
  | none => base

/-- `stagedCell` reading the default from its slot. -/
def stagedCellFast (preliminary : CheckedIndexPreliminary model) (address : CellAddr) (base : CheckedCell) :
    CheckedCell :=
  match preliminary.defaultAtFast? address with
  | some defaulted => defaulted.cell
  | none => base

@[csimp] theorem stagedCell_eq_fast : @stagedCell = @stagedCellFast := by
  funext model preliminary address base
  rw [stagedCellFast, defaultAtFast?_eq, stagedCell]

/-- Read one exact cell through the call-local default and generated-finding overlay. The caller still chooses the validation or computation observation phase. -/
def readPreparedCell (preliminary : CheckedIndexPreliminary model)
    (address : CellAddr) : Except CheckedDocumentError CheckedCell := do
  let base ← preliminary.base.read address
  pure (preliminary.annotateCell address
    (preliminary.stagedCell address base))

/-- Read the cell view seen by authored full-validation rules after index preliminary processing. -/
def readAuthoredValidation (preliminary : CheckedIndexPreliminary model)
    (address : CellAddr) : Except CheckedDocumentError CheckedCell :=
  preliminary.readPreparedCell address

/-- Read the same prepared cell for a computation-phase observer. `observeCell .computation` owns the phase rule: it ignores generated ordinary requiredness and poisons on an index finding. -/
def readComputation (preliminary : CheckedIndexPreliminary model)
    (address : CellAddr) : Except CheckedDocumentError CheckedCell :=
  preliminary.readPreparedCell address

private def placements (preliminary : CheckedIndexPreliminary model) : List CheckedCellPlacement :=
  preliminaryPlacements preliminary.base preliminary.defaulted preliminary.findings preliminary.byAddress.get

/-- Reuse the prepared cells and their staged spellings, as full validation's authored rules and computation read them, without changing source placement or ingesting values again. -/
def computationInput (preliminary : CheckedIndexPreliminary model) : CheckedDocument model :=
  (preliminary.base.overlayCells [] preliminary.placements).withCellIndex

/-- Reuse the sole resolved group-scope owner with the addressed preliminary cell view, including required findings on physically absent index cells. -/
def groupPresenceInput (preliminary : CheckedIndexPreliminary model)
    (groupPath : GroupPath) (environment : Env)
    (relevance : GroupRelevance) (structuralError : Bool) (released : List RepeatableLevel := []) :
    Except CheckedGroupPresenceError ResolvedGroupPresenceInput :=
  preliminary.base.groupPresenceInputFromCells preliminary.placements
    groupPath environment relevance structuralError released

/-- `groupPresenceInput` read through the view's group-presence tables. -/
def groupPresenceInputTabled (preliminary : CheckedIndexPreliminary model)
    (groupPath : GroupPath) (environment : Env)
    (relevance : GroupRelevance) (structuralError : Bool) (released : List RepeatableLevel := []) :
    Except CheckedGroupPresenceError ResolvedGroupPresenceInput :=
  model.groupPresenceInputFromTables preliminary.presence.get.val groupPath environment relevance
    structuralError (released := released)

@[csimp] theorem groupPresenceInput_eq_tabled : @groupPresenceInput = @groupPresenceInputTabled := by
  funext model preliminary groupPath environment relevance structuralError released
  rw [groupPresenceInputTabled, FlatModel.groupPresenceInputFromTables_eq, preliminary.presence.get.property.1,
    preliminary.presence.get.property.2]
  rfl

end CheckedIndexPreliminary

/-- The rows whose group holds a field `counts` names, a row of no repeatable group kept. -/
def FlatModel.countedContentRows (model : FlatModel) (counts : FieldId → Bool) (rows : List RowAddr) :
    List RowAddr :=
  rows.filter fun (row : RowAddr) =>
    match model.repeatableGroupAtLevel? row.group with
    | some group => model.fields.any fun (field : FlatFieldDecl) =>
        counts field.id && group.path.isPrefixOf field.groupPath
    | none => true

/-- `FlatModel.countedContentRows` finding each row's group and the fields below it through the model's
tables: scanning the model's groups and fields per row grew a computation call's prepass with the model's
size squared (scaling guard, 2026-11-16). -/
def FlatModel.countedContentRowsFast (model : FlatModel) (counts : FieldId → Bool) (rows : List RowAddr) :
    List RowAddr :=
  rows.filter fun (row : RowAddr) =>
    match model.repeatableGroupAtLevel? row.group with
    | some group => (model.subtreeFieldsAt group.path).any (counts ·.id)
    | none => true

@[csimp] theorem FlatModel.countedContentRows_eq_fast :
    @FlatModel.countedContentRows = @FlatModel.countedContentRowsFast := by
  funext model counts rows
  unfold FlatModel.countedContentRows FlatModel.countedContentRowsFast
  simp only [FlatModel.repeatableGroupAtLevel?, FlatModel.subtreeFieldsAt_eq, List.any_filter, Bool.and_comm]

namespace CheckedDocument

/-- The document without the generated index findings an earlier preliminary placed on it, which only
`IndexPreliminaryKind.cause` produces. Both preliminaries derive from this view, so one derived from a
prepared view reproduces the findings of its base: read back as unknown, a duplicate would hide its
collision from an indexed selection (spec/07 §4) and an empty key would no longer draw its mandatory
finding. The view carries its cell index and full-validation occupancy, as a preliminary's keyed reads
read its cells and test their rows against its domain: an overlay drops both, and without them each read
scanned the cells and derived the domain (scaling guard `selected`, 2026-11-16). -/
private def withoutIndexFindings (checked : CheckedDocument model) : CheckedDocument model :=
  let generated (cause : FormalCause) :=
    [IndexPreliminaryKind.mandatory, .unique].any (·.cause == cause)
  (checked.overlayCells [] (checked.checkedCells.map fun placement =>
    { placement with cell := { placement.cell with
        findings := placement.cell.findings.filter (!generated ·) } })).withCellIndex.withFullValidationOccupancy

/-- The part of a preliminary that no selection of index fields changes: the cleaned view, the
non-repeatable nominations' findings, their staged S-values and the call's defaults. A document's keyed
reads select one index field each, and each derived this part again over the whole document, so a model
with an index per group grew with its groups squared (scaling guard `validate`, 2026-11-17). -/
private structure IndexPreliminaryStage (model : FlatModel) where
  base : CheckedDocument model
  nonrepeatable : List IndexPreliminaryFinding
  staged : List CheckedIndexDefault
  defaulted : List CheckedIndexDefault

private def indexPreliminaryStage
    (checked : CheckedDocument model) (stageNonrepeatable : Bool)
    (contentField : Option (FieldId → Bool) := none) :
    Except CheckedIndexPreliminaryError (IndexPreliminaryStage model) := do
  let checked := checked.withoutIndexFindings
  -- A non-repeatable nomination with an S-value draws no generated mandatory finding where that check
  -- would fire, in every instance of its group; an absent or empty group instance is unaffected, and
  -- the S-value is read there instead (fc3-index-default-2026-11-14, `DNest` and `DRoot`). Every
  -- nomination is affected whether or not this call checks it. `contentField` names the fields whose
  -- cells count as the nominating group's content: all of them in validation, where it is absent, the
  -- referenced ones in a compute call, where `DComp`'s key read alone therefore stays a clean empty.
  -- A repeatable row below the nomination counts likewise only where `contentField` names a field of
  -- its group, an empty row included (fc1b-index-layouts-2026-11-15, `LayRowsKey` and `LayRowsRef`).
  let (rows, cells) := match contentField with
    | none => (checked.source.instantiatedRows, checked.checkedCells)
    | some counts =>
        (model.countedContentRows counts checked.source.instantiatedRows,
         checked.checkedCells.filter fun (placement : CheckedCellPlacement) => counts placement.address.field)
  let nonrepeatable ← checked.nonrepeatableIndexFindings .full rows cells
  let staged := nonrepeatable.filterMap fun finding => do
    let declaration ← (model.lookupUniqueId finding.address.field).toOption
    let stored ← declaration.indexDefaultStored?
    pure ({ address := finding.address, stored } : CheckedIndexDefault)
  pure {
    base := checked
    nonrepeatable
    staged
    defaulted := checked.indexDefaults model.repeatableGroups ++ if stageNonrepeatable then staged else [] }

/-- The findings of the repeatable `groups` and of the selected non-repeatable nominations over a stage. -/
private def IndexPreliminaryStage.finish (stage : IndexPreliminaryStage model)
    (selected : FieldId → Bool) (groups : List RepeatableGroupDecl) :
    Except CheckedIndexPreliminaryError (CheckedIndexPreliminary model) := do
  pure {
    base := stage.base
    defaulted := stage.defaulted
    -- Filed by address once: each candidate looked its default up in the list.
    findings := (← stage.base.indexFindings (.of stage.defaulted []) [] .full groups) ++
      stage.nonrepeatable.filter fun finding =>
        selected finding.address.field && !stage.staged.any (·.address == finding.address)
  }

private def applyIndexPreliminaryForGroups
    (checked : CheckedDocument model)
    (selected : FieldId → Bool) (stageNonrepeatable : Bool)
    (contentField : Option (FieldId → Bool) := none) :
    Except CheckedIndexPreliminaryError (CheckedIndexPreliminary model) := do
  let stage ← checked.indexPreliminaryStage stageNonrepeatable contentField
  stage.finish selected (model.repeatableGroups.filter fun group => group.indexField.any selected)

/-- Run every model-declared index mandatory/uniqueness preliminary rule over the immutable base checked document without mutating it. -/
def applyFullIndexPreliminary (checked : CheckedDocument model) :
    Except CheckedIndexPreliminaryError (CheckedIndexPreliminary model) :=
  checked.applyIndexPreliminaryForGroups (fun _ => true) (stageNonrepeatable := true)

/-- Stage the full-call index defaults while deriving preliminary findings only for groups whose index field is selected. Keyed and semantic-index reads use this boundary: unused indexes keep their transient defaults but do not run mandatory or uniqueness checks, and a non-repeatable nomination's S-value only withholds its mandatory finding. -/
def applySelectedFullIndexPreliminary (checked : CheckedDocument model)
    (selectedIndexFields : List FieldId) :
    Except CheckedIndexPreliminaryError (CheckedIndexPreliminary model) :=
  checked.applyIndexPreliminaryForGroups selectedIndexFields.contains (stageNonrepeatable := false)

/-- The compute call's prepass: findings for the selected index fields, a non-repeatable nomination's
group holding content only through cells of fields `referenced` names, since the call's checks see only
the cells its computations reference, and its S-value staged where that check would fire. So a key read
beside an unreferenced filled field is a clean empty with no finding, while one beside a referenced
filled field, read or not, draws the finding and poisons the key, or reads the S-value
(fc1b-table-admission-2026-11-15, `QIdxKind` and the `Gate` models). -/
def applyComputationIndexPreliminary (checked : CheckedDocument model)
    (selectedIndexFields : List FieldId) (referenced : FieldId → Bool) :
    Except CheckedIndexPreliminaryError (CheckedIndexPreliminary model) :=
  checked.applyIndexPreliminaryForGroups selectedIndexFields.contains (stageNonrepeatable := true)
    (contentField := some referenced)

end CheckedDocument

/-- A document's selected full-call preliminaries, `applySelectedFullIndexPreliminary` of one field, for its
keyed reads. Each read derived its own over the whole document, so a rule reading a key per row grew with
the document's rows squared, and with that derivation's own scans cubed (scaling guard `selected`,
2026-11-16). `of` derives one per declared index field on first use, and
`SelectedIndexPreliminaries.get_eq` ties every answer to the per-read derivation. -/
structure SelectedIndexPreliminaries (checked : CheckedDocument model) where
  get : FieldId → Except CheckedIndexPreliminaryError (CheckedIndexPreliminary model)
  get_eq : get = fun field => checked.applySelectedFullIndexPreliminary [field]

/-- One field's selected preliminary finished over a shared stage. -/
private theorem finish_selected_eq (checked : CheckedDocument model) (field : FieldId) :
    (checked.indexPreliminaryStage false >>= fun stage =>
        stage.finish [field].contains (model.groupsWithIndexField field)) =
      checked.applySelectedFullIndexPreliminary [field] := by
  have groups : model.groupsWithIndexField field =
      model.repeatableGroups.filter fun group => group.indexField.any [field].contains := by
    rw [FlatModel.groupsWithIndexField_eq]
    congr
    funext group
    cases group.indexField with
    | none => simp
    | some value => by_cases same : value = field <;> simp [same]
  rw [groups]
  rfl

/-- The selected preliminaries derived per read, for a caller holding no document-wide set. -/
def SelectedIndexPreliminaries.direct (checked : CheckedDocument model) : SelectedIndexPreliminaries checked :=
  ⟨fun field => checked.applySelectedFullIndexPreliminary [field], rfl⟩

/-- Each field with its preliminary, finished on first use over the stage derived once. -/
private def selectedThunks
    (stage : Thunk (Except CheckedIndexPreliminaryError (CheckedDocument.IndexPreliminaryStage model))) (fields : List FieldId) :
    List (FieldId × Thunk (Except CheckedIndexPreliminaryError (CheckedIndexPreliminary model))) :=
  fields.map fun field => (field, Thunk.mk fun _ =>
    stage.get >>= fun stage => stage.finish [field].contains (model.groupsWithIndexField field))

private def selectedAnswer (checked : CheckedDocument model) (field : FieldId) :
    Option (FieldId × Thunk (Except CheckedIndexPreliminaryError (CheckedIndexPreliminary model))) →
      Except CheckedIndexPreliminaryError (CheckedIndexPreliminary model)
  | some (_, thunk) => thunk.get
  | none => checked.applySelectedFullIndexPreliminary [field]

private theorem selectedAnswer_find (checked : CheckedDocument model) (field : FieldId) :
    ∀ fields, selectedAnswer checked field
        ((selectedThunks (Thunk.mk fun _ => checked.indexPreliminaryStage false) fields).find?
          (·.1 == field)) =
      checked.applySelectedFullIndexPreliminary [field]
  | [] => rfl
  | first :: rest => by
      by_cases same : first = field
      · subst same
        simpa [selectedThunks, selectedAnswer, Thunk.get] using finish_selected_eq checked first
      · have := selectedAnswer_find checked field rest
        have miss : (first == field) = false := beq_eq_false_iff_ne.mpr same
        simpa [selectedThunks, List.find?_cons, miss] using this

def SelectedIndexPreliminaries.of (checked : CheckedDocument model) : SelectedIndexPreliminaries checked :=
  let entries := selectedThunks (Thunk.mk fun _ => checked.indexPreliminaryStage false)
    (model.repeatableGroups.filterMap (·.indexField))
  let slots := entries.length + 1
  let table := slotted slots (·.1) entries
  { get := fun field => selectedAnswer checked field ((table.getD (field % slots) []).find? (·.1 == field))
    get_eq := by
      funext field
      rw [← List.head?_filter, slotted_filter _ _ _ (Nat.succ_pos _)
        (fun _ same => by rw [beq_iff_eq.mp same]), List.head?_filter]
      exact selectedAnswer_find checked field _ }

private def FlatModel.hasRelevantEntityPath (model : FlatModel)
    (path : List String) : Bool :=
  model.hasGroupPath path ||
    model.fields.any fun declaration => declaration.path == path

private def RelevantEntityPattern.validateIndices
    (entity : RelevantEntityPattern) : Except CheckedIndexPreliminaryError Unit := do
  if entity.path.length != entity.indices.length then
    throw (.relevantIndexArity entity.path entity.path.length entity.indices.length)
  match entity.indices.zipIdx.find? (fun (index, _) => match index with
      | .concrete 0 => true
      | _ => false) with
  | some (_, position) => throw (.zeroRelevantIndex entity.path position)
  | none => pure ()

private def FlatModel.normalizeRelevantEntities (model : FlatModel) :
    List RelevantEntityPattern →
      Except CheckedIndexPreliminaryError (List RelevantEntityPattern)
  | [] => pure []
  | entity :: entities => do
      if !model.hasRelevantEntityPath entity.path then
        throw (.unknownRelevantEntity entity.path)
      entity.validateIndices
      let rest ← model.normalizeRelevantEntities entities
      pure (entity :: rest)


/-- A relevant partial-validation read either retains its checked cell or reports call-local silent unavailability without fabricating a formal cause. -/
inductive PartialValidationCellRead where
  | checked (cell : CheckedCell)
  | silentlyUnavailable
  deriving Repr, DecidableEq

def partialAddressRelevant (model : FlatModel)
    (relevance : ValidationRelevanceScope) (address : CellAddr) : Bool :=
  match model.lookupUniqueId address.field with
  | .error _ => false
  | .ok declaration =>
      relevance.coversCell model declaration.path
        (declaration.repeatableScope.zip address.path)

/-- One call-local partial generated-preliminary view. Silent default suppression, index findings, and ordinary-required outcomes remain separate while sharing the same immutable checked input. -/
structure CheckedPartialPreliminary (model : FlatModel) where
  private mk ::
  relevance : ValidationRelevanceScope
  index : CheckedIndexPreliminary model
  silentlyUnavailable : List CellAddr
  required : List RequiredEvaluation
  silentRelevant : ∀ address, address ∈ silentlyUnavailable →
    partialAddressRelevant model relevance address = true

namespace CheckedPartialPreliminary

/-- Whether the normalized call-local relevance set covers one exact model address. Structural validity remains checked separately by the base read. -/
def isAddressRelevant (view : CheckedPartialPreliminary model)
    (address : CellAddr) : Bool :=
  partialAddressRelevant model view.relevance address

def requiredVerdictAt? (view : CheckedPartialPreliminary model)
    (address : CellAddr) : Option Verdict :=
  (view.required.find? fun evaluation =>
    evaluation.address == address).map (·.verdict)

/-- Apply only the separate generated-required channel to an already index-annotated cell. -/
def annotateRequiredCell (view : CheckedPartialPreliminary model)
    (address : CellAddr) (cell : CheckedCell) : CheckedCell :=
  match view.requiredVerdictAt? address with
  | some (.fired .omission) => cell.withFinding .required
  | _ => cell

/-- Apply both call-local generated channels to an already validated addressed cell. This preserves implicit nested-validation cells that have no physical base placement. -/
def annotateAuthoredCell (view : CheckedPartialPreliminary model)
    (address : CellAddr) (cell : CheckedCell) : CheckedCell :=
  view.annotateRequiredCell address
    (view.index.annotateCell address cell)

def readAuthoredValidation (view : CheckedPartialPreliminary model)
    (address : CellAddr) :
    Except CheckedIndexPreliminaryError PartialValidationCellRead := do
  if !view.isAddressRelevant address then
    throw (.nonRelevantAddress address)
  else if view.silentlyUnavailable.contains address then
    pure .silentlyUnavailable
  else
    let cell ← view.index.readAuthoredValidation address |>.mapError .document
    pure (.checked (view.annotateRequiredCell address cell))

private def placements (view : CheckedPartialPreliminary model) :
    List CheckedCellPlacement :=
  let placed := (view.index.placements.filter fun placement =>
    view.isAddressRelevant placement.address).map fun placement =>
    { placement with
      cell := view.annotateRequiredCell placement.address placement.cell }
  let absent := view.required.filterMap fun evaluation =>
    if evaluation.verdict != .fired .omission ||
        placed.any fun placement => placement.address == evaluation.address then
      none
    else
      some {
        address := evaluation.address
        cell := (checkAdmittedRawCell .empty).withFinding .required
      }
  placed ++ absent

private def relevantEntityCoversRow
    (entity : RelevantEntityPattern) (model : FlatModel)
    (row : RowAddr) : Bool :=
  match model.repeatableGroupAtLevel? row.group with
  | none => false
  | some group =>
      let environment :=
        (model.repeatableScopeForGroupPath group.path).zip row.path
      entity.touchesGroup model group.path environment

private def relevanceCoversRow
    (scope : ValidationRelevanceScope) (model : FlatModel)
    (row : RowAddr) : Bool :=
  match scope with
  | .full => true
  | .partialSet entities =>
      entities.any fun entity => relevantEntityCoversRow entity model row

private def relevantRows (view : CheckedPartialPreliminary model) :
    List RowAddr :=
  view.index.base.source.instantiatedRows.filter
    (relevanceCoversRow view.relevance model)

def groupPresenceInput (view : CheckedPartialPreliminary model)
    (groupPath : GroupPath) (environment : Env)
    (structuralError : Bool) :
    Except CheckedGroupPresenceError ResolvedGroupPresenceInput :=
  view.index.base.groupPresenceInputFromSlice view.relevantRows view.placements
    groupPath environment
    (view.relevance.groupRelevance model groupPath environment)
    structuralError view.silentlyUnavailable

end CheckedPartialPreliminary

namespace CheckedDocument

private def applyPartialGeneratedPreliminaryNormalized
    (checked : CheckedDocument model)
    (relevance : ValidationRelevanceScope) :
    Except CheckedIndexPreliminaryError (CheckedPartialPreliminary model) := do
  let checked := checked.withoutIndexFindings
  let silentlyUnavailable :=
    checked.indexDefaults model.repeatableGroups
      |>.map (·.address)
      |>.filter (partialAddressRelevant model relevance)
  let rows := checked.source.instantiatedRows.filter
    (CheckedPartialPreliminary.relevanceCoversRow relevance model)
  let cells := checked.checkedCells.filter (partialAddressRelevant model relevance ·.address)
  let index : CheckedIndexPreliminary model := {
    base := checked
    defaulted := []
    findings := (← checked.indexFindings (.of [] []) silentlyUnavailable relevance
      model.repeatableGroups) ++ (← checked.nonrepeatableIndexFindings relevance rows cells)
  }
  pure {
    relevance
    index
    silentlyUnavailable
    required := ← checked.requiredEvaluations relevance rows cells |>.mapError .required
    silentRelevant := by
      intro address member
      simpa using (List.mem_filter.mp member).2
  }

/-- Build the no-default partial generated-preliminary view from a relevance scope. Caller paths and coordinate shapes are checked and model-owned globals are added before projection. Retain excess selectors: CheckCommand.addAllParentGroups can still make their in-capacity ancestors relevant; actual row and cell admission own capacity exclusion. -/
def applyPartialGeneratedPreliminaryForScope
    (checked : CheckedDocument model)
    (scope : ValidationRelevanceScope) :
    Except CheckedIndexPreliminaryError (CheckedPartialPreliminary model) := do
  let effective := scope.withGlobals model
  let normalized ← match effective with
    | .full => pure .full
    | .partialSet entities =>
        pure (.partialSet (← model.normalizeRelevantEntities entities))
  checked.applyPartialGeneratedPreliminaryNormalized normalized

/-- Build the ordinary partial-call preliminary view from caller-selected entities. This is the list-shaped public entry; rule consumers reuse the resulting certificate instead of relabeling the complete document. -/
def applyPartialGeneratedPreliminary (checked : CheckedDocument model)
    (relevantEntities : List RelevantEntityPattern) :
    Except CheckedIndexPreliminaryError (CheckedPartialPreliminary model) :=
  checked.applyPartialGeneratedPreliminaryForScope (.partialSet relevantEntities)

end CheckedDocument

end A12Kernel
