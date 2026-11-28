module

public import A12Kernel.Elaboration.CheckedGroupPresence
public import A12Kernel.Elaboration.CheckedRequired
public import A12Kernel.Elaboration.StarPath
public import A12Kernel.Semantics.RepetitionNotUnique
public import A12Kernel.Elaboration.Flat.FieldsAmong

public section

/-! # Checked full generated-preliminary findings

The full and selected index preliminaries of one immutable checked document, which
`A12Kernel/Elaboration/CheckedIndexPreliminary.lean` extends with the partial view.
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
    Thunk.mk fun _ => ⟨.ofRows model (preliminaryPlacements base defaulted findings byAddress.get)
      base.rowTables.get.val, rfl, base.rowTables.get.property⟩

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
  -- A formally invalid key, one its registered validator rejected included, meets no uniqueness check, so
  -- equal rejected custom keys draw only their rejection (kernel 31.3.1, FC3c kinds capture `KCustom`).
  | _, .unknown cause | _, .poison cause => pure (.unknown cause)
  | .number _, .value (.num value) => pure (.present (.number value))
  | .number _, .value _ => throw (.incoherentValueKind address)
  | _, .value _ =>
      match storedAt? checked defaulted address with
      | some stored => pure (.present (.token (normalizeEvaluatedString stored)))
      | none => throw (.missingStoredValue address)

/-- Whether `address` is in the slot of `table` it files under, a table of `slots` slots built once by
`slotted`, so testing every candidate row costs its slot rather than the whole list. -/
private def silentMember (table : Array (List CellAddr)) (slots : Nat) (address : CellAddr) : Bool :=
  (table.getD (address.slotKey % slots) []).contains address

/-- Over the slotted list, the slot test is the list's membership test. -/
private theorem silentMember_slotted (xs : List CellAddr) (address : CellAddr) :
    silentMember (slotted (xs.length + 1) CellAddr.slotKey xs) (xs.length + 1) address = xs.contains address :=
  slotted_contains _ (Nat.succ_pos _) xs address

private def CheckedDocument.indexCandidates
    (checked : CheckedDocument model) (group : RepeatableGroupDecl)
    (defaulted : PreliminaryTables)
    (silentlyUnavailable : CellAddr → Bool)
    (declaration : FlatFieldDecl) (relevance : ValidationRelevanceScope) :
    Except CheckedIndexPreliminaryError (List CheckedIndexCandidate) :=
  ((checked.source.rowsAtLevel group.level).filter fun row =>
      let environment :=
        (model.repeatableScopeForGroupPath group.path).zip row.path
      let address : CellAddr := { field := declaration.id, path := row.path }
      relevance.coversCell model declaration.path environment &&
        !silentlyUnavailable address).mapM fun row => do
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

/-- The S-value defaults of `group`'s lone rows among `levelRows`, its rows a call sees, each where `accepts`
its cell. -/
private def CheckedDocument.indexDefaultsAmong
    (checked : CheckedDocument model) (group : RepeatableGroupDecl) (levelRows : List RowAddr)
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
              byParent (·.path.dropLast) levelRows |>.filterMap fun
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

/-- Share singleton and declaration eligibility while keeping cache admission separate from authored readability (spec/08 §4.3). -/
private def CheckedDocument.indexDefaultsForGroup
    (checked : CheckedDocument model) (group : RepeatableGroupDecl)
    (accepts : CheckedCell → Bool) :
    List CheckedIndexDefault :=
  checked.indexDefaultsAmong group (checked.source.rowsAtLevel group.level) accepts

def CheckedDocument.indexDefaults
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
    (silentlyUnavailable : CellAddr → Bool)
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
def CheckedDocument.nonrepeatableIndexFindings (checked : CheckedDocument model)
    (relevance : ValidationRelevanceScope) (rows : List RowAddr)
    (cells : List CheckedCellPlacement) (selected : FieldId → Bool := fun _ => true) :
    Except CheckedIndexPreliminaryError (List IndexPreliminaryFinding) :=
  (model.nonrepeatableIndexFields.filter (selected ·.2)).flatMapM fun (groupPath, field) => do
    let declaration ← model.lookupUniqueId field |>.mapError .model
    let evaluations ← checked.requiredEvaluationsFor relevance rows cells declaration
      (.relativeTo groupPath) |>.mapError .required
    pure ((RequiredEvaluation.mandatoryAddresses evaluations).map fun address =>
      { address, kind := .mandatory })

/-- `nonrepeatableIndexFindings` gated from the slice summaries of one set of tables over `rows` and
`cells`. -/
def CheckedDocument.nonrepeatableIndexFindingsTabled (checked : CheckedDocument model)
    (relevance : ValidationRelevanceScope) (rows : List RowAddr)
    (cells : List CheckedCellPlacement) (selected : FieldId → Bool := fun _ => true) :
    Except CheckedIndexPreliminaryError (List IndexPreliminaryFinding) :=
  let gate := CheckedDocument.requiredGateTabled model relevance (.of model cells rows)
  (model.nonrepeatableIndexFields.filter (selected ·.2)).flatMapM fun (groupPath, field) => do
    let declaration ← model.lookupUniqueId field |>.mapError .model
    let evaluations ← checked.requiredEvaluationsWith relevance gate declaration
      (.relativeTo groupPath) |>.mapError .required
    pure ((RequiredEvaluation.mandatoryAddresses evaluations).map fun address =>
      { address, kind := .mandatory })

@[csimp] theorem CheckedDocument.nonrepeatableIndexFindings_eq_tabled :
    @CheckedDocument.nonrepeatableIndexFindings = @CheckedDocument.nonrepeatableIndexFindingsTabled := by
  funext model checked relevance rows cells selected
  unfold CheckedDocument.nonrepeatableIndexFindings CheckedDocument.nonrepeatableIndexFindingsTabled
    CheckedDocument.requiredEvaluationsFor
  rw [CheckedDocument.requiredGateTabled_eq]
  rfl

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

def placements (preliminary : CheckedIndexPreliminary model) : List CheckedCellPlacement :=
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

/-- `groupPresenceInput`'s derived state: what every presence operator reads. -/
def groupPresenceState (preliminary : CheckedIndexPreliminary model)
    (groupPath : GroupPath) (environment : Env)
    (relevance : GroupRelevance) (structuralError : Bool) (released : List RepeatableLevel := []) :
    Except CheckedGroupPresenceError GroupPresenceState :=
  (preliminary.groupPresenceInput groupPath environment relevance structuralError released).map (·.derive)

/-- `groupPresenceState` read from the slice summaries of the preliminary's tables. -/
def groupPresenceStateTabled (preliminary : CheckedIndexPreliminary model)
    (groupPath : GroupPath) (environment : Env)
    (relevance : GroupRelevance) (structuralError : Bool) (released : List RepeatableLevel := []) :
    Except CheckedGroupPresenceError GroupPresenceState :=
  model.groupPresenceStateFromTables preliminary.presence.get.val groupPath environment relevance
    structuralError (released := released)

@[csimp] theorem groupPresenceState_eq_tabled : @groupPresenceState = @groupPresenceStateTabled := by
  funext model preliminary groupPath environment relevance structuralError released
  unfold groupPresenceState groupPresenceStateTabled
  rw [groupPresenceInput_eq_tabled, groupPresenceInputTabled, FlatModel.groupPresenceStateFromTables_eq]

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
def withoutIndexFindings (checked : CheckedDocument model) : CheckedDocument model :=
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
    findings := (← stage.base.indexFindings (.of stage.defaulted []) (fun _ => false) .full groups) ++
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

/-- A partial call's index preliminary over `relevance`, with the keys it leaves silently unavailable among
`relevantAddress`. It stages no value. A repeatable nomination's empty key in a lone row among the rows the call
touches, `touchedRow`, is unavailable, its parent's other rows unseen, and so is a non-repeatable nomination's under
an S-value where its requirement would fire over the call's relevant `rows` and `cells`; neither draws a
finding. One key named alone in a group of two empty rows is thus unavailable, and draws its requirement beside
a field of the other row (kernel 31.3.1,
[partial keyed checkpoint](../../docs/sources/fc10b-partial-probes.md#src-fc10b-partial-keyed),
`DRepGate`, `DRepRows`, `DRootNF` and `DRepNF`; [touched-row checkpoint](../../docs/sources/fc10b-partial-probes.md#src-fc10b-partial-touched-rows),
`DRep3` and `DNestS`): the lone row is judged per parent, a nested group's field touching its row, and two of
three rows touched leave none lone. Every repeatable group's findings and the remaining
non-repeatable ones follow, each unavailable address no candidate. -/
def partialIndexPreliminary (checked : CheckedDocument model) (relevance : ValidationRelevanceScope)
    (relevantAddress : CellAddr → Bool) (touchedRow : RowAddr → Bool) (rows : List RowAddr)
    (cells : List CheckedCellPlacement) :
    Except CheckedIndexPreliminaryError
      ({ unavailable : List CellAddr // ∀ address ∈ unavailable, relevantAddress address = true } ×
        CheckedIndexPreliminary model) := do
  let (defaulted, required) := (← checked.nonrepeatableIndexFindings relevance rows cells).partition fun finding =>
    ((model.lookupUniqueId finding.address.field).toOption.bind (·.indexDefaultStored?)).isSome
  -- Each indexed level's rows read from the row table: filtering the touched rows per group grew with the
  -- groups times the rows (FC10b cold review, 2026-11-25).
  let loneRows := (model.repeatableGroups.filter (·.indexField.isSome)).flatMap fun group =>
    checked.indexDefaultsAmong group ((checked.source.rowsAtLevel group.level).filter touchedRow)
      (fun cell => observeCell .validation cell == .empty)
  let silentlyUnavailable :=
    (loneRows.map (·.address) ++ defaulted.map (·.address)).filter relevantAddress
  -- Filed once by address: each index candidate row tested its key against the whole list.
  let slots := silentlyUnavailable.length + 1
  let table := slotted slots CellAddr.slotKey silentlyUnavailable
  pure (⟨silentlyUnavailable, fun _ member => (List.mem_filter.mp member).2⟩, {
    base := checked
    defaulted := []
    findings := (← checked.indexFindings (.of [] []) (silentMember table slots) relevance model.repeatableGroups) ++
      required
  })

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

/-- Every nominated field's selected preliminary, each finished on first use over one stage derived once
(`SelectedIndexPreliminaries.of`). -/
def CheckedDocument.selectedIndexPreliminaries (checked : CheckedDocument model) :
    {get : FieldId → Except CheckedIndexPreliminaryError (CheckedIndexPreliminary model) //
      get = fun field => checked.applySelectedFullIndexPreliminary [field]} :=
  -- Every nominated field, the non-repeatable nominations' among them: a `.single` keyed read missing
  -- from the table derived its preliminary per read (cold review of P4, 2026-11-17).
  let entries := selectedThunks (Thunk.mk fun _ => checked.indexPreliminaryStage false)
    (model.repeatableGroups.filterMap (·.indexField) ++ model.nonrepeatableIndexFields.map (·.2))
  let slots := entries.length + 1
  let table := slotted slots (·.1) entries
  ⟨fun field => selectedAnswer checked field ((table.getD (field % slots) []).find? (·.1 == field)), by
    funext field
    rw [← List.head?_filter, slotted_filter _ _ _ (Nat.succ_pos _)
      (fun _ same => by rw [beq_iff_eq.mp same]), List.head?_filter]
    exact selectedAnswer_find checked field _⟩

/-- The selected preliminary of any list of fields, each finished over one stage derived on first use: a
computation run's parallel and joined-row steps each derived theirs over the whole document, so a model with
one such step per group computed in its groups squared (scaling guard, 2026-11-28). -/
def CheckedDocument.fieldsPreliminaries (checked : CheckedDocument model) :
    {get : List FieldId → Except CheckedIndexPreliminaryError (CheckedIndexPreliminary model) //
      get = fun fields => checked.applySelectedFullIndexPreliminary fields} :=
  let stage := Thunk.mk fun _ => checked.indexPreliminaryStage false
  -- Each step's groups read from the model's tables: filtering the model's groups per step grew a run with
  -- its steps times the groups.
  ⟨fun fields => stage.get >>= fun stage => stage.finish fields.contains (model.groupsIndexedAmong fields), by
    funext fields
    rw [FlatModel.groupsIndexedAmong_eq]
    rfl⟩

end A12Kernel
