module

public import A12Kernel.Elaboration.CheckedIndexPreliminaryCore

public section

/-! # Checked full and partial generated-preliminary findings

This boundary derives generated index mandatory and uniqueness findings from one immutable checked document. One declaration/row/cell eligibility projection stages an Enumeration S-value in the full validation view, and in a computation call where that call's own non-repeatable check fires, and turns the same address into cause-free silent unavailability in partial validation. The partial view selects index candidates before duplicate construction and combines the generated required evaluator without merging their roles. An empty ordinary required field remains computation-ignored, while an empty index key carries `indexRequired`, which a computation reading it treats as poison and reports among its formal operand errors.
-/

namespace A12Kernel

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

/-- The source rows a partial view's group reads see: those its relevance covers. -/
def partialRelevantRows (relevance : ValidationRelevanceScope) (base : CheckedDocument model) :
    List RowAddr :=
  base.source.instantiatedRows.filter (relevanceCoversRow relevance model)

/-- The cells a partial view's group reads see: its relevant prepared cells with their generated
requirement, and a required finding at each fired omission no cell is placed at. Requirements and placed
addresses are filed by address once: tested against the lists, each cell cost the requirements and each
requirement the cells. -/
def partialPlacements (relevance : ValidationRelevanceScope) (index : CheckedIndexPreliminary model)
    (required : List RequiredEvaluation) : List CheckedCellPlacement :=
  let requiredSlots := required.length + 1
  let requiredAt := slotted requiredSlots (·.address.slotKey) required
  let annotate (address : CellAddr) (cell : CheckedCell) : CheckedCell :=
    match ((requiredAt.getD (address.slotKey % requiredSlots) []).find? (·.address == address)).map (·.verdict) with
    | some (Verdict.fired .omission) => cell.withFinding .required
    | _ => cell
  let placed := (index.placements.filter fun placement =>
    partialAddressRelevant model relevance placement.address).map fun placement =>
    { placement with cell := annotate placement.address placement.cell }
  let placedSlots := placed.length + 1
  let placedAt := slotted placedSlots (·.address.slotKey) placed
  let absent := required.filterMap fun evaluation =>
    if evaluation.verdict != .fired .omission ||
        (placedAt.getD (evaluation.address.slotKey % placedSlots) []).any fun placement =>
          placement.address == evaluation.address then
      none
    else
      some {
        address := evaluation.address
        cell := (checkAdmittedRawCell .empty).withFinding .required
      }
  placed ++ absent

/-- One call-local partial generated-preliminary view. Silent default suppression, index findings, and ordinary-required outcomes remain separate while sharing the same immutable checked input. -/
structure CheckedPartialPreliminary (model : FlatModel) where
  private mk ::
  relevance : ValidationRelevanceScope
  index : CheckedIndexPreliminary model
  silentlyUnavailable : List CellAddr
  required : List RequiredEvaluation
  silentRelevant : ∀ address, address ∈ silentlyUnavailable →
    partialAddressRelevant model relevance address = true
  /-- The generated requirements filed by address, built when first read: every read of a relevant cell
  looked its requirement up in the list. -/
  requiredAt : Thunk (Array (List RequiredEvaluation)) :=
    Thunk.mk fun _ => slotted (required.length + 1) (·.address.slotKey) required
  requiredAt_eq : requiredAt.get = slotted (required.length + 1) (·.address.slotKey) required := by rfl
  /-- The silently unavailable cells filed by address, built when first read: every read of a relevant cell
  tested its address against the list, which holds a key per parent the call touches in one row. -/
  silentAt : Thunk (Array (List CellAddr)) :=
    Thunk.mk fun _ => slotted (silentlyUnavailable.length + 1) CellAddr.slotKey silentlyUnavailable
  silentAt_eq : silentAt.get = slotted (silentlyUnavailable.length + 1) CellAddr.slotKey silentlyUnavailable := by
    rfl
  /-- Group-presence tables over the view's slice, built when first read: each group read filtered the
  document's rows and rebuilt its cells. -/
  presence : Thunk {tables : GroupPresenceTables model //
      tables.cells = partialPlacements relevance index required ∧
        tables.rows = partialRelevantRows relevance index.base} :=
    Thunk.mk fun _ => ⟨.of model (partialPlacements relevance index required)
      (partialRelevantRows relevance index.base), rfl, rfl⟩

namespace CheckedPartialPreliminary

/-- Whether the normalized call-local relevance set covers one exact model address. Structural validity remains checked separately by the base read. -/
def isAddressRelevant (view : CheckedPartialPreliminary model)
    (address : CellAddr) : Bool :=
  partialAddressRelevant model view.relevance address

def requiredVerdictAt? (view : CheckedPartialPreliminary model)
    (address : CellAddr) : Option Verdict :=
  (view.required.find? fun evaluation =>
    evaluation.address == address).map (·.verdict)

/-- `requiredVerdictAt?` read from its slot, answered before hashing when the view holds no requirement. -/
def requiredVerdictAtFast? (view : CheckedPartialPreliminary model) (address : CellAddr) : Option Verdict :=
  if view.required.isEmpty then none else
  ((view.requiredAt.get.getD (address.slotKey % (view.required.length + 1)) []).find? fun evaluation =>
    evaluation.address == address).map (·.verdict)

@[csimp] theorem requiredVerdictAt?_eq_fast : @requiredVerdictAt? = @requiredVerdictAtFast? := by
  funext model view address
  unfold requiredVerdictAt? requiredVerdictAtFast?
  split
  · rename_i empty
    rw [List.isEmpty_iff.mp empty]
    rfl
  rw [view.requiredAt_eq]
  simp only [← List.head?_filter]
  rw [slotted_filter _ _ _ (Nat.succ_pos _) (fun _ same => by rw [beq_iff_eq.mp same])]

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

/-- Whether `address` is silently unavailable, tested in its slot. -/
def isSilentlyUnavailable (view : CheckedPartialPreliminary model) (address : CellAddr) : Bool :=
  (view.silentAt.get.getD (address.slotKey % (view.silentlyUnavailable.length + 1)) []).contains address

theorem isSilentlyUnavailable_eq (view : CheckedPartialPreliminary model) (address : CellAddr) :
    view.isSilentlyUnavailable address = view.silentlyUnavailable.contains address := by
  unfold isSilentlyUnavailable
  rw [view.silentAt_eq, slotted_contains _ (Nat.succ_pos _)]

/-- `readAuthoredValidation` testing silent unavailability in its slot. -/
def readAuthoredValidationFast (view : CheckedPartialPreliminary model)
    (address : CellAddr) :
    Except CheckedIndexPreliminaryError PartialValidationCellRead := do
  if !view.isAddressRelevant address then
    throw (.nonRelevantAddress address)
  else if view.isSilentlyUnavailable address then
    pure .silentlyUnavailable
  else
    let cell ← view.index.readAuthoredValidation address |>.mapError .document
    pure (.checked (view.annotateRequiredCell address cell))

@[csimp] theorem readAuthoredValidation_eq_fast : @readAuthoredValidation = @readAuthoredValidationFast := by
  funext model view address
  unfold readAuthoredValidation readAuthoredValidationFast
  rw [isSilentlyUnavailable_eq]

def groupPresenceInput (view : CheckedPartialPreliminary model)
    (groupPath : GroupPath) (environment : Env)
    (structuralError : Bool) :
    Except CheckedGroupPresenceError ResolvedGroupPresenceInput :=
  view.index.base.groupPresenceInputFromSlice (partialRelevantRows view.relevance view.index.base)
    (partialPlacements view.relevance view.index view.required)
    groupPath environment
    (view.relevance.groupRelevance model groupPath environment)
    structuralError view.silentlyUnavailable

/-- `groupPresenceInput` read through the view's group-presence tables. -/
def groupPresenceInputTabled (view : CheckedPartialPreliminary model)
    (groupPath : GroupPath) (environment : Env)
    (structuralError : Bool) :
    Except CheckedGroupPresenceError ResolvedGroupPresenceInput :=
  model.groupPresenceInputFromTables view.presence.get.val groupPath environment
    (view.relevance.groupRelevance model groupPath environment) structuralError view.silentlyUnavailable

@[csimp] theorem groupPresenceInput_eq_tabled : @groupPresenceInput = @groupPresenceInputTabled := by
  funext model view groupPath environment structuralError
  rw [groupPresenceInputTabled, FlatModel.groupPresenceInputFromTables_eq, view.presence.get.property.1,
    view.presence.get.property.2]
  rfl

/-- `groupPresenceInput`'s derived state: what every presence operator reads. -/
def groupPresenceState (view : CheckedPartialPreliminary model)
    (groupPath : GroupPath) (environment : Env) (structuralError : Bool) :
    Except CheckedGroupPresenceError GroupPresenceState :=
  (view.groupPresenceInput groupPath environment structuralError).map (·.derive)

/-- `groupPresenceState` read from the slice summaries of the view's tables. -/
def groupPresenceStateTabled (view : CheckedPartialPreliminary model)
    (groupPath : GroupPath) (environment : Env) (structuralError : Bool) :
    Except CheckedGroupPresenceError GroupPresenceState :=
  model.groupPresenceStateFromTables view.presence.get.val groupPath environment
    (view.relevance.groupRelevance model groupPath environment) structuralError view.silentlyUnavailable

@[csimp] theorem groupPresenceState_eq_tabled : @groupPresenceState = @groupPresenceStateTabled := by
  funext model view groupPath environment structuralError
  unfold groupPresenceState groupPresenceStateTabled
  rw [groupPresenceInput_eq_tabled, groupPresenceInputTabled, FlatModel.groupPresenceStateFromTables_eq]

end CheckedPartialPreliminary

namespace CheckedDocument

private def applyPartialGeneratedPreliminaryNormalized
    (checked : CheckedDocument model)
    (relevance : ValidationRelevanceScope) :
    Except CheckedIndexPreliminaryError (CheckedPartialPreliminary model) := do
  let checked := checked.withoutIndexFindings
  let rows := checked.source.instantiatedRows.filter
    (relevanceCoversRow relevance model)
  let cells := checked.checkedCells.filter (partialAddressRelevant model relevance ·.address)
  let (unavailable, index) ←
    checked.partialIndexPreliminary relevance (partialAddressRelevant model relevance)
      (relevanceCoversRow relevance model) rows cells
  pure {
    relevance
    index
    silentlyUnavailable := unavailable.val
    required := ← checked.requiredEvaluations relevance rows cells |>.mapError .required
    silentRelevant := unavailable.property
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

/-- A partial call over a relevant set is the partial scope over that set. -/
theorem applyPartialGeneratedPreliminary_eq (checked : CheckedDocument model)
    (relevantEntities : List RelevantEntityPattern) :
    checked.applyPartialGeneratedPreliminary relevantEntities =
      checked.applyPartialGeneratedPreliminaryForScope (.partialSet relevantEntities) := by
  unfold applyPartialGeneratedPreliminary; rfl

end CheckedDocument

/-- A document's full-relevance partial view, derived when first read. A parallel rule reads a key-only
joined row through it, and each such read derived it again over the whole document; full validation
holds one per document (`FullValidationInput.fullView`). -/
structure FullScopePartialView (base : CheckedDocument model) where
  get : Thunk (Except CheckedIndexPreliminaryError (CheckedPartialPreliminary model))
  get_eq : get.get = base.applyPartialGeneratedPreliminaryForScope .full

/-- The view of `base`, derived on first read. -/
def FullScopePartialView.of (base : CheckedDocument model) : FullScopePartialView base :=
  ⟨Thunk.mk fun _ => base.applyPartialGeneratedPreliminaryForScope .full, rfl⟩

end A12Kernel
