module

public import A12Kernel.Elaboration.GroupPresenceInput
public import A12Kernel.Elaboration.CheckedDocument
public import A12Kernel.Semantics.ComputationCondition

@[expose] public section

/-! # Checked-document projection for resolved group presence -/

namespace A12Kernel

/-- Resolve a computation group's two content constituents from model ownership. Deeper fields
need no cell read once their physical row already supplies content; fixed descendants stay local. -/
def FlatModel.computationGroupSource (model : FlatModel) (groupPath : GroupPath) :
    ResolvedComputationGroupSource :=
  let scope := model.repeatableScopeForGroupPath groupPath
  { scope
    fields := ((model.groupSubtreeFields groupPath).filter (·.repeatableScope == scope)).map (·.id)
    rowLevels := (model.repeatableGroups.filter (groupPath.isPrefixOf ·.path)).map (·.level) }

/-- `computationGroupSource` reading the groups below the path from the tables (`groupsBelowAt`). -/
def FlatModel.computationGroupSourceFast (model : FlatModel) (groupPath : GroupPath) :
    ResolvedComputationGroupSource :=
  let scope := model.repeatableScopeForGroupPath groupPath
  { scope
    fields := ((model.groupSubtreeFields groupPath).filter (·.repeatableScope == scope)).map (·.id)
    rowLevels := (model.groupsBelowAt groupPath).map (·.level) }

@[csimp] theorem FlatModel.computationGroupSource_eq_fast : @computationGroupSource = @computationGroupSourceFast := by
  funext model groupPath
  rw [computationGroupSource, computationGroupSourceFast, groupsBelowAt_eq]

/-- Retain exact model-derived membership and content while binding the operand to the target row. -/
def ComputationGroupOperand.admitted (source : ComputationGroupOperand)
    (model : FlatModel) (scope : List RepeatableLevel) : Bool :=
  model.hasGroupPath source.reference.path &&
    source.content == model.computationGroupSource source.reference.path &&
    source.members == (model.groupSubtreeFields source.reference.path).map (·.id) &&
    source.reference.boundRepeatableScope == source.content.scope &&
    match source.starPath with
    | none => source.content.scope.isPrefixOf scope
    | some path =>
        model.repeatableAxesForScope? source.content.scope == some path.axes &&
          path.firstStar < path.axes.length && path.bindingScope.isPrefixOf scope

namespace CheckedDocument

/-- Specialize the model-owned slice calculation to a checked document and its later cell view. -/
def groupPresenceInputFromSlice (_checked : CheckedDocument model)
    (rows : List RowAddr) (cells : List CheckedCellPlacement)
    (groupPath : GroupPath) (environment : Env)
    (relevance : GroupRelevance) (structuralError : Bool)
    (silentErrorAddresses : List CellAddr := []) (released : List RepeatableLevel := []) :
    Except CheckedGroupPresenceError ResolvedGroupPresenceInput :=
  model.groupPresenceInputFromSlice rows cells groupPath environment relevance structuralError
    silentErrorAddresses released

/-- Derive one resolved validation-group slice using a later checked-cell placement view and every immutable source row. Full-validation and source-complete later views use this specialization. -/
def groupPresenceInputFromCells (checked : CheckedDocument model)
    (cells : List CheckedCellPlacement)
    (groupPath : GroupPath) (environment : Env)
    (relevance : GroupRelevance) (structuralError : Bool) (released : List RepeatableLevel := []) :
    Except CheckedGroupPresenceError ResolvedGroupPresenceInput :=
  checked.groupPresenceInputFromSlice checked.source.instantiatedRows cells
    groupPath environment relevance structuralError (released := released)

/-- Derive one resolved validation-group slice from the base checked document. Relevance and caller-supplied group errors remain explicit phase inputs; excess-row diagnostics do not enter ancestor cache-error state (spec/10 §5). -/
def groupPresenceInput (checked : CheckedDocument model)
    (groupPath : GroupPath) (environment : Env)
    (relevance : GroupRelevance) (structuralError : Bool) (released : List RepeatableLevel := []) :
    Except CheckedGroupPresenceError ResolvedGroupPresenceInput :=
  checked.groupPresenceInputFromCells checked.checkedCells groupPath environment
    relevance structuralError released

/-- `groupPresenceInput` read through the document's group-presence tables when it holds them. -/
def groupPresenceInputTabled (checked : CheckedDocument model)
    (groupPath : GroupPath) (environment : Env)
    (relevance : GroupRelevance) (structuralError : Bool) (released : List RepeatableLevel := []) :
    Except CheckedGroupPresenceError ResolvedGroupPresenceInput :=
  match checked.presence with
  | some tables => model.groupPresenceInputFromTables tables.get.val groupPath environment relevance
      structuralError (released := released)
  | none => checked.groupPresenceInputFromCells checked.checkedCells groupPath environment
      relevance structuralError released

@[csimp] theorem groupPresenceInput_eq_tabled : @groupPresenceInput = @groupPresenceInputTabled := by
  funext model checked groupPath environment relevance structuralError released
  unfold groupPresenceInputTabled
  split
  · rename_i tables _
    rw [FlatModel.groupPresenceInputFromTables_eq, tables.get.property.1, tables.get.property.2]
    rfl
  · rfl

/-- `groupPresenceInput`'s derived state: what every presence operator reads. -/
def groupPresenceState (checked : CheckedDocument model)
    (groupPath : GroupPath) (environment : Env)
    (relevance : GroupRelevance) (structuralError : Bool) (released : List RepeatableLevel := []) :
    Except CheckedGroupPresenceError GroupPresenceState :=
  (checked.groupPresenceInput groupPath environment relevance structuralError released).map (·.derive)

/-- `groupPresenceState` read from the slice summaries of the document's tables when it holds them. -/
def groupPresenceStateTabled (checked : CheckedDocument model)
    (groupPath : GroupPath) (environment : Env)
    (relevance : GroupRelevance) (structuralError : Bool) (released : List RepeatableLevel := []) :
    Except CheckedGroupPresenceError GroupPresenceState :=
  match checked.presence with
  | some tables => model.groupPresenceStateFromTables tables.get.val groupPath environment relevance
      structuralError (released := released)
  | none => (checked.groupPresenceInputFromCells checked.checkedCells groupPath environment
      relevance structuralError released).map (·.derive)

@[csimp] theorem groupPresenceState_eq_tabled : @groupPresenceState = @groupPresenceStateTabled := by
  funext model checked groupPath environment relevance structuralError released
  unfold groupPresenceState groupPresenceStateTabled
  rw [groupPresenceInput_eq_tabled]
  unfold groupPresenceInputTabled
  split
  · rw [FlatModel.groupPresenceStateFromTables_eq]
  · rfl

end CheckedDocument

end A12Kernel
