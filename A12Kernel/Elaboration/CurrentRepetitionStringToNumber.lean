module

public import A12Kernel.Elaboration.CurrentRepetitionComputation
public import A12Kernel.Elaboration.AddressedFieldValueAsString
public import A12Kernel.Elaboration.AddressedFieldValueAsNumber
public import A12Kernel.Elaboration.ComputationFormalInput
public import A12Kernel.Elaboration.StringToNumberComputationRun
public import A12Kernel.Semantics.StringCascade

public section

/-! # CurrentRepetition String-to-Number cascade -/

namespace A12Kernel

/-- Fail-closed admission errors for one maintained inverse cross-family repeatable cascade. -/
inductive CurrentRepetitionStringToNumberElabError where
  | source (cause : CurrentRepetitionSourceElabError)
  | string (cause : AddressedFieldValueAsStringElabError)
  | number (cause : AddressedFieldValueAsNumberElabError)
  | groupMismatch (source declaring : GroupPath)
  | stringScope (actual : List RepeatableLevel)
  | numberScope (actual : List RepeatableLevel)
  | dependency (expected actual : FieldId)
  | reverseDependency (field : FieldId)
  deriving Repr, DecidableEq

/-- One checked `CurrentRepetition(group) > 0` guarded `FieldValueAsString` producer followed by same-row `FieldValueAsNumber` over that String target. The shape is finite and carries no generic condition tree or scheduler. -/
structure CheckedCurrentRepetitionStringToNumberCascade (model : FlatModel) where
  private mk ::
  source : CheckedCurrentRepetitionSource model
  string : CheckedAddressedFieldValueAsString model
  number : CheckedAddressedFieldValueAsNumber model
  groupMatches : source.path = string.declaringGroup
  stringScope :
    string.targetDeclaration.repeatableScope = source.completeScope
  numberScope :
    number.placement.targetDeclaration.repeatableScope = source.completeScope
  dependency :
    number.placement.sourceDeclaration.id = string.targetField
  noReverseDependency :
    string.sourceDeclaration.id ≠ number.placement.targetField

/-- Check only the exact complete-scope inverse cascade and its authored dependency edge. -/
def checkCurrentRepetitionStringToNumberCascade
    (model : FlatModel) (declaringGroup : GroupPath)
    (group : SurfaceGroupPath)
    (stringTarget : FieldId) (stringSource : SurfaceFieldPath)
    (numberTarget : FieldId) (numberSource : SurfaceTextFieldOperand) :
    Except CurrentRepetitionStringToNumberElabError
      (CheckedCurrentRepetitionStringToNumberCascade model) := do
  let source ← checkCurrentRepetitionSource model declaringGroup group
    |>.mapError .source
  let string ←
    checkAddressedFieldValueAsString model declaringGroup stringTarget stringSource
      |>.mapError .string
  let number ←
    checkAddressedFieldValueAsNumber model declaringGroup numberTarget numberSource
      |>.mapError .number
  if hGroup : source.path = string.declaringGroup then
    if hStringScope : string.targetDeclaration.repeatableScope =
        source.completeScope then
      if hNumberScope : number.placement.targetDeclaration.repeatableScope =
          source.completeScope then
        if hDependency : number.placement.sourceDeclaration.id =
            string.targetField then
          if hReverse : string.sourceDeclaration.id =
              number.placement.targetField then
            throw (.reverseDependency number.placement.targetField)
          else
            pure {
              source
              string
              number
              groupMatches := hGroup
              stringScope := hStringScope
              numberScope := hNumberScope
              dependency := hDependency
              noReverseDependency := hReverse
            }
        else
          throw (.dependency string.targetField
            number.placement.sourceDeclaration.id)
      else throw (.numberScope number.placement.targetDeclaration.repeatableScope)
    else throw (.stringScope string.targetDeclaration.repeatableScope)
  else throw (.groupMismatch source.path string.declaringGroup)

/-- Exact typed outcomes for one selected row. -/
structure CurrentRepetitionStringToNumberRowOutcomes where
  coordinate : Nat
  string : SourcedStringTargetOutcome CellAddr
  number : SourcedNumericTargetOutcome CellAddr
  deriving Repr, DecidableEq

/-- Exact typed outcomes in physical row encounter order. -/
structure CurrentRepetitionStringToNumberOutcomes where
  rows : List CurrentRepetitionStringToNumberRowOutcomes
  deriving Repr, DecidableEq

/-- One completed inverse cross-family run paired with its call-global direct-field formal-input inventory. -/
structure CurrentRepetitionStringToNumberFormalInputRunView
    (model : FlatModel) where
  private mk ::
  phases : StringToNumberComputationRunView
    ComputationFormalInputFinding Unit CellAddr
  formalErrorsInOperands : List ComputationFormalInputFinding

/-- The complete structural coordinates and String outcomes produced before dependency projection and Number execution begin. -/
structure CurrentRepetitionStringToNumberStringPhase where
  private mk ::
  coordinates : List Nat
  outcomes : List (SourcedStringTargetOutcome CellAddr)
  deriving Repr, DecidableEq

/-- Structural, dependency-projection, or typed leaf failures of the bounded executor. -/
inductive CurrentRepetitionStringToNumberFault where
  | rows (cause : ActualRowEnvironmentError)
  | rowCardinality (actual : Nat)
  | coordinate (cause : EnvBindingError)
  | guardNotTrue (coordinate : Nat)
  | string (cause : AddressedFieldValueAsStringFault)
  | dependency (cause : StringDependencyFault)
  | number (cause : AddressedFieldValueAsNumberFault)
  | outcomeCardinality (target : FieldId) (actual : Nat)
  deriving Repr, DecidableEq

/-- Failure while composing the checked call-global inventory with the fixed inverse cascade. -/
inductive CurrentRepetitionStringToNumberCheckedResultFault where
  | formalInput (cause : ComputationFormalInputPlanError)
  | preliminary (cause : CheckedIndexPreliminaryError)
  | execution (formalErrorsInOperands : List ComputationFormalInputFinding)
      (cause : CurrentRepetitionStringToNumberFault)
  | assembly (formalErrorsInOperands : List ComputationFormalInputFinding)
      (cause : ComputationReportAssemblyFault)
  deriving Repr, DecidableEq

namespace CheckedCurrentRepetitionStringToNumberCascade

/-- Keep the structural coordinate separate from both real field edges. -/
def analyze (plan : CheckedCurrentRepetitionStringToNumberCascade model) :
    CurrentRepetitionCascadeAnalysis := {
  structuralGroup := plan.source.path
  scope := plan.source.completeScope
  fieldDependencies := [
    (plan.string.targetField, [plan.string.sourceDeclaration.id]),
    (plan.number.placement.targetField,
      [plan.number.placement.sourceDeclaration.id])]
}

/-- Evaluate the sole admitted guard through the shared checked coordinate owner. -/
def evaluatePositiveGuardAt
    (plan : CheckedCurrentRepetitionStringToNumberCascade model)
    (environment : Env) : Except EnvBindingError (Nat × Bool) :=
  plan.source.evaluatePositiveGuardAt environment

private def dependencyCells
    (strings : List (SourcedStringTargetOutcome CellAddr)) :
    Except StringDependencyFault (List (CellAddr × CheckedCell)) :=
  strings.mapM fun outcome => do
    let dependency ← StringDependencyCell.ofOutcome outcome.outcome
    pure (outcome.targetField, dependency.checked)

private def readAfterString (input : CheckedDocument model)
    (dependencies : List (CellAddr × CheckedCell))
    (address : CellAddr) : Except CheckedDocumentError CheckedCell :=
  match dependencies.find? fun dependency => dependency.1 == address with
  | some dependency => .ok dependency.2
  | none => input.read address

/-- Execute the row/guard checks through one caller-supplied read and complete every String target before projecting any completion to the Number consumer. -/
def executeStringPhaseWithRead
    (plan : CheckedCurrentRepetitionStringToNumberCascade model)
    (patterns : PreparedFlatStringPatterns model compilePattern)
    (input : CheckedDocument model)
    (read : CellAddr → Except CheckedDocumentError CheckedCell) :
    Except CurrentRepetitionStringToNumberFault
      CurrentRepetitionStringToNumberStringPhase := do
  let environments ← plan.string.targetEnvironments input |>.mapError .rows
  if environments.isEmpty then throw (.rowCardinality 0)
  let coordinates ← environments.mapM fun environment => do
    let guard ← plan.evaluatePositiveGuardAt environment
      |>.mapError .coordinate
    if !guard.2 then throw (.guardNotTrue guard.1)
    pure guard.1
  let outcomes ← plan.string.executeWithRead patterns input read
    |>.mapError .string
  if outcomes.length != environments.length then
    throw (.outcomeCardinality plan.string.targetField outcomes.length)
  pure { coordinates, outcomes }

/-- Preserve the immutable-document String-phase entry point. -/
def executeStringPhase
    (plan : CheckedCurrentRepetitionStringToNumberCascade model)
    (patterns : PreparedFlatStringPatterns model compilePattern)
    (input : CheckedDocument model) :
    Except CurrentRepetitionStringToNumberFault
      CurrentRepetitionStringToNumberStringPhase :=
  plan.executeStringPhaseWithRead patterns input
    (CheckedAddressedFieldValueAsString.readSource input)

/-- Project the complete String phase through the existing dependency-cell boundary, then execute every addressed Number target. -/
def executeNumberPhase
    (plan : CheckedCurrentRepetitionStringToNumberCascade model)
    (input : CheckedDocument model)
    (string : CurrentRepetitionStringToNumberStringPhase) :
    Except CurrentRepetitionStringToNumberFault
      (List (SourcedNumericTargetOutcome CellAddr)) := do
  let dependencies ← dependencyCells string.outcomes |>.mapError .dependency
  let outcomes ← plan.number.executeWithRead input
      (readAfterString input dependencies) |>.mapError .number
  if outcomes.length != string.coordinates.length then
    throw (.outcomeCardinality plan.number.placement.targetField
      outcomes.length)
  pure outcomes

/-- Assemble completed typed phases without collapsing either family or the structural coordinate. -/
def assemblePhases
    (string : CurrentRepetitionStringToNumberStringPhase)
    (number : List (SourcedNumericTargetOutcome CellAddr)) :
    CurrentRepetitionStringToNumberOutcomes := {
  rows := (string.coordinates.zip (string.outcomes.zip number)).map fun
    | (coordinate, string, number) => { coordinate, string, number }
}

/-- Execute the fixed positive guard through one initial caller-supplied read, then expose each completed String outcome only to the Number conversion at that exact address. -/
def executeWithRead
    (plan : CheckedCurrentRepetitionStringToNumberCascade model)
    (patterns : PreparedFlatStringPatterns model compilePattern)
    (input : CheckedDocument model)
    (read : CellAddr → Except CheckedDocumentError CheckedCell) :
    Except CurrentRepetitionStringToNumberFault
      CurrentRepetitionStringToNumberOutcomes := do
  let string ← plan.executeStringPhaseWithRead patterns input read
  let number ← plan.executeNumberPhase input string
  pure (assemblePhases string number)

/-- Preserve the immutable-document entry point when no earlier preparation feeds the direct source. -/
def execute (plan : CheckedCurrentRepetitionStringToNumberCascade model)
    (patterns : PreparedFlatStringPatterns model compilePattern)
    (input : CheckedDocument model) :
    Except CurrentRepetitionStringToNumberFault
      CurrentRepetitionStringToNumberOutcomes := do
  let string ← plan.executeStringPhase patterns input
  let number ← plan.executeNumberPhase input string
  pure (assemblePhases string number)

/-- Execute through one fallback read and project the already-sourced addressed phases through the existing family-preserving String-to-Number view. -/
def executeResultWithRead
    (plan : CheckedCurrentRepetitionStringToNumberCascade model)
    (patterns : PreparedFlatStringPatterns model compilePattern)
    (input : CheckedDocument model)
    (read : CellAddr → Except CheckedDocumentError CheckedCell)
    (numberPayloadAt : CellAddr → NumberPayload)
    (numberMessages : List (ComputationFormalMessage NumberPayload))
    (stringResidualMessages : List StringResidual) :
    Except CurrentRepetitionStringToNumberFault
      (StringToNumberComputationRunView
        StringResidual NumberPayload CellAddr) := do
  let outcomes ← plan.executeWithRead patterns input read
  pure {
    string := StringComputationRunView.fromSourcedOutcomes
      stringResidualMessages (outcomes.rows.map (·.string))
    number := NumericComputationRunView.fromSourceOutcomesWithMessages
      MessagePointer.ofCellAddr numberPayloadAt numberMessages
      (outcomes.rows.map (·.number))
  }

/-- Execute the fixed cascade against the immutable document and retain the two family results separately. -/
def executeResult (plan : CheckedCurrentRepetitionStringToNumberCascade model)
    (patterns : PreparedFlatStringPatterns model compilePattern)
    (input : CheckedDocument model)
    (numberPayloadAt : CellAddr → NumberPayload)
    (numberMessages : List (ComputationFormalMessage NumberPayload))
    (stringResidualMessages : List StringResidual) :
    Except CurrentRepetitionStringToNumberFault
      (StringToNumberComputationRunView
        StringResidual NumberPayload CellAddr) := do
  let outcomes ← plan.execute patterns input
  pure {
    string := StringComputationRunView.fromSourcedOutcomes
      stringResidualMessages (outcomes.rows.map (·.string))
    number := NumericComputationRunView.fromSourceOutcomesWithMessages
      MessagePointer.ofCellAddr numberPayloadAt numberMessages
      (outcomes.rows.map (·.number))
  }

/-- Bind both analyzed operations to one call-global direct-field inventory. -/
def formalInputPlan
    (plan : CheckedCurrentRepetitionStringToNumberCascade model) :
    Except ComputationFormalInputPlanError
      (CheckedComputationFormalInputPlan model) :=
  checkImplicitGuardFormalInputOperations model plan.analyze.fieldDependencies

/-- Preserve the Number declaration's formal-text regime while adding only the selected generated index finding at the first phase boundary. -/
def preparedStringSourceRead
    (preliminary : CheckedIndexPreliminary model)
    (address : CellAddr) : Except CheckedDocumentError CheckedCell := do
  let base ← CheckedAddressedFieldValueAsString.readSource preliminary.base address
  pure (preliminary.annotateCell address base)

/-- Prepare the selected direct Number source once, then retain the eager inventory beside the two independently typed result channels. -/
def executeResultWithFormalInputs
    (plan : CheckedCurrentRepetitionStringToNumberCascade model)
    (patterns : PreparedFlatStringPatterns model compilePattern)
    (input : CheckedDocument model) :
    Except CurrentRepetitionStringToNumberCheckedResultFault
      (CurrentRepetitionStringToNumberFormalInputRunView model) := do
  let inputPlan ← plan.formalInputPlan |>.mapError .formalInput
  let prepared ← inputPlan.prepare input |>.mapError .preliminary
  let noResidual := ([] : List ComputationFormalInputFinding)
  match plan.executeResultWithRead patterns input
      (preparedStringSourceRead prepared.preliminary) (fun _ => ()) []
      noResidual with
  | .error cause =>
      .error (.execution prepared.formalErrorsInOperands cause)
  | .ok phases =>
      (ComputationFormalInputFinding.assembleResult prepared.formalErrorsInOperands {
        phases
        formalErrorsInOperands := prepared.formalErrorsInOperands })
        |>.mapError (.assembly prepared.formalErrorsInOperands)

end CheckedCurrentRepetitionStringToNumberCascade

end A12Kernel
