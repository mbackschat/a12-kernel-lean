module

public import A12Kernel.Elaboration.TemporalFirstFilledShape
public import A12Kernel.Elaboration.ComputationFormalInput
public import A12Kernel.Elaboration.DateTimeComputationApplication
public import A12Kernel.Elaboration.TemporalTargetPolicy
import all A12Kernel.Elaboration.FirstFilledPlacement
import all A12Kernel.Elaboration.TemporalFirstFilledShape

public section

/-! # DateTime `FirstFilledValue` at a fixed or a repeatable target

One carrier serves both address classes through the shared temporal site, including target-bound
selected entity lists. `FirstFilledPlacement` owns admission and reached-source order. Source and target share the ISO whole-second profile, and the target renders the selected exact
instant in the model zone.
-/

namespace A12Kernel

inductive DateTimeFirstFilledComputationElabError where
  | shape (cause : TemporalFirstFilledSiteElabError)
  | targetNotDateTime (path : List String)
  | targetPolicy (cause : DateTimeTargetElabError)
  deriving Repr, DecidableEq

/-- One ISO whole-second DateTime target, fixed or repeatable, and its source of the same carrier. -/
structure CheckedDateTimeFirstFilledComputation (model : FlatModel) where
  private mk ::
  shape : CheckedTemporalFirstFilledSite model
  dateTime : shape.carrier = .dateTimeIso
  targetPolicy : CheckedDateTimeTarget model

/-- Check the site, the ISO whole-second DateTime profile, and the target's policy at its own scope.
Alternate formats and materialized-document reconstruction remain
outside. -/
def checkDateTimeFirstFilledComputation
    (model : FlatModel) [FlatModel.Validity model] (declaringGroup : GroupPath) (targetField : FieldId)
    (authored : SurfaceFirstFilledSource) :
    Except DateTimeFirstFilledComputationElabError (CheckedDateTimeFirstFilledComputation model) := do
  let shape ← (checkTemporalFirstFilledSite model declaringGroup targetField authored).mapError .shape
  if dateTime : shape.carrier = .dateTimeIso then
    let targetPolicy ← (elaborateDateTimeTargetIn model shape.site.target.repeatableScope
      targetField).mapError .targetPolicy
    pure { shape, dateTime, targetPolicy }
  else throw (.targetNotDateTime shape.site.target.path)

/-- Project one checked DateTime cell to its exact instant before model-zone target rendering. -/
def dateTimeFirstFilledCellAt (addressed : CheckedAddressedCell) : TemporalComputationResult :=
  match observeCell .computation addressed.cell with
  | .value (.temporal (.dateTime instant _ _)) => .value instant
  | .value _ => .poison .malformed
  | .empty => .noValue
  | .unknown cause | .poison cause => .poison cause

/-- Select the first present exact instant or reached formal cause; exhaustion keeps the temporal no-value identity. -/
def evalDateTimeFirstFilledCells : List CheckedAddressedCell → TemporalComputationResult
  | [] => .noValue
  | addressed :: remaining =>
      match dateTimeFirstFilledCellAt addressed with
      | .noValue => evalDateTimeFirstFilledCells remaining
      | result => result

/-- A DateTime run's failure: the shared site's, or the target policy's rendering. -/
inductive DateTimeFirstFilledComputationFault where
  | site (cause : FirstFilledSiteFault)
  | target (cause : DateTimeTargetEvaluationFault)
  deriving Repr, DecidableEq

/-- One instance's DateTime selection retained under its exact target address. -/
structure DateTimeFirstFilledComputationOutcome where
  targetField : CellAddr
  outcome : DateTimeTargetOutcome
  deriving Repr, DecidableEq

/-- One checked DateTime result backed by the common DateTime channels over exact cell addresses. -/
structure DateTimeFirstFilledComputationRunView (model : FlatModel) (ResidualMessage : Type) where
  private mk ::
  operation : CheckedDateTimeFirstFilledComputation model
  dateTime : DateTimeComputationRunView ResidualMessage CellAddr

namespace CheckedDateTimeFirstFilledComputation

def targetField (operation : CheckedDateTimeFirstFilledComputation model) : FieldId :=
  operation.shape.site.targetField

def target (operation : CheckedDateTimeFirstFilledComputation model) : FlatFieldDecl :=
  operation.shape.site.target

def referencesWith (operation : CheckedDateTimeFirstFilledComputation model) (field : FieldId)
    (filterReads : CorrelatedHaving → Bool) : Bool :=
  operation.shape.referencesWith field filterReads

/-- The fields `referencesWith` reads whatever the filters read, where the source lists them. -/
def fieldIds? (operation : CheckedDateTimeFirstFilledComputation model) : Option (List FieldId) := operation.shape.fieldIds?

theorem referencesWith_eq_fieldIds {operation : CheckedDateTimeFirstFilledComputation model} {ids : List FieldId}
    (listed : operation.fieldIds? = some ids) (field : FieldId) (filterReads : CorrelatedHaving → Bool) :
    operation.referencesWith field filterReads = ids.contains field :=
  CheckedTemporalFirstFilledSite.referencesWith_eq_fieldIds listed field filterReads

/-- `fieldIds?` widened to filtered stars whose filters list their producers. -/
def filteredIds? (havingIds? : CorrelatedHaving → Option (List FieldId))
    (operation : CheckedDateTimeFirstFilledComputation model) : Option (List FieldId) :=
  operation.shape.filteredIds? havingIds?

theorem referencesWith_eq_filteredIds {havingIds? : CorrelatedHaving → Option (List FieldId)}
    {operation : CheckedDateTimeFirstFilledComputation model} {ids : List FieldId}
    (listed : operation.filteredIds? havingIds? = some ids) (field : FieldId) (filterReads : CorrelatedHaving → Bool)
    (filterAgree : ∀ having havingIds, havingIds? having = some havingIds → filterReads having = havingIds.contains field) :
    operation.referencesWith field filterReads = ids.contains field :=
  CheckedTemporalFirstFilledSite.referencesWith_eq_filteredIds listed field filterReads filterAgree

def referencesField (operation : CheckedDateTimeFirstFilledComputation model) : FieldId → Bool :=
  fun field => operation.referencesWith field (·.referencesField field)

theorem excludesTarget (operation : CheckedDateTimeFirstFilledComputation model) :
    operation.referencesWith operation.targetField (·.forbidsTarget operation.targetField) = false :=
  operation.shape.excludesTarget

/-- Scan the source at one target instance's environment, then render the selected instant. -/
def evaluateAt (operation : CheckedDateTimeFirstFilledComputation model)
    (input : CheckedDocument model) (read : CellAddr → Except CheckedDocumentError CheckedCell)
    (target : CellAddr) (environment : Env) (world : Option World := none)
    (columns : SemanticIndexColumnReader := input.resolveSemanticIndexColumnWith read) :
    Except DateTimeFirstFilledComputationFault DateTimeFirstFilledComputationOutcome := do
  let resolved ← (operation.shape.site.source.resolveAt input read environment world columns).mapError
    (.site ∘ .source)
  let outcome ← (operation.targetPolicy.evaluate (evaluateFirstFilledSource resolved .poison (fun resolved => evalDateTimeFirstFilledCells resolved.cells))).mapError
    .target
  pure { targetField := target, outcome }

/-- Run at the fixed target's single instance, or at every instantiated row of a repeatable target's
scope with a clear at each over-limit row. -/
def executeWithRead (operation : CheckedDateTimeFirstFilledComputation model)
    (input : CheckedDocument model) (read : CellAddr → Except CheckedDocumentError CheckedCell)
    (world : Option World := none) :
    Except DateTimeFirstFilledComputationFault (List DateTimeFirstFilledComputationOutcome) :=
  operation.shape.site.instances input (.site ∘ .targetRows) (.site ∘ .targetEnvironment)
    (fun target _ => pure { targetField := target, outcome := .noValue })
    (operation.evaluateAt (world := world) input read)

def execute (operation : CheckedDateTimeFirstFilledComputation model)
    (input : CheckedDocument model) (world : Option World := none) :
    Except DateTimeFirstFilledComputationFault (List DateTimeFirstFilledComputationOutcome) :=
  operation.executeWithRead input input.read world

/-- Classify caller-view outcomes against immutable source target state through the shared DateTime
result owner. -/
def executeResultWithRead (operation : CheckedDateTimeFirstFilledComputation model)
    (input : CheckedDocument model) (read : CellAddr → Except CheckedDocumentError CheckedCell)
    (residualMessages : List ResidualMessage) (world : Option World := none) :
    Except DateTimeFirstFilledComputationFault
      (DateTimeFirstFilledComputationRunView model ResidualMessage) := do
  let outcomes ← operation.executeWithRead input read world
  pure { operation
         dateTime := DateTimeComputationRunView.fromOutcomesAt input.sourceDateTimeTargetStateAt
           residualMessages
           (outcomes.map fun entry => (entry.targetField, entry.outcome)) }

def executeResult (operation : CheckedDateTimeFirstFilledComputation model)
    (input : CheckedDocument model) (residualMessages : List ResidualMessage) (world : Option World := none) :
    Except DateTimeFirstFilledComputationFault
      (DateTimeFirstFilledComputationRunView model ResidualMessage) :=
  operation.executeResultWithRead input input.read residualMessages world

end CheckedDateTimeFirstFilledComputation

namespace DateTimeFirstFilledComputationRunView

/-- Apply retained source-relative actions to exact DateTime cell-state projections from a separate
checked document of the same model. -/
def applyToChecked (view : DateTimeFirstFilledComputationRunView model ResidualMessage)
    (destination : CheckedDocument model) :
    Except (DateTimeComputationRunView.DateTimeComputationRunApplicationError CellAddr)
      (DateTimeComputationDestination CellAddr) :=
  view.dateTime.applyTo destination.sourceDateTimeTargetStateAt

end DateTimeFirstFilledComputationRunView

/-- Failure while composing selected formal-input preparation with DateTime `FirstFilledValue`. -/
abbrev DateTimeFirstFilledCheckedResultFault := ComputationFormalInputRunFault DateTimeFirstFilledComputationFault

namespace CheckedDateTimeFirstFilledComputation

/-- Bind every source declaration and the computed target to the shared eager inventory. -/
def formalInputPlan (operation : CheckedDateTimeFirstFilledComputation model) :
    Except ComputationFormalInputPlanError (CheckedComputationFormalInputPlan model) :=
  operation.shape.site.formalInputPlan

/-- Prepare the selected sources once, retain every eager finding, and run lazily through the
prepared read. -/
def executeResultWithFormalInputs (operation : CheckedDateTimeFirstFilledComputation model)
    (input : CheckedDocument model) (world : Option World := none) :
    Except DateTimeFirstFilledCheckedResultFault
      (DateTimeFirstFilledComputationRunView model ComputationFormalInputFinding) :=
  runWithFormalInputs operation.formalInputPlan input (operation.executeResultWithRead (world := world) input)

end CheckedDateTimeFirstFilledComputation

end A12Kernel
