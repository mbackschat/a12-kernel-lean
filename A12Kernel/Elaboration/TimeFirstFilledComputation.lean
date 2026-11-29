module

public import A12Kernel.Elaboration.TemporalFirstFilledShape
public import A12Kernel.Elaboration.ComputationFormalInput
public import A12Kernel.Elaboration.TimeComputation
import all A12Kernel.Elaboration.FirstFilledPlacement
import all A12Kernel.Elaboration.TemporalFirstFilledShape

public section

/-! # Time `FirstFilledValue` at a fixed or a repeatable target

One carrier serves both address classes through the shared temporal site, including target-bound
selected entity lists. `FirstFilledPlacement` owns admission and reached-source order. Source and target share the whole-second `HH:mm:ss` profile, and the target's clock format
renders the selected clock.
-/

namespace A12Kernel

inductive TimeFirstFilledComputationElabError where
  | shape (cause : TemporalFirstFilledSiteElabError)
  | targetNotTime (path : List String)
  | targetPolicy (cause : TimeTargetElabError)
  deriving Repr, DecidableEq

/-- One `HH:mm:ss` target, fixed or repeatable, and its source of the same bounded carrier. -/
structure CheckedTimeFirstFilledComputation (model : FlatModel) where
  private mk ::
  shape : CheckedTemporalFirstFilledSite model
  time : shape.carrier = .timeHms
  targetPolicy : CheckedClockFormatTarget model

/-- Check the site, the whole-second Time profile, and the target's clock format at its own scope.
Wider formats, policies, nesting, validation use, and materialized-document reconstruction remain
outside. -/
def checkTimeFirstFilledComputation
    (model : FlatModel) [FlatModel.Validity model] (declaringGroup : GroupPath) (targetField : FieldId)
    (authored : SurfaceFirstFilledSource) :
    Except TimeFirstFilledComputationElabError (CheckedTimeFirstFilledComputation model) := do
  let shape ← (checkTemporalFirstFilledSite model declaringGroup targetField authored).mapError .shape
  if time : shape.carrier = .timeHms then
    let targetPolicy ← (elaborateClockFormatTargetIn model shape.site.target.repeatableScope
      targetField).mapError .targetPolicy
    pure { shape, time, targetPolicy }
  else throw (.targetNotTime shape.site.target.path)

/-- Project one checked Time cell into the clock-only result consumed by the existing target policy.
Neither stored text nor the runtime transport instant enters this boundary. -/
def timeFirstFilledCellAt
    (addressed : CheckedAddressedCell) : TimeComputationResult :=
  match observeCell .computation addressed.cell with
  | .value (.temporal (.time _ clock)) => .value clock
  | .value _ => .poison .malformed
  | .empty => .noValue
  | .unknown cause | .poison cause => .poison cause

/-- Select the first present Time or reached formal cause; exhaustion keeps the Time no-value
identity. -/
def evalTimeFirstFilledCells :
    List CheckedAddressedCell → TimeComputationResult
  | [] => .noValue
  | addressed :: remaining =>
      match timeFirstFilledCellAt addressed with
      | .noValue => evalTimeFirstFilledCells remaining
      | result => result

/-- One instance's Time selection retained under its exact target address. -/
structure TimeFirstFilledComputationOutcome where
  targetField : CellAddr
  outcome : TimeTargetOutcome
  deriving Repr, DecidableEq

/-- One checked Time result backed by the common Time channels over exact cell addresses. -/
structure TimeFirstFilledComputationRunView (model : FlatModel) (ResidualMessage : Type) where
  private mk ::
  operation : CheckedTimeFirstFilledComputation model
  time : TimeComputationRunView ResidualMessage CellAddr

namespace CheckedTimeFirstFilledComputation

def targetField (operation : CheckedTimeFirstFilledComputation model) : FieldId :=
  operation.shape.site.targetField

def target (operation : CheckedTimeFirstFilledComputation model) : FlatFieldDecl :=
  operation.shape.site.target

def referencesWith (operation : CheckedTimeFirstFilledComputation model) (field : FieldId)
    (filterReads : CorrelatedHaving → Bool) : Bool :=
  operation.shape.referencesWith field filterReads

/-- The fields `referencesWith` reads whatever the filters read, where the source lists them. -/
def fieldIds? (operation : CheckedTimeFirstFilledComputation model) : Option (List FieldId) := operation.shape.fieldIds?

theorem referencesWith_eq_fieldIds {operation : CheckedTimeFirstFilledComputation model} {ids : List FieldId}
    (listed : operation.fieldIds? = some ids) (field : FieldId) (filterReads : CorrelatedHaving → Bool) :
    operation.referencesWith field filterReads = ids.contains field :=
  CheckedTemporalFirstFilledSite.referencesWith_eq_fieldIds listed field filterReads

/-- `fieldIds?` widened to filtered stars whose filters list their producers. -/
def filteredIds? (havingIds? : CorrelatedHaving → Option (List FieldId))
    (operation : CheckedTimeFirstFilledComputation model) : Option (List FieldId) :=
  operation.shape.filteredIds? havingIds?

theorem referencesWith_eq_filteredIds {havingIds? : CorrelatedHaving → Option (List FieldId)}
    {operation : CheckedTimeFirstFilledComputation model} {ids : List FieldId}
    (listed : operation.filteredIds? havingIds? = some ids) (field : FieldId) (filterReads : CorrelatedHaving → Bool)
    (filterAgree : ∀ having havingIds, havingIds? having = some havingIds → filterReads having = havingIds.contains field) :
    operation.referencesWith field filterReads = ids.contains field :=
  CheckedTemporalFirstFilledSite.referencesWith_eq_filteredIds listed field filterReads filterAgree

def referencesField (operation : CheckedTimeFirstFilledComputation model) : FieldId → Bool :=
  fun field => operation.referencesWith field (·.referencesField field)

theorem excludesTarget (operation : CheckedTimeFirstFilledComputation model) :
    operation.referencesWith operation.targetField (·.forbidsTarget operation.targetField) = false :=
  operation.shape.excludesTarget

/-- Scan the source at one target instance's environment, then render the selected clock. -/
def evaluateAt (operation : CheckedTimeFirstFilledComputation model)
    (input : CheckedDocument model) (read : CellAddr → Except CheckedDocumentError CheckedCell)
    (target : CellAddr) (environment : Env) (world : Option World := none)
    (columns : SemanticIndexColumnReader := input.resolveSemanticIndexColumnWith read) :
    Except FirstFilledSiteFault TimeFirstFilledComputationOutcome := do
  let resolved ← (operation.shape.site.source.resolveAt input read environment world columns).mapError .source
  pure { targetField := target
         outcome := operation.targetPolicy.evaluate (evaluateFirstFilledSource resolved .poison (fun resolved => evalTimeFirstFilledCells resolved.cells)) }

/-- Run at the fixed target's single instance, or at every instantiated row of a repeatable target's
scope with a clear at each over-limit row. -/
def executeWithRead (operation : CheckedTimeFirstFilledComputation model)
    (input : CheckedDocument model) (read : CellAddr → Except CheckedDocumentError CheckedCell)
    (world : Option World := none) :
    Except FirstFilledSiteFault (List TimeFirstFilledComputationOutcome) :=
  operation.shape.site.instances input .targetRows .targetEnvironment
    (fun target _ => pure { targetField := target, outcome := .noValue })
    (operation.evaluateAt (world := world) input read)

def execute (operation : CheckedTimeFirstFilledComputation model)
    (input : CheckedDocument model) (world : Option World := none) :
    Except FirstFilledSiteFault (List TimeFirstFilledComputationOutcome) :=
  operation.executeWithRead input input.read world

/-- Classify caller-view outcomes against immutable source target state through the shared Time
result owner. -/
def executeResultWithRead (operation : CheckedTimeFirstFilledComputation model)
    (input : CheckedDocument model) (read : CellAddr → Except CheckedDocumentError CheckedCell)
    (residualMessages : List ResidualMessage) (world : Option World := none) :
    Except FirstFilledSiteFault (TimeFirstFilledComputationRunView model ResidualMessage) := do
  let outcomes ← operation.executeWithRead input read world
  pure { operation
         time := TimeComputationRunView.fromOutcomesAt input.sourceTimeTargetStateAt residualMessages
           (outcomes.map fun entry => (entry.targetField, entry.outcome)) }

def executeResult (operation : CheckedTimeFirstFilledComputation model)
    (input : CheckedDocument model) (residualMessages : List ResidualMessage) (world : Option World := none) :
    Except FirstFilledSiteFault (TimeFirstFilledComputationRunView model ResidualMessage) :=
  operation.executeResultWithRead input input.read residualMessages world

end CheckedTimeFirstFilledComputation

namespace TimeFirstFilledComputationRunView

/-- Apply retained source-relative actions to exact Time cell-state projections from a separate
checked document of the same model. -/
def applyToChecked (view : TimeFirstFilledComputationRunView model ResidualMessage)
    (destination : CheckedDocument model) :
    Except (TemporalValueComputationApplicationError CellAddr)
      (TimeComputationDestination CellAddr) :=
  view.time.applyTo destination.sourceTimeTargetStateAt

end TimeFirstFilledComputationRunView

/-- Failure while composing selected formal-input preparation with Time `FirstFilledValue`. -/
abbrev TimeFirstFilledCheckedResultFault := ComputationFormalInputRunFault FirstFilledSiteFault

namespace CheckedTimeFirstFilledComputation

/-- Bind every source declaration and the computed target to the shared eager inventory. -/
def formalInputPlan (operation : CheckedTimeFirstFilledComputation model) :
    Except ComputationFormalInputPlanError (CheckedComputationFormalInputPlan model) :=
  operation.shape.site.formalInputPlan

/-- Prepare the selected sources once, retain every eager finding, and run lazily through the
prepared read. -/
def executeResultWithFormalInputs (operation : CheckedTimeFirstFilledComputation model)
    (input : CheckedDocument model) (world : Option World := none) :
    Except TimeFirstFilledCheckedResultFault
      (TimeFirstFilledComputationRunView model ComputationFormalInputFinding) :=
  runWithFormalInputs operation.formalInputPlan input (operation.executeResultWithRead (world := world) input)

end CheckedTimeFirstFilledComputation

end A12Kernel
