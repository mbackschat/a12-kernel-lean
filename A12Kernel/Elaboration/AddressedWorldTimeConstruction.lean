module

public import A12Kernel.Elaboration.TimeComputation
public import A12Kernel.Semantics.FieldIdsOf
import all A12Kernel.Elaboration.TimeComputation
import all A12Kernel.Elaboration.ValueAsDateTimeExtraction
import all A12Kernel.Elaboration.ValueAsDateTimeWorldComponents

public section

/-! # World-backed repeatable `Time(...)` construction

This capsule composes the existing target-bound Time components with shifted dynamic `Now`
and bound complete-DateTime extractors inside one repeatable prefix. It retains authored
dependency order, reads addressed sources at their own bound scopes, takes `World` explicitly,
executes physical target rows only, and delegates result and application to the established
addressed Time boundary. Wider nested temporal sources and external repeatable calibration
remain separate.
-/

namespace A12Kernel

/-- One repeatable component input that is either target-bound document state or a nested dynamic `Now` extractor. -/
inductive SurfaceAddressedWorldTimeComponent where
  | addressed (source : SurfaceAddressedTimeComponent)
  | shiftedNowLiteral (part : TimeNumericPart)
      (unit : DateTimeSubdayUnit) (amount : Rat)
  | shiftedNowExpression (amountGroup : GroupPath) (part : TimeNumericPart)
      (unit : DateTimeSubdayUnit)
      (amount : AuthoredNumericExpr SurfaceNumericAtom)
  | shiftedNowRowExpression (part : TimeNumericPart)
      (unit : DateTimeSubdayUnit)
      (amount : AuthoredNumericExpr SurfaceNumericAtom)
  | shiftedDateTimeRowExpression (source : SurfaceFieldPath)
      (part : TimeNumericPart) (unit : DateTimeSubdayUnit)
      (amount : AuthoredNumericExpr SurfaceNumericAtom)
  deriving Repr, DecidableEq

/-- A zero-through-three repeatable prefix that may mix addressed and world-dependent components. -/
abbrev SurfaceAddressedWorldTimeComponents :=
  TimeComponentPrefix SurfaceAddressedWorldTimeComponent

/-- One complete-DateTime source bound by the repeatable target row, shifted by a target-group numeric expression before extracting one matching Time component. -/
structure CheckedAddressedShiftedTimeExtractor (model : FlatModel)
    (targetScope : List RepeatableLevel) where
  position : TimeComponentPosition
  part : TimeNumericPart
  declaringGroup : GroupPath
  shift : CheckedAddressedDateTimeShift model declaringGroup targetScope
  positionMatches : position.extractor = part

/-- One checked repeatable component that retains either its target-bound source, explicit world dependency, or bound nested DateTime expression. -/
inductive CheckedAddressedWorldTimeComponent (model : FlatModel)
    (targetScope : List RepeatableLevel) where
  | addressed (checked : CheckedAddressedTimeComponent model targetScope)
  | world (checked : CheckedWorldTimeComponent model)
  | rowWorld (checked : CheckedNowShiftedTimeExtractor model)
  | shiftedField (checked : CheckedAddressedShiftedTimeExtractor model targetScope)

abbrev CheckedAddressedWorldTimeComponents (model : FlatModel)
    (targetScope : List RepeatableLevel) :=
  TimeComponentPrefix (CheckedAddressedWorldTimeComponent model targetScope)

namespace CheckedAddressedWorldTimeComponent

def referencesField
    (component : CheckedAddressedWorldTimeComponent model targetScope)
    (field : FieldId) : Bool :=
  match component with
  | .addressed checked => checked.referencesField field
  | .world checked => checked.referencesField field
  | .rowWorld checked => checked.source.amount.referencesField field
  | .shiftedField checked => checked.shift.referencesField field

def fieldDependencies :
    CheckedAddressedWorldTimeComponent model targetScope → List FieldId
  | .addressed checked => checked.fieldDependencies
  | .world checked => checked.fieldDependencies
  | .rowWorld checked => checked.source.amount.fieldDependencies
  | .shiftedField checked => checked.shift.fieldDependencies

/-- The fields `referencesField` reads, where each shift amount lists its own: a row step that listed none was
tested against every target when a plan ordered its steps (scaling guard, 2026-11-29). -/
def fieldIds? : CheckedAddressedWorldTimeComponent model targetScope → Option (List FieldId)
  | .addressed (.constant _) => some []
  | .addressed (.number checked) => some [checked.source.id]
  | .addressed (.string checked) => some [checked.source.id]
  | .addressed (.extractor checked) => some [checked.source.id]
  | .world (.static component) => component.fieldIds?
  | .world (.shiftedNowExtractor source) => source.source.amount.fieldIds?
  | .rowWorld checked => checked.source.amount.fieldIds?
  | .shiftedField checked => (checked.shift.source.source.id :: ·) <$> checked.shift.amount.fieldIds?

theorem fieldIds?_agree :
    FieldIdsAgree (referencesField (model := model) (targetScope := targetScope)) fieldIds? := by
  intro component ids listed field
  cases component with
  | addressed checked =>
      cases checked <;> simp only [fieldIds?, Option.some.injEq] at listed <;> subst listed <;>
        simp [referencesField, CheckedAddressedTimeComponent.referencesField, FieldId.beq_eq_decide_symm]
  | world checked =>
      cases checked with
      | static component =>
          exact CheckedTimeComponent.fieldIds?_agree component ids listed field
      | shiftedNowExtractor source =>
          exact CheckedTemporalShiftAmount.referencesField_eq_fieldIds listed field
  | rowWorld checked => exact CheckedTemporalShiftAmount.referencesField_eq_fieldIds listed field
  | shiftedField checked =>
      cases amount : checked.shift.amount.fieldIds? with
      | none => simp [fieldIds?, amount] at listed
      | some amountIds =>
          simp only [fieldIds?, amount, Option.map_eq_map, Option.map_some, Option.some.injEq, Functor.map] at listed
          subst listed
          simp [referencesField, CheckedAddressedDateTimeShift.referencesField,
            CheckedTemporalShiftAmount.referencesField_eq_fieldIds amount field, FieldId.beq_eq_decide_symm]

private def readAddressedNowShifted
    (checked : CheckedNowShiftedTimeExtractor model)
    (world : World) (input : CheckedDocument model) (environment : Env) :
    Except AddressedTimeConstructionFault TimeConstructionComponent := do
  let amount ← checked.source.amount.readAddressed .computation {
      scalar := {
        fields := input.flatContext.withWorld world
        groups := GroupPresenceContext.unavailable
      }
      outer := environment
      input := .checked input
    } |>.mapError .amountAddressing
  let shifted ← ValueAsDateTimeResult.ofShiftedArithmetic checked.source.profile
    checked.source.unit world.now amount
      |>.mapError (fun cause => .component (.shifted cause))
  pure (ValueAsDateTimeTimeOperand.extractComponent
    shifted.asTimeOperand checked.part)

private def readAddressedShiftedField
    (checked : CheckedAddressedShiftedTimeExtractor model targetScope)
    (input : CheckedDocument model) (environment : Env) :
    Except AddressedTimeConstructionFault TimeConstructionComponent := do
  let evaluated ← checked.shift.evaluateAt input environment |>.mapError fun
    | .environment cause =>
        .sourceEnvironment checked.shift.source.source.id cause
    | .document cause => .component (.document cause)
    | .amountAddressing cause => .amountAddressing cause
    | .semantic cause => .component (.shifted cause)
  pure (ValueAsDateTimeTimeOperand.extractComponent
    evaluated.result.asTimeOperand checked.part)

def read (checked : CheckedAddressedWorldTimeComponent model targetScope)
    (world : World) (input : CheckedDocument model) (environment : Env) :
    Except AddressedTimeConstructionFault TimeConstructionComponent :=
  match checked with
  | .addressed component => component.read input environment
  | .world component =>
      component.read .computation world input |>.mapError .component
  | .rowWorld component =>
      readAddressedNowShifted component world input environment
  | .shiftedField component =>
      readAddressedShiftedField component input environment

end CheckedAddressedWorldTimeComponent

namespace CheckedAddressedWorldTimeComponents

def referencesField
    (components : CheckedAddressedWorldTimeComponents model targetScope)
    (field : FieldId) : Bool :=
  components.referencesFieldWith
    CheckedAddressedWorldTimeComponent.referencesField field

def fieldDependencies :
    CheckedAddressedWorldTimeComponents model targetScope → List FieldId
  | .empty => []
  | .hour hour => hour.fieldDependencies
  | .minute hour minute => hour.fieldDependencies ++ minute.fieldDependencies
  | .second hour minute second =>
      hour.fieldDependencies ++ minute.fieldDependencies ++ second.fieldDependencies

/-- The fields `referencesField` reads, where every supplied component lists its own. -/
def fieldIds? (components : CheckedAddressedWorldTimeComponents model targetScope) : Option (List FieldId) :=
  fieldIdsOfAll? CheckedAddressedWorldTimeComponent.fieldIds? components.sources

theorem referencesField_eq_fieldIds {components : CheckedAddressedWorldTimeComponents model targetScope}
    {ids : List FieldId} (listed : components.fieldIds? = some ids) (field : FieldId) :
    components.referencesField field = ids.contains field := by
  rw [← any_eq_of_fieldIdsOfAll? CheckedAddressedWorldTimeComponent.fieldIds?_agree listed field]
  cases components <;>
    simp [referencesField, TimeComponentPrefix.referencesFieldWith, TimeComponentPrefix.sources, Bool.or_assoc]

def evaluate (checked : CheckedAddressedWorldTimeComponents model targetScope)
    (world : World) (input : CheckedDocument model) (environment : Env) :
    Except AddressedTimeConstructionFault TimeConstructionResult :=
  checked.evaluateWith fun component => component.read world input environment

end CheckedAddressedWorldTimeComponents

inductive AddressedWorldTimeConstructionComponentElabError where
  | addressed (cause : AddressedTimeConstructionComponentElabError)
  | shifted (cause : TimeComponentsElabError)
  | targetSelfReference (field : FieldId)
  deriving Repr, DecidableEq

inductive AddressedWorldTimeConstructionElabError where
  | target (cause : AddressedRepeatableTargetElabError)
  | targetPolicy (cause : TimeTargetElabError)
  | component (cause : AddressedWorldTimeConstructionComponentElabError)
  deriving Repr, DecidableEq

private def mapBoundShiftedDateTimeSourceError :
    BoundCompleteDateTimeSourceElabError →
      AddressedWorldTimeConstructionComponentElabError
  | .source cause => .shifted (.shifted (.source cause))
  | .sourceNotTemporal field =>
      .shifted (.shifted (.sourceNotTemporal field))
  | .sourceComponents field actual =>
      .shifted (.shifted (.sourceComponents field actual))
  | .scopeMismatch target source => .addressed (.sourceScope target source)

private def mapAddressedDateTimeShiftError :
    AddressedDateTimeShiftElabError →
      AddressedWorldTimeConstructionComponentElabError
  | .source cause => mapBoundShiftedDateTimeSourceError cause
  | .amount cause => .shifted (.shifted cause)
  | .unsupportedZone zoneId =>
      .shifted (.shifted (.unsupportedZone zoneId))

private def checkShiftedDateTimeRowExtractor
    (model : FlatModel) (declaringGroup : GroupPath)
    (targetScope : List RepeatableLevel)
    (targetPath : List String) (position : TimeComponentPosition)
    (reference : SurfaceFieldPath) (part : TimeNumericPart)
    (unit : DateTimeSubdayUnit)
    (amount : AuthoredNumericExpr SurfaceNumericAtom) :
    Except AddressedWorldTimeConstructionComponentElabError
      (CheckedAddressedShiftedTimeExtractor model targetScope) := do
  if hPosition : position.extractor = part then
    let shift ← elaborateAddressedDateTimeShift model declaringGroup
      targetPath targetScope reference unit amount
        |>.mapError mapAddressedDateTimeShiftError
    pure {
      position
      part
      declaringGroup
      shift
      positionMatches := hPosition
    }
  else
    throw (.shifted (.extractorMismatch position part))

private def checkComponent
    (model : FlatModel) (declaringGroup : GroupPath)
    (targetField : FieldId) (targetScope : List RepeatableLevel)
    (targetPath : List String) (position : TimeComponentPosition) :
    SurfaceAddressedWorldTimeComponent →
      Except AddressedWorldTimeConstructionComponentElabError
        (CheckedAddressedWorldTimeComponent model targetScope)
  | .addressed source =>
      .addressed <$> (checkAddressedTimeComponent model declaringGroup targetField
        targetScope targetPath position source |>.mapError .addressed)
  | .shiftedNowLiteral part unit amount => do
      let checked ← elaborateNowShiftedTimeExtractorLiteral model position part
        unit amount |>.mapError .shifted
      pure (.world checked)
  | .shiftedNowExpression amountGroup part unit amount => do
      let checked ← elaborateNowShiftedTimeExtractorExpression model amountGroup
        position part unit amount |>.mapError .shifted
      pure (.world checked)
  | .shiftedNowRowExpression part unit amount => do
      let checkedAmount ←
        elaborateValueAsDateTimeRepeatableExpressionShiftAmount
          model declaringGroup amount
          |>.mapError (fun cause => .shifted (.shifted cause))
      let checked ← elaborateCheckedNowShiftedTimeExtractor model position
        part unit checkedAmount |>.mapError .shifted
      pure (.rowWorld checked)
  | .shiftedDateTimeRowExpression source part unit amount =>
      .shiftedField <$> checkShiftedDateTimeRowExtractor model declaringGroup
        targetScope targetPath position source part unit amount

private def checkComponents
    (model : FlatModel) (declaringGroup : GroupPath)
    (targetField : FieldId) (targetScope : List RepeatableLevel)
    (targetPath : List String) : SurfaceAddressedWorldTimeComponents →
      Except AddressedWorldTimeConstructionComponentElabError
        (CheckedAddressedWorldTimeComponents model targetScope)
  | .empty => pure .empty
  | .hour hour =>
      .hour <$> checkComponent model declaringGroup targetField
        targetScope targetPath .hour hour
  | .minute hour minute =>
      .minute <$> checkComponent model declaringGroup targetField
        targetScope targetPath .hour hour <*>
        checkComponent model declaringGroup targetField
          targetScope targetPath .minute minute
  | .second hour minute second =>
      .second <$> checkComponent model declaringGroup targetField
        targetScope targetPath .hour hour <*>
        checkComponent model declaringGroup targetField
          targetScope targetPath .minute minute <*>
        checkComponent model declaringGroup targetField
          targetScope targetPath .second second

/-- One repeatable complete-Time target and a checked addressed/world component prefix. -/
structure CheckedAddressedWorldTimeConstructionComputation
    (model : FlatModel) where
  private mk ::
  checkedTarget : CheckedAddressedRepeatableTarget model
  target : CheckedClockFormatTarget model
  components : CheckedAddressedWorldTimeComponents model
    checkedTarget.declaration.repeatableScope
  targetNotReferenced :
    components.referencesField checkedTarget.targetField = false

/-- Check repeatable target placement and a mixed addressed/world component prefix without sampling the world. -/
def checkAddressedWorldTimeConstructionComputation
    (model : FlatModel) [FlatModel.Validity model] (declaringGroup : GroupPath) (targetField : FieldId)
    (authored : SurfaceAddressedWorldTimeComponents) :
    Except AddressedWorldTimeConstructionElabError
      (CheckedAddressedWorldTimeConstructionComputation model) := do
  let checkedTarget ← checkAddressedRepeatableTarget model declaringGroup targetField
    |>.mapError .target
  let target ← elaborateClockFormatTargetIn model
    checkedTarget.declaration.repeatableScope targetField
      |>.mapError .targetPolicy
  let components ← checkComponents model declaringGroup targetField
    checkedTarget.declaration.repeatableScope checkedTarget.declaration.path authored
      |>.mapError .component
  if hReference : components.referencesField checkedTarget.targetField = true then
    throw (.component (.targetSelfReference checkedTarget.targetField))
  else
    pure {
      checkedTarget
      target
      components
      targetNotReferenced := by simpa using hReference
    }

structure AddressedWorldTimeConstructionRunView (model : FlatModel)
    (ResidualMessage : Type) where
  private mk ::
  operation : CheckedAddressedWorldTimeConstructionComputation model
  time : TimeComputationRunView ResidualMessage CellAddr

namespace CheckedAddressedWorldTimeConstructionComputation

/-- Exact authored-order field dependencies, including direct Number atoms inside the dynamic shift amount. -/
def fieldDependencies
    (operation : CheckedAddressedWorldTimeConstructionComputation model) :
    List FieldId :=
  operation.components.fieldDependencies

def referencesField
    (operation : CheckedAddressedWorldTimeConstructionComputation model)
    (field : FieldId) : Bool :=
  operation.components.referencesField field

/-- The fields `referencesField` reads, where every component lists its own. -/
def fieldIds? (operation : CheckedAddressedWorldTimeConstructionComputation model) : Option (List FieldId) :=
  operation.components.fieldIds?

theorem referencesField_eq_fieldIds {operation : CheckedAddressedWorldTimeConstructionComputation model}
    {ids : List FieldId} (listed : operation.fieldIds? = some ids) (field : FieldId) :
    operation.referencesField field = ids.contains field :=
  CheckedAddressedWorldTimeComponents.referencesField_eq_fieldIds listed field

def evaluateOutcome
    (operation : CheckedAddressedWorldTimeConstructionComputation model)
    (world : World) (input : CheckedDocument model) (environment : Env) :
    Except AddressedTimeConstructionFault TimeTargetOutcome := do
  let result ← operation.components.evaluate world input environment
  pure (operation.target.evaluate result.asTimeComputationResult)

private def evaluateAt
    (operation : CheckedAddressedWorldTimeConstructionComputation model)
    (world : World) (input : CheckedDocument model) (environment : Env) :
    Except AddressedTimeConstructionFault AddressedTimeConstructionOutcome := do
  let path ← environment.pathForScope
    operation.checkedTarget.declaration.repeatableScope
      |>.mapError .targetEnvironment
  let outcome ← operation.evaluateOutcome world input environment
  pure {
    targetField := { field := operation.checkedTarget.targetField, path }
    outcome }

/-- The no-value outcome an over-limit target row takes instead of a construction, retaining its
exact address so the application projection clears it. No world-dependent component is read there. -/
def clearedAt (operation : CheckedAddressedWorldTimeConstructionComputation model)
    (environment : Env) :
    Except AddressedTimeConstructionFault AddressedTimeConstructionOutcome := do
  let path ← environment.pathForScope
    operation.checkedTarget.declaration.repeatableScope
      |>.mapError .targetEnvironment
  pure {
    targetField := { field := operation.checkedTarget.targetField, path }
    outcome := .noValue }

/-- Execute once at every **in-capacity** target row and only a clear at each over-limit row. No row means no world-dependent component or amount read. -/
def execute
    (operation : CheckedAddressedWorldTimeConstructionComputation model)
    (world : World) (input : CheckedDocument model) :
    Except AddressedTimeConstructionFault
      (List AddressedTimeConstructionOutcome) := do
  input.computationRowOutcomes operation.checkedTarget.declaration.repeatableScope .targetRows
    operation.clearedAt (operation.evaluateAt world input)

/-- Classify world-aware row outcomes through the same source-relative Time result boundary. -/
def executeResult
    (operation : CheckedAddressedWorldTimeConstructionComputation model)
    (world : World) (input : CheckedDocument model)
    (residualMessages : List ResidualMessage) :
    Except AddressedTimeConstructionFault
      (AddressedWorldTimeConstructionRunView model ResidualMessage) := do
  let outcomes ← operation.execute world input
  pure {
    operation
    time := TimeComputationRunView.fromOutcomesAt
      input.sourceTimeTargetStateAt residualMessages
      (outcomes.map fun entry => (entry.targetField, entry.outcome)) }

end CheckedAddressedWorldTimeConstructionComputation

namespace AddressedWorldTimeConstructionRunView

/-- Apply only retained row-local changes to a separate same-model destination projection. -/
def applyToChecked
    (view : AddressedWorldTimeConstructionRunView model ResidualMessage)
    (destination : CheckedDocument model) :
    Except (TemporalValueComputationApplicationError CellAddr)
      (TimeComputationDestination CellAddr) :=
  view.time.applyTo destination.sourceTimeTargetStateAt

end AddressedWorldTimeConstructionRunView

end A12Kernel
