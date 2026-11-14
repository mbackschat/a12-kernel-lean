module

public import A12Kernel.Elaboration.AddressedNumberField
public import A12Kernel.Elaboration.AddressedDateTimeSubdayShiftComputation
public import A12Kernel.Elaboration.ComputationFormalInput

public section

/-! # Repeatable Number-to-DateTime shift cascade

This purpose-specific SG4 capsule completes one direct repeatable Number producer before one exact-address DateTime sub-day shift whose numeric amount reads that producer. The transient amount view hides stale producer targets, exposes completed rich outcomes as cause-blind Number cells, and leaves the DateTime source on the immutable checked document.
-/

namespace A12Kernel

inductive AddressedNumberDateTimeShiftCascadePlanError where
  | consumerAmountDoesNotReadProducer
  deriving Repr, DecidableEq

/-- One checked direct Number producer followed by one addressed DateTime shift whose amount reads the producer target. -/
structure CheckedAddressedNumberDateTimeShiftCascade (model : FlatModel) where
  private mk ::
  producer : CheckedAddressedNumberField model
  consumer : CheckedAddressedDateTimeSubdayShiftComputation model
  consumerAmountReadsProducer :
    consumer.shift.amount.referencesField producer.placement.targetField = true

/-- Certify the exact cross-family dependency edge without introducing a general schedule. -/
def certifyAddressedNumberDateTimeShiftCascade
    (producer : CheckedAddressedNumberField model)
    (consumer : CheckedAddressedDateTimeSubdayShiftComputation model) :
    Except AddressedNumberDateTimeShiftCascadePlanError
      (CheckedAddressedNumberDateTimeShiftCascade model) :=
  if hDependency :
      consumer.shift.amount.referencesField producer.placement.targetField = true then
    .ok { producer, consumer, consumerAmountReadsProducer := hDependency }
  else
    .error .consumerAmountDoesNotReadProducer

structure AddressedNumberDateTimeShiftCascadeAnalysis where
  targetFields : List FieldId
  fieldDependencies : List (FieldId × List FieldId)
  deriving Repr, DecidableEq

structure AddressedNumberDateTimeShiftCascadeOutcomes where
  producer : List (SourcedNumericTargetOutcome CellAddr)
  consumer : List AddressedDateTimeSubdayShiftComputationOutcome
  deriving Repr, DecidableEq

/-- Phase-separated family results over the same exact-address domain. Each child retains its established independent application boundary. -/
structure AddressedNumberDateTimeShiftCascadeRunView
    (model : FlatModel) (NumberPayload DateTimeResidual : Type) where
  private mk ::
  plan : CheckedAddressedNumberDateTimeShiftCascade model
  number : NumericComputationRunView
    (ComputationFormalMessage NumberPayload) CellAddr
  dateTime : AddressedDateTimeSubdayShiftComputationRunView
    model DateTimeResidual

/-- One completed cross-family run paired with its call-global direct-field formal-input inventory. -/
structure AddressedNumberDateTimeShiftFormalInputRunView (model : FlatModel) where
  private mk ::
  phases : AddressedNumberDateTimeShiftCascadeRunView
    model Unit ComputationFormalInputFinding
  formalErrorsInOperands : List ComputationFormalInputFinding

inductive AddressedNumberDateTimeShiftCascadeFault where
  | producer (cause : AddressedNumberFieldFault)
  | consumer (cause : AddressedDateTimeSubdayShiftComputationFault)
  deriving Repr, DecidableEq

/-- Failure while composing the checked call-global inventory with cross-family execution. -/
inductive AddressedNumberDateTimeShiftCheckedResultFault where
  | formalInput (cause : ComputationFormalInputPlanError)
  | preliminary (cause : CheckedIndexPreliminaryError)
  | execution (cause : AddressedNumberDateTimeShiftCascadeFault)
  | assembly (formalErrorsInOperands : List ComputationFormalInputFinding)
      (cause : ComputationReportAssemblyFault)
  deriving Repr, DecidableEq

namespace CheckedAddressedNumberDateTimeShiftCascade

/-- Retain both target families and their complete static read inventories in execution order. -/
def analyze (plan : CheckedAddressedNumberDateTimeShiftCascade model) :
    AddressedNumberDateTimeShiftCascadeAnalysis := {
  targetFields := [plan.producer.placement.targetField,
    plan.consumer.checkedTarget.targetField]
  fieldDependencies := [
    (plan.producer.placement.targetField,
      [plan.producer.placement.sourceDeclaration.id]),
    (plan.consumer.checkedTarget.targetField,
      plan.consumer.fieldDependencies)]
}

/-- Hide stale producer targets, expose exact completed outcomes as cause-blind Number cells, and delegate every other amount read to the immutable checked document's addressed validation view. -/
def amountRead (plan : CheckedAddressedNumberDateTimeShiftCascade model)
    (input : CheckedDocument model)
    (producer : List (SourcedNumericTargetOutcome CellAddr))
    (environment : Env) (field : FieldId) :
    Except CheckedAddressingError (Option CheckedCell) := do
  let address ← input.cellAddress environment field
  if field == plan.producer.placement.targetField then
    match producer.find? fun completion => completion.targetField == address with
    | some completion =>
        pure (some (NumericDependencyCell.ofOutcome completion.outcome).checked)
    | none =>
        pure (some (NumericDependencyCell.ofObservation .empty).checked)
  else
    (input.validationAddressedCell environment field).map
      (fun addressed => some addressed.cell)

/-- Complete every Number producer row through one caller-supplied source view before exposing its transient exact-address outcomes to the source-first DateTime consumer. -/
def executeWithProducerRead
    (plan : CheckedAddressedNumberDateTimeShiftCascade model)
    (input : CheckedDocument model)
    (producerRead : CellAddr → Except CheckedDocumentError CheckedCell) :
    Except AddressedNumberDateTimeShiftCascadeFault
      AddressedNumberDateTimeShiftCascadeOutcomes := do
  let producer ← plan.producer.executeWithRead input producerRead
    |>.mapError .producer
  let consumer ← plan.consumer.executeWithAmountRead input
      (plan.amountRead input producer) |>.mapError .consumer
  pure { producer, consumer }

/-- Execute both phases against the immutable checked document. -/
def execute (plan : CheckedAddressedNumberDateTimeShiftCascade model)
    (input : CheckedDocument model) :
    Except AddressedNumberDateTimeShiftCascadeFault
      AddressedNumberDateTimeShiftCascadeOutcomes :=
  plan.executeWithProducerRead input input.read

/-- Execute through one producer source view and classify both phases independently against the immutable source document. -/
def executeResultWithProducerRead
    (plan : CheckedAddressedNumberDateTimeShiftCascade model)
    (input : CheckedDocument model)
    (producerRead : CellAddr → Except CheckedDocumentError CheckedCell)
    (numberPayloadAt : CellAddr → NumberPayload)
    (numberMessages : List (ComputationFormalMessage NumberPayload))
    (dateTimeResidualMessages : List DateTimeResidual) :
    Except AddressedNumberDateTimeShiftCascadeFault
      (AddressedNumberDateTimeShiftCascadeRunView
        model NumberPayload DateTimeResidual) := do
  let outcomes ← plan.executeWithProducerRead input producerRead
  pure {
    plan
    number := NumericComputationRunView.fromSourceOutcomesWithMessages
      MessagePointer.ofCellAddr numberPayloadAt numberMessages outcomes.producer
    dateTime := plan.consumer.resultFromOutcomes input
      dateTimeResidualMessages outcomes.consumer
  }

/-- Execute once and classify the two already-sourced phases independently against the immutable source document. -/
def executeResult (plan : CheckedAddressedNumberDateTimeShiftCascade model)
    (input : CheckedDocument model)
    (numberPayloadAt : CellAddr → NumberPayload)
    (numberMessages : List (ComputationFormalMessage NumberPayload))
    (dateTimeResidualMessages : List DateTimeResidual) :
    Except AddressedNumberDateTimeShiftCascadeFault
      (AddressedNumberDateTimeShiftCascadeRunView
        model NumberPayload DateTimeResidual) :=
  plan.executeResultWithProducerRead input input.read numberPayloadAt
    numberMessages dateTimeResidualMessages

/-- Bind both analyzed family operations to one call-global direct-field inventory. -/
def formalInputPlan (plan : CheckedAddressedNumberDateTimeShiftCascade model) :
    Except ComputationFormalInputPlanError
      (CheckedComputationFormalInputPlan model) :=
  checkImplicitGuardFormalInputOperations model plan.analyze.fieldDependencies

/-- Prepare the selected producer source once, then execute both typed phases while retaining the complete eager inventory. Number may still derive its established value-less target messages from its own outcomes. -/
def executeResultWithFormalInputs
    (plan : CheckedAddressedNumberDateTimeShiftCascade model)
    (input : CheckedDocument model) :
    Except AddressedNumberDateTimeShiftCheckedResultFault
      (AddressedNumberDateTimeShiftFormalInputRunView model) := do
  let inputPlan ← plan.formalInputPlan |>.mapError .formalInput
  let prepared ← inputPlan.prepare input |>.mapError .preliminary
  let phases ← plan.executeResultWithProducerRead input
    prepared.preliminary.readComputation (fun _ => ()) [] []
    |>.mapError .execution
  ComputationFormalInputFinding.checkAssembly prepared.formalErrorsInOperands
    |>.mapError (.assembly prepared.formalErrorsInOperands)
  pure {
    phases
    formalErrorsInOperands := prepared.formalErrorsInOperands
  }

end CheckedAddressedNumberDateTimeShiftCascade

end A12Kernel
