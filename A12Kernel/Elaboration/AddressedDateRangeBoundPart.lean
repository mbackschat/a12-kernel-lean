module

public import A12Kernel.Elaboration.AddressedNumericLeaf

public section

/-! # Repeatable DateRange-endpoint component

One numeric Date component of a selected DateRange endpoint, computed per row into a repeatable
Number target through the shared addressed numeric placement and the scalar computation evaluator.
The component's own admission rule and its cross-carrier read already belong to the endpoint-component
owner; this module adds the repeatable Number target and the assignment-scale gate. Date components
derive scale 0 without literal padding capability, while computation metadata can waive that gate.
-/

namespace A12Kernel

/-- Fail-closed errors specific to the bounded addressed endpoint-component operation. -/
inductive AddressedDateRangeBoundPartElabError where
  | placement (cause : AddressedNumericPlacementElabError)
  | componentNotExposed (path : List String) (part : DateNumericPart)
  | scaleMismatch (target source : Nat)
  deriving Repr, DecidableEq

namespace AddressedDateRangeBoundPartElabError

/-- Component exposure and an unsuppressed scale mismatch retain their independent classes.
    Placement is this project's routing and claims no Kernel diagnostic, except an index-field
    target, whose class follows the target rather than the operation. -/
def diagnostic? :
    AddressedDateRangeBoundPartElabError → Option KernelStaticDiagnostic
  | .componentNotExposed _ _ => some .wrongDateFormatForOp
  | .scaleMismatch _ _ => some .invalidCompareDecimalPlaces
  | .placement (.targetIsIndexField _) => some .errorIndexAsCalculatedField
  | .placement _ => none

end AddressedDateRangeBoundPartElabError

/-- One repeatable endpoint-component operation certified against a validated model. The
source field is derived from the placement rather than carried, because a `DATE_RANGE` reference is
determined by its declaration and the exposure certificate already re-derives the checked profile. -/
structure CheckedAddressedDateRangeBoundPart (model : FlatModel) where
  private mk ::
  placement : CheckedAddressedNumericPlacement model
  bound : DateRangeBound
  part : DateNumericPart
  componentExposed :
    model.exposesDateRangeBoundPart
      ({ id := placement.sourceDeclaration.id } : FlatDateRangeField) part = true
  suppressExactScaleWarning : Bool
  scaleCertified : suppressExactScaleWarning = true ∨ placement.targetPolicy.info.scale = 0

namespace CheckedAddressedDateRangeBoundPart

/-- The certified DateRange source, which is the placement's own source declaration. -/
def source (operation : CheckedAddressedDateRangeBoundPart model) :
    FlatDateRangeField := { id := operation.placement.sourceDeclaration.id }

end CheckedAddressedDateRangeBoundPart

/-- Validate component exposure before the independently suppressible assignment-scale gate.
    The flag represents computation `errorCodesToSuppress`, not a validation-condition preamble. -/
def checkAddressedDateRangeBoundPart
    (model : FlatModel) (declaringGroup : GroupPath) (targetField : FieldId)
    (sourceReference : SurfaceFieldPath) (bound : DateRangeBound)
    (part : DateNumericPart) (suppressExactScaleWarning : Bool := false) :
    Except AddressedDateRangeBoundPartElabError
      (CheckedAddressedDateRangeBoundPart model) :=
  match checkAddressedNumericPlacement model declaringGroup
      targetField sourceReference with
  | .error cause => .error (.placement cause)
  | .ok placement =>
    if hExposed : model.exposesDateRangeBoundPart
        ({ id := placement.sourceDeclaration.id } : FlatDateRangeField)
        part = true then
      if hScale : suppressExactScaleWarning = true ∨ placement.targetPolicy.info.scale = 0 then
        .ok {
          placement
          bound
          part
          componentExposed := hExposed
          suppressExactScaleWarning
          scaleCertified := hScale
        }
      else
        .error (.scaleMismatch placement.targetPolicy.info.scale 0)
    else
      .error (.componentNotExposed placement.sourceDeclaration.path part)

abbrev AddressedDateRangeBoundPartFault := AddressedNumericLeafFault

namespace CheckedAddressedDateRangeBoundPart

private def evaluateSource
    (operation : CheckedAddressedDateRangeBoundPart model)
    (sourceCell : CheckedCell) :
    Except NumericComputationFault NumericComputationResult :=
  operation.placement.evaluateSourceAtom sourceCell
    (.dateRangeBoundPart operation.source operation.bound operation.part)

/-- Execute the certified component operation once per instantiated row through a caller-supplied exact-address source view. -/
def executeWithRead (operation : CheckedAddressedDateRangeBoundPart model)
    (input : CheckedDocument model)
    (read : CellAddr → Except CheckedDocumentError CheckedCell) :
    Except AddressedDateRangeBoundPartFault
      (List (SourcedNumericTargetOutcome CellAddr)) :=
  operation.placement.executeWithRead input read operation.evaluateSource

/-- Immutable-document specialization of the addressed endpoint-component executor. -/
def execute (operation : CheckedAddressedDateRangeBoundPart model)
    (input : CheckedDocument model) :
    Except AddressedDateRangeBoundPartFault
      (List (SourcedNumericTargetOutcome CellAddr)) :=
  operation.executeWithRead input input.read

/-- Classify caller-read rich outcomes against immutable source target state without collapsing their exact row keys. -/
def executeResultWithRead
    (operation : CheckedAddressedDateRangeBoundPart model)
    (input : CheckedDocument model)
    (read : CellAddr → Except CheckedDocumentError CheckedCell)
    (payloadAt : CellAddr → Payload)
    (supplied : List (ComputationFormalMessage Payload)) :
    Except AddressedDateRangeBoundPartFault
      (NumericComputationRunView
        (ComputationFormalMessage Payload) CellAddr) :=
  operation.placement.executeResultWithRead input read operation.evaluateSource
    payloadAt supplied

/-- Immutable-document specialization of the addressed endpoint-component result. -/
def executeResult
    (operation : CheckedAddressedDateRangeBoundPart model)
    (input : CheckedDocument model)
    (payloadAt : CellAddr → Payload)
    (supplied : List (ComputationFormalMessage Payload)) :
    Except AddressedDateRangeBoundPartFault
      (NumericComputationRunView
        (ComputationFormalMessage Payload) CellAddr) :=
  operation.executeResultWithRead input input.read payloadAt supplied

end CheckedAddressedDateRangeBoundPart

end A12Kernel
