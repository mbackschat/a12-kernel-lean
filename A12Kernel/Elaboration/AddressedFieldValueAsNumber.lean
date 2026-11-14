module

public import A12Kernel.Elaboration.AddressedNumericLeaf

public section

/-! # Repeatable `FieldValueAsNumber`

This capsule admits one ordinary repeatable Number target whose sole expression is `FieldValueAsNumber` over a checked String, stored Enumeration, or Enumeration-category declaration in the same repeatable scope. It specializes the shared addressed numeric placement with the certified conversion source and existing scalar evaluator.

Other numeric expressions, guards, cascades, and scheduling remain separate.
-/

namespace A12Kernel

/-- Fail-closed errors specific to the bounded addressed conversion. -/
inductive AddressedFieldValueAsNumberElabError where
  | placement (cause : AddressedNumericPlacementElabError)
  | sourceKindMismatch (path : List String) (actual : SurfaceScalarKind)
  | source (path : List String) (cause : FieldValueAsNumberSourceError)
  | scaleMismatch (target source : Nat)
  deriving Repr, DecidableEq

/-- One exact repeatable textual-to-Number operation certified against a validated model. -/
structure CheckedAddressedFieldValueAsNumber (model : FlatModel) where
  private mk ::
  placement : CheckedAddressedNumericPlacement model
  projectionRef : EnumerationProjectionRef
  source : ResolvedFieldValueAsNumberSource
  sourceCertified :
    placement.sourceDeclaration.resolveFieldValueAsNumberSource
        projectionRef = .ok source
  sameScale : source.scale = placement.targetPolicy.info.scale

/-- Validate the exact conversion source and assignment scale on the shared repeatable placement. -/
def checkAddressedFieldValueAsNumber
    (model : FlatModel) (declaringGroup : GroupPath) (targetField : FieldId)
    (sourceReference : SurfaceTextFieldOperand) :
    Except AddressedFieldValueAsNumberElabError
      (CheckedAddressedFieldValueAsNumber model) :=
  match checkAddressedNumericPlacement model declaringGroup
      targetField sourceReference.reference with
  | .error cause => .error (.placement cause)
  | .ok placement =>
    match placement.sourceDeclaration.policy.kind with
    | .string | .enumeration =>
      match hSourceCertified :
          placement.sourceDeclaration.resolveFieldValueAsNumberSource
            sourceReference.projectionRef with
      | .error cause =>
          .error
            (.source placement.sourceDeclaration.path cause)
      | .ok source =>
        if hScale :
            source.scale = placement.targetPolicy.info.scale then
          .ok {
            placement
            projectionRef := sourceReference.projectionRef
            source
            sourceCertified := hSourceCertified
            sameScale := hScale
          }
        else
          .error (.scaleMismatch
            placement.targetPolicy.info.scale source.scale)
    | actual =>
        .error (.sourceKindMismatch
          placement.sourceDeclaration.path actual.surfaceKind)

abbrev AddressedFieldValueAsNumberFault := AddressedNumericLeafFault

namespace CheckedAddressedFieldValueAsNumber

private def evaluateSource
    (operation : CheckedAddressedFieldValueAsNumber model)
    (sourceCell : CheckedCell) :
    Except NumericComputationFault NumericComputationResult :=
  operation.placement.evaluateSourceAtom sourceCell
    (.fieldValueAsNumber operation.source)

/-- Execute the certified conversion through a caller-supplied exact-address view while target iteration and source-relative classification remain owned by the immutable document. -/
def executeWithRead (operation : CheckedAddressedFieldValueAsNumber model)
    (input : CheckedDocument model)
    (read : CellAddr → Except CheckedDocumentError CheckedCell) :
    Except AddressedFieldValueAsNumberFault
      (List (SourcedNumericTargetOutcome CellAddr)) :=
  operation.placement.executeWithRead input read operation.evaluateSource

/-- Execute the certified conversion through the immutable checked document. -/
def execute (operation : CheckedAddressedFieldValueAsNumber model)
    (input : CheckedDocument model) :
    Except AddressedFieldValueAsNumberFault
      (List (SourcedNumericTargetOutcome CellAddr)) :=
  operation.executeWithRead input input.read

/-- Classify the addressed rich outcomes against the immutable source document without collapsing their exact row keys. -/
def executeResult
    (operation : CheckedAddressedFieldValueAsNumber model)
    (input : CheckedDocument model)
    (payloadAt : CellAddr → Payload)
    (supplied : List (ComputationFormalMessage Payload)) :
    Except AddressedFieldValueAsNumberFault
      (NumericComputationRunView
        (ComputationFormalMessage Payload) CellAddr) :=
  operation.placement.executeResultWith input operation.evaluateSource
    payloadAt supplied

end CheckedAddressedFieldValueAsNumber

end A12Kernel
