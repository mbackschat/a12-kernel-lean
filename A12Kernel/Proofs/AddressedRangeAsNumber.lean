module

public import A12Kernel.Proofs.AddressedNumericLeaf
public import A12Kernel.Elaboration.AddressedRangeAsNumber
import all A12Kernel.Proofs.AddressedNumericLeaf
import all A12Kernel.Elaboration.AddressedRangeAsNumber

@[expose] public section

/-! # Repeatable `RangeAsNumber` certificate -/

namespace A12Kernel

/-- Every checked addressed range retains its evaluated String source, exact valid interval, and assignment-scale certificate on one sound shared placement. -/
theorem checkedAddressedRangeAsNumber_sound
    (operation : CheckedAddressedRangeAsNumber model) :
    (model.validate.isOk = true ∧
      model.lookupUniqueId operation.placement.targetField =
        .ok operation.placement.targetDeclaration ∧
      model.resolveFieldDeclarationUnchecked
          operation.placement.declaringGroup
          operation.placement.sourceReference =
        .ok operation.placement.sourceDeclaration ∧
      GroupPath.isValid operation.placement.declaringGroup = true ∧
      GroupPath.isPrefixOf operation.placement.declaringGroup
        operation.placement.targetDeclaration.groupPath = true ∧
      operation.placement.targetDeclaration.toNumericTargetPolicy? =
        some operation.placement.targetPolicy ∧
      operation.placement.targetDeclaration.repeatableScope ≠ [] ∧
      operation.placement.sourceDeclaration.id ≠
        operation.placement.targetField ∧
      operation.placement.sourceDeclaration.repetitionBoundBy

        operation.placement.targetDeclaration.repeatableScope = true) ∧
      operation.placement.sourceDeclaration.toStringValueField? =
        some operation.source ∧
      validStringRange operation.start operation.finish = true ∧
      (operation.suppressExactScaleWarning = true ∨
        operation.placement.targetPolicy.info.scale = 0) := by
  exact ⟨checkedAddressedNumericPlacement_sound operation.placement,
    operation.sourceCertified, operation.rangeValid, operation.scaleCertified⟩

end A12Kernel
