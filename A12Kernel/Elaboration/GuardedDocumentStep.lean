module

public import A12Kernel.Elaboration.DocumentComputationStep
import all A12Kernel.Elaboration.DocumentComputationStep

public section

/-! # Guarded whole-document steps

A presence guard around one [`CheckedDocumentComputationStep`](DocumentComputationStep.lean), joined to any
guard the step already carries, its read lists kept as the step's own. -/

namespace A12Kernel

namespace CheckedDocumentComputationStep

/-- A step under a presence guard read through the same overlaid document the step reads: a guard that
holds runs the step, one that does not clears the target, read as empty, and one that reads poison
poisons it, read as poison, both without running the step. The Kernel guards a DateTime shift, a
full-Date copy, a DateRange construction and an Enumeration copy that way, a guard on a computed Number
reading its completion
([checkpoint](../../docs/sources/computation-scheduling-probes.md#src-guarded-document-steps)). -/
def guarded (guard : CheckedComputationCondition model) (step : CheckedDocumentComputationStep model)
    (guardExcludesTarget : guard.forbidsTarget step.target = false)
    (guardWellFormed : guard.wellFormedBool = true) :
    CheckedDocumentComputationStep model where
  target := step.target
  family := step.family
  operationReferencesWith := step.operationReferencesWith
  excludesTarget := step.excludesTarget
  operationFieldIds? := step.operationFieldIds?
  operationFieldIds?_agree := step.operationFieldIds?_agree
  operationFilteredIds? := step.operationFilteredIds?
  operationFilteredIds?_agree := step.operationFilteredIds?_agree
  precondition := some ⟨match step.precondition with
    | none => guard
    | some previous => .and guard previous.val, by
      cases previous : step.precondition with
      | none => simpa [previous] using And.intro guardWellFormed guardExcludesTarget
      | some previousGuard =>
          change (guard.wellFormedBool && previousGuard.val.wellFormedBool) = true ∧
            (guard.forbidsTarget step.target || previousGuard.val.forbidsTarget step.target) = false
          rw [guardWellFormed, guardExcludesTarget, previousGuard.property.1, previousGuard.property.2]
          decide⟩
  runSelected := step.runSelected
  runSelected_selected := step.runSelected_selected

/-- Guard a step, refusing a guard that names a field the model does not own, as a Number table's
certifier does, or that violates the target-read ban. Positive containing-group guards retain the
[`spec/09`](../../spec/09-computations.md) §5 exemption while their full operand inventory still contains the target. -/
def guard? (guard : CheckedComputationCondition model) (step : CheckedDocumentComputationStep model) :
    Option (CheckedDocumentComputationStep model) :=
  if admitted : guard.wellFormedBool = true then
    if excludes : guard.forbidsTarget step.target = false then some (step.guarded guard excludes admitted) else none
  else none

end CheckedDocumentComputationStep

end A12Kernel
