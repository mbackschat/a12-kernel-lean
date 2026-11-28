module

public import A12Kernel.Elaboration.DocumentComputationStep
import all A12Kernel.Elaboration.DocumentComputationStep

public section

/-! # The fields and producers a document step lists

A plan asks every step which model fields it reads and which producers it requires. A step answering one
field at a time made planning test every field and every producer against it, so planning grew with the
steps times the fields (scaling guard, 2026-11-28). A step lists both where its guard and its operation
list theirs, and each list is proved to answer as the step's own test. -/

namespace A12Kernel

namespace CheckedDocumentComputationStep

/-- The fields `referencesField` reads, where the guard and the operation list theirs. -/
def fieldIds? (step : CheckedDocumentComputationStep model) : Option (List FieldId) := do
  let guarded ← match step.precondition with
    | none => some []
    | some guard => guard.val.fieldIds?
  pure (guarded ++ (← step.operationFieldIds?))

theorem referencesField_eq_fieldIds (step : CheckedDocumentComputationStep model) {ids : List FieldId}
    (listed : step.fieldIds? = some ids) (field : FieldId) :
    step.referencesField field = ids.contains field := by
  unfold fieldIds? at listed
  unfold referencesField operationReferencesField
  cases precondition : step.precondition with
  | none =>
      cases operation : step.operationFieldIds? with
      | none => simp [precondition, operation, bind, Option.bind] at listed
      | some operationIds =>
          simp [precondition, operation, bind, Option.bind, pure] at listed
          subst listed
          simpa using step.operationFieldIds?_agree operationIds operation field _
  | some guard =>
      cases guardIds : guard.val.fieldIds? with
      | none => simp [precondition, guardIds, bind, Option.bind] at listed
      | some guardListed =>
          cases operation : step.operationFieldIds? with
          | none => simp [precondition, guardIds, operation, bind, Option.bind] at listed
          | some operationIds =>
              simp [precondition, guardIds, operation, bind, Option.bind, pure] at listed
              subst listed
              rw [Option.any_some, step.operationFieldIds?_agree operationIds operation field _,
                CheckedComputationCondition.fieldIds?_agree _ _ guardIds field, List.contains_append]

/-- The producers `requiresProducer` requires under every protection, where the guard and the operation
list them. -/
def producerIds? (step : CheckedDocumentComputationStep model) : Option (List FieldId) := do
  let guarded ← match step.precondition with
    | none => some []
    | some guard => guard.val.producerIds?
  pure (guarded ++ (← step.operationFieldIds?))

theorem requiresProducer_eq_producerIds (step : CheckedDocumentComputationStep model) {ids : List FieldId}
    (listed : step.producerIds? = some ids) (producerProtected : FieldId → ResolvedGroupReference → Bool)
    (field : FieldId) :
    step.requiresProducer producerProtected field = ids.contains field := by
  unfold producerIds? at listed
  unfold requiresProducer
  cases precondition : step.precondition with
  | none =>
      cases operation : step.operationFieldIds? with
      | none => simp [precondition, operation, bind, Option.bind] at listed
      | some operationIds =>
          simp [precondition, operation, bind, Option.bind, pure] at listed
          subst listed
          simpa using step.operationFieldIds?_agree operationIds operation field _
  | some guard =>
      cases guardIds : guard.val.producerIds? with
      | none => simp [precondition, guardIds, bind, Option.bind] at listed
      | some guardListed =>
          cases operation : step.operationFieldIds? with
          | none => simp [precondition, guardIds, operation, bind, Option.bind] at listed
          | some operationIds =>
              simp [precondition, guardIds, operation, bind, Option.bind, pure] at listed
              subst listed
              rw [Option.any_some, step.operationFieldIds?_agree operationIds operation field _,
                guard.val.requiresProducer_eq_producerIds guardIds, List.contains_append]

end CheckedDocumentComputationStep

end A12Kernel
