module

public import A12Kernel.Elaboration.DocumentComputationStep
public import A12Kernel.Semantics.CorrelationProducers
import all A12Kernel.Elaboration.DocumentComputationStep

public section

/-! # The fields and producers a document step lists

A plan asks every step which model fields it reads and which producers it requires. A step answering one
field at a time made planning test every field and every producer against it, so planning grew with the
steps times the fields (scaling guard, 2026-11-28). A step lists both where its guard and its operation
list theirs, and each list is proved to answer as the step's own test. -/

namespace A12Kernel

namespace CheckedDocumentComputationStep

/-- The operation's filtered list, its filters' reads listed by `havingIds?`, where it has one, otherwise the
list it holds whatever its filters read. -/
private def operationIds? (step : CheckedDocumentComputationStep model)
    (havingIds? : CorrelatedHaving → Option (List FieldId)) : Option (List FieldId) :=
  (step.operationFilteredIds? havingIds?).or step.operationFieldIds?

private theorem operationIds?_agree (step : CheckedDocumentComputationStep model)
    {havingIds? : CorrelatedHaving → Option (List FieldId)} {ids : List FieldId}
    (listed : step.operationIds? havingIds? = some ids) (field : FieldId) (filterReads : CorrelatedHaving → Bool)
    (filterAgree : ∀ having havingIds, havingIds? having = some havingIds → filterReads having = havingIds.contains field) :
    step.operationReferencesWith field filterReads = ids.contains field := by
  unfold operationIds? at listed
  cases filtered : step.operationFilteredIds? havingIds? with
  | some filteredIds =>
      rw [filtered, Option.some_or] at listed
      cases listed
      exact step.operationFilteredIds?_agree _ _ filtered field filterReads filterAgree
  | none =>
      rw [filtered, Option.none_or] at listed
      exact step.operationFieldIds?_agree _ listed field filterReads

/-- A filter's reads, a group read's members among them, answer its read test. -/
private theorem readsAgree (field : FieldId) :
    ∀ having havingIds, (fun having : CorrelatedHaving => some having.fieldIds) having = some havingIds →
      having.referencesField field = havingIds.contains field :=
  fun _ _ listed => by cases listed; rfl

/-- The fields `referencesField` reads, where the guard and the operation list theirs. -/
def fieldIds? (step : CheckedDocumentComputationStep model) : Option (List FieldId) := do
  let guarded ← match step.precondition with
    | none => some []
    | some guard => guard.val.fieldIds?
  pure (guarded ++ (← step.operationIds? fun having => some having.fieldIds))

theorem referencesField_eq_fieldIds (step : CheckedDocumentComputationStep model) {ids : List FieldId}
    (listed : step.fieldIds? = some ids) (field : FieldId) :
    step.referencesField field = ids.contains field := by
  unfold fieldIds? at listed
  unfold referencesField operationReferencesField
  cases precondition : step.precondition with
  | none =>
      cases operation : step.operationIds? (fun having => some having.fieldIds) with
      | none => simp [precondition, operation, bind, Option.bind] at listed
      | some operationIds =>
          simp [precondition, operation, bind, Option.bind, pure] at listed
          subst listed
          simpa using step.operationIds?_agree operation field (·.referencesField field) (readsAgree field)
  | some guard =>
      cases guardIds : guard.val.fieldIds? with
      | none => simp [precondition, guardIds, bind, Option.bind] at listed
      | some guardListed =>
          cases operation : step.operationIds? (fun having => some having.fieldIds) with
          | none => simp [precondition, guardIds, operation, bind, Option.bind] at listed
          | some operationIds =>
              simp [precondition, guardIds, operation, bind, Option.bind, pure] at listed
              subst listed
              rw [Option.any_some, step.operationIds?_agree operation field (·.referencesField field) (readsAgree field),
                CheckedComputationCondition.fieldIds?_agree _ _ guardIds field, List.contains_append]

/-- The producers `requiresProducer` requires under every protection, where the guard and the operation
list them. -/
def producerIds? (step : CheckedDocumentComputationStep model) : Option (List FieldId) := do
  let guarded ← match step.precondition with
    | none => some []
    | some guard => guard.val.producerIds?
  pure (guarded ++ (← step.operationIds? CorrelatedHaving.producerIds?))

theorem requiresProducer_eq_producerIds (step : CheckedDocumentComputationStep model) {ids : List FieldId}
    (listed : step.producerIds? = some ids) (producerProtected : FieldId → ResolvedGroupReference → Bool)
    (field : FieldId) :
    step.requiresProducer producerProtected field = ids.contains field := by
  unfold producerIds? at listed
  unfold requiresProducer
  cases precondition : step.precondition with
  | none =>
      cases operation : step.operationIds? CorrelatedHaving.producerIds? with
      | none => simp [precondition, operation, bind, Option.bind] at listed
      | some operationIds =>
          simp [precondition, operation, bind, Option.bind, pure] at listed
          subst listed
          simpa using step.operationIds?_agree operation field
            (·.requiresProducer step.target field (producerProtected field))
            (fun _ _ listed => CorrelatedHaving.requiresProducer_eq_producerIds _ listed _ _ _)
  | some guard =>
      cases guardIds : guard.val.producerIds? with
      | none => simp [precondition, guardIds, bind, Option.bind] at listed
      | some guardListed =>
          cases operation : step.operationIds? CorrelatedHaving.producerIds? with
          | none => simp [precondition, guardIds, operation, bind, Option.bind] at listed
          | some operationIds =>
              simp [precondition, guardIds, operation, bind, Option.bind, pure] at listed
              subst listed
              rw [Option.any_some, step.operationIds?_agree operation field
            (·.requiresProducer step.target field (producerProtected field))
            (fun _ _ listed => CorrelatedHaving.requiresProducer_eq_producerIds _ listed _ _ _),
                guard.val.requiresProducer_eq_producerIds guardIds, List.contains_append]

/-- Fields that include every producer the step requires under any protection, the guard listing its
candidates and the operation its reads. -/
def producerCandidates? (step : CheckedDocumentComputationStep model) : Option (List FieldId) := do
  let guarded ← CheckedComputationCondition.optionalProducerCandidates? (match step.precondition with
    | none => none
    | some guard => some guard.val)
  pure (guarded ++ (← step.operationIds? CorrelatedHaving.producerIds?))

theorem contains_of_requiresProducer (step : CheckedDocumentComputationStep model) {ids : List FieldId}
    (listed : step.producerCandidates? = some ids) (producerProtected : FieldId → ResolvedGroupReference → Bool)
    (field : FieldId) (required : step.requiresProducer producerProtected field = true) :
    ids.contains field = true := by
  unfold producerCandidates? at listed
  unfold requiresProducer at required
  cases operation : step.operationIds? CorrelatedHaving.producerIds? with
  | none =>
      cases precondition : step.precondition <;>
        cases guarded : CheckedComputationCondition.optionalProducerCandidates? (match step.precondition with
          | none => none
          | some guard => some guard.val) <;> simp_all [bind, Option.bind]
  | some operationIds =>
      rw [step.operationIds?_agree operation field
            (·.requiresProducer step.target field (producerProtected field))
            (fun _ _ listed => CorrelatedHaving.requiresProducer_eq_producerIds _ listed _ _ _), Bool.or_eq_true] at required
      cases precondition : step.precondition with
      | none =>
          simp [precondition, operation, CheckedComputationCondition.optionalProducerCandidates?, bind, Option.bind,
            pure] at listed
          subst listed
          simpa [precondition] using required
      | some guard =>
          cases guarded : guard.val.producerCandidates? with
          | none => simp [precondition, guarded, CheckedComputationCondition.optionalProducerCandidates?, bind,
              Option.bind] at listed
          | some guardIds =>
              simp [precondition, guarded, operation, CheckedComputationCondition.optionalProducerCandidates?, bind,
                Option.bind, pure] at listed
              subst listed
              rw [List.contains_append, Bool.or_eq_true]
              rw [precondition] at required
              exact required.imp (CheckedComputationCondition.contains_of_any_requiresProducer
                (guard := some guard.val) guarded _ _ _) id

/-- The producers `requiresProducer` requires under one protection: the guard's candidates it requires and
the operation's reads, each filter listing the producers it requires under that protection, so a filter
reading a group lists its producers too (`CorrelatedHaving.producersUnder?`). -/
def producersUnder? (step : CheckedDocumentComputationStep model)
    (producerProtected : FieldId → ResolvedGroupReference → Bool) : Option (List FieldId) := do
  let guarded ← (CheckedComputationCondition.optionalProducerCandidates? (step.precondition.map (·.val))).map
    (·.filter fun field => (step.precondition.map (·.val)).any (·.requiresProducer step.target field (producerProtected field)))
  pure (guarded ++ (← step.operationIds? (·.producersUnder? step.target producerProtected)))

theorem requiresProducer_eq_producersUnder (step : CheckedDocumentComputationStep model)
    {producerProtected : FieldId → ResolvedGroupReference → Bool} {ids : List FieldId}
    (listed : step.producersUnder? producerProtected = some ids) (field : FieldId) :
    step.requiresProducer producerProtected field = ids.contains field := by
  unfold producersUnder? at listed
  cases guarded : CheckedComputationCondition.optionalProducerCandidates? (step.precondition.map (·.val)) with
  | none => rw [guarded] at listed; simp [bind, Option.bind] at listed
  | some guardIds =>
  cases operation : step.operationIds? (·.producersUnder? step.target producerProtected) with
  | none => rw [guarded, operation] at listed; simp [bind, Option.bind] at listed
  | some operationIds =>
  rw [guarded, operation] at listed
  simp only [Option.map_some, bind, Option.bind, pure, Option.some.injEq] at listed
  subst listed
  have guardEq : step.precondition.any (·.val.requiresProducer step.target field (producerProtected field)) =
      (step.precondition.map (·.val)).any (·.requiresProducer step.target field (producerProtected field)) := by
    cases step.precondition <;> rfl
  have guardListed := contains_filter_of_bounded (ids := guardIds) (field := field)
    (test := fun field => (step.precondition.map (·.val)).any (·.requiresProducer step.target field (producerProtected field)))
    (CheckedComputationCondition.contains_of_any_requiresProducer guarded step.target field (producerProtected field))
  rw [requiresProducer, guardEq, List.contains_append, guardListed,
    step.operationIds?_agree operation field _ (fun _ _ listed => CorrelatedHaving.requiresProducer_eq_producersUnder listed field)]

end CheckedDocumentComputationStep

end A12Kernel
