module

public import A12Kernel.Semantics.Correlation

@[expose] public section

/-! # The producers a filter requires under one protection

A filter reading a group requires a producer only where that producer's protection leaves the read
conditional, so it lists no producers fixed in advance (`CorrelatedHaving.producerIds?`). Under the
plan's own protection the requirement is fixed: the filter's candidates, a group read's members among
them, filtered by `requiresProducer`, list exactly the producers it requires, and a plan reads that list
instead of testing every target against the filter (scaling guard, 2026-11-29). -/

namespace A12Kernel

/-- A list filtered by a test that only its members pass contains exactly what passes the test. -/
theorem contains_filter_of_bounded {ids : List FieldId} {test : FieldId → Bool} {field : FieldId}
    (bounded : test field = true → ids.contains field = true) :
    (ids.filter test).contains field = test field := by
  cases passes : test field with
  | false =>
      rw [List.contains_eq_any_beq, List.any_eq_false]
      intro other member same
      rw [beq_iff_eq] at same
      subst same
      exact Bool.false_ne_true ((List.mem_filter.mp member).2.symm.trans passes).symm
  | true =>
      have member := bounded passes
      rw [List.contains_iff_mem] at member ⊢
      exact List.mem_filter.mpr ⟨member, passes⟩

namespace CorrelatedHaving

private theorem emptyAgree (references : Empty → FieldId → Bool) : FieldIdsAgree references (fun _ => none) :=
  fun atom => nomatch atom

/-- Fields that include every producer the filter requires under any protection: a group read's members,
whether its protection then requires them or not, and every other read. -/
def producerCandidates? : CorrelatedHaving → Option (List FieldId)
  | .leaf (.groupPresence operator _ source) =>
      ComputationConditionOf.producerCandidatesWith? (fun (_ : Empty) => none) (fun (_ : Empty) => none)
        (.leaf (.groupPresence operator source))
  | .leaf (.groupFill operator first rest) =>
      (havingGroupFillDependencies operator first rest).producerCandidatesWith? (fun _ => none) (fun _ => none)
  | .and left right | .or left right => do pure ((← producerCandidates? left) ++ (← producerCandidates? right))
  | .leaf leaf => some (fieldIds (.leaf leaf))

theorem contains_of_requiresProducer {condition : CorrelatedHaving} {ids : List FieldId}
    (listed : condition.producerCandidates? = some ids) (consumer producer : FieldId)
    (producerProtected : ResolvedGroupReference → Bool)
    (required : condition.requiresProducer consumer producer producerProtected = true) :
    ids.contains producer = true := by
  induction condition generalizing ids with
  | leaf leaf =>
      cases leaf
      case groupPresence operator _ source =>
        exact ComputationConditionOf.contains_of_requiresProducerWith (emptyAgree _) (fun atom => nomatch atom) _ listed consumer
          producer producerProtected required
      case groupFill operator first rest =>
        rw [requiresProducer] at required
        exact ComputationConditionOf.contains_of_requiresProducerWith (emptyAgree _) (fun atom => nomatch atom) _ listed consumer
          producer producerProtected required
      all_goals
        simp only [producerCandidates?, Option.some.injEq] at listed; subst listed
        exact required
  | and left right leftIH rightIH | or left right leftIH rightIH =>
      cases leftListed : producerCandidates? left with
      | none => simp [producerCandidates?, leftListed] at listed
      | some leftIds =>
      cases rightListed : producerCandidates? right with
      | none => simp [producerCandidates?, leftListed, rightListed] at listed
      | some rightIds =>
      simp [producerCandidates?, leftListed, rightListed] at listed
      subst listed
      rw [requiresProducer, Bool.or_eq_true] at required
      rw [List.contains_append, Bool.or_eq_true]
      exact required.imp (leftIH leftListed) (rightIH rightListed)

/-- The producers the filter of a computation targeting `consumer` requires under `producerProtected`. -/
def producersUnder? (condition : CorrelatedHaving) (consumer : FieldId)
    (producerProtected : FieldId → ResolvedGroupReference → Bool) : Option (List FieldId) :=
  condition.producerCandidates?.map (·.filter fun producer =>
    condition.requiresProducer consumer producer (producerProtected producer))

theorem requiresProducer_eq_producersUnder {condition : CorrelatedHaving} {consumer : FieldId}
    {producerProtected : FieldId → ResolvedGroupReference → Bool} {ids : List FieldId}
    (listed : condition.producersUnder? consumer producerProtected = some ids) (producer : FieldId) :
    condition.requiresProducer consumer producer (producerProtected producer) = ids.contains producer := by
  unfold producersUnder? at listed
  cases candidates : condition.producerCandidates? with
  | none => simp [candidates] at listed
  | some candidateIds =>
      simp only [candidates, Option.map_some, Option.some.injEq] at listed; subst listed
      exact (contains_filter_of_bounded (test := fun producer =>
          condition.requiresProducer consumer producer (producerProtected producer))
        (contains_of_requiresProducer candidates consumer producer (producerProtected producer))).symm

end CorrelatedHaving

end A12Kernel
