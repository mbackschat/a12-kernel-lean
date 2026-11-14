module

public import A12Kernel.Elaboration.TemporalComputationResult
import all A12Kernel.Elaboration.TemporalComputationResult

@[expose] public section

/-! # DateTime computation result-view laws -/

namespace A12Kernel

/-- Clearing is exactly source-filled placement without a computed-data instance. -/
theorem dateTimeComputationRun_shouldClear_iff
    (input : CheckedDocument model) (field : FieldId)
    (outcome : DateTimeTargetOutcome) :
    DateTimeComputationRunView.shouldClear input (field, outcome) = true ↔
      outcome.hasComputedInstance = false ∧
        (input.sourceDateTimeTargetState field).storedValue.isSome =
          true := by
  simp [DateTimeComputationRunView.shouldClear,
    DateTimeComputationRunView.shouldClearAt]

/-- Every changed DateTime success is the identical member of the complete successful collection. -/
theorem dateTimeComputationRun_withChanges_subset
    (input : CheckedDocument model)
    (messages : List ResidualMessage)
    (outcomes : List (FieldId × DateTimeTargetOutcome))
    (computed : DateTimeComputedInstance)
    (member : computed ∈
      (DateTimeComputationRunView.fromOutcomes
        input messages outcomes).withChanges) :
    computed ∈
      (DateTimeComputationRunView.fromOutcomes
        input messages outcomes).withoutErrors := by
  simpa [DateTimeComputationRunView.fromOutcomes,
    DateTimeComputationRunView.fromOutcomesAt,
    TemporalComputationRunView.fromErrorOutcomes] using
    (List.mem_filter.mp member).1

/-- The clear collection is precisely the source-filled, no-instance projection. -/
theorem dateTimeComputationRun_cleared_iff
    (input : CheckedDocument model)
    (messages : List ResidualMessage)
    (outcomes : List (FieldId × DateTimeTargetOutcome))
    (field : FieldId) :
    field ∈
        (DateTimeComputationRunView.fromOutcomes
          input messages outcomes).cleared ↔
      ∃ outcome, (field, outcome) ∈ outcomes ∧
        DateTimeComputationRunView.shouldClear
          input (field, outcome) = true := by
  simp [DateTimeComputationRunView.fromOutcomes,
    DateTimeComputationRunView.fromOutcomesAt,
    DateTimeComputationRunView.shouldClear,
    TemporalComputationRunView.fromErrorOutcomes]

/-- Result construction retains the supplied residual channel exactly. -/
theorem dateTimeComputationRun_formalErrors_exact
    (input : CheckedDocument model)
    (messages : List ResidualMessage)
    (outcomes : List (FieldId × DateTimeTargetOutcome)) :
    (DateTimeComputationRunView.fromOutcomes
      input messages outcomes).formalErrorsInOperands = messages := by
  rfl

/-- The error predicate observes exactly its two error channels: a rejected rendering and a residual message. -/
theorem dateTimeComputationRun_noErrorOccurred_iff
    (view : DateTimeComputationRunView ResidualMessage) :
    view.noErrorOccurred = true ↔
      view.withErrors = [] ∧ view.formalErrorsInOperands = [] := by
  simp [DateTimeComputationRunView.noErrorOccurred,
    TemporalComputationRunView.noErrorOccurred]

/-- Reordering DateTime outcomes or residual messages preserves the extensional result. -/
theorem dateTimeComputationRun_fromOutcomes_permutation
    (input : CheckedDocument model)
    (firstMessages secondMessages : List ResidualMessage)
    (firstOutcomes secondOutcomes :
      List (FieldId × DateTimeTargetOutcome))
    (messagesPermutation : firstMessages.Perm secondMessages)
    (outcomesPermutation : firstOutcomes.Perm secondOutcomes) :
    DateTimeComputationRunView.ExtensionalEq
      (DateTimeComputationRunView.fromOutcomes
        input firstMessages firstOutcomes)
      (DateTimeComputationRunView.fromOutcomes
        input secondMessages secondOutcomes) := by
  simp only [DateTimeComputationRunView.ExtensionalEq,
    TemporalComputationRunView.ExtensionalEq,
    DateTimeComputationRunView.fromOutcomes,
    DateTimeComputationRunView.fromOutcomesAt,
    TemporalComputationRunView.fromErrorOutcomes]
  exact ⟨
    outcomesPermutation.filterMap _,
    (outcomesPermutation.filterMap _).filter _,
    outcomesPermutation.filterMap _,
    (outcomesPermutation.filter _).map _,
    messagesPermutation
  ⟩

end A12Kernel
