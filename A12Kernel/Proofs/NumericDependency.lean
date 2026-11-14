module

public import A12Kernel.Semantics.NumericApplication
public import A12Kernel.Semantics.NumericDependency
import all A12Kernel.Semantics.NumericApplication
import all A12Kernel.Semantics.NumericDependency
import all A12Kernel.Semantics.Observation

@[expose] public section

/-! # Numeric dependency-projection laws -/

namespace A12Kernel

/-- Clean emptiness at the dependency boundary comes exactly from a clean no-result producer. -/
theorem numericDependency_empty_iff_noValue
    (outcome : NumericTargetOutcome) :
    outcome.dependencyObservation = .empty ↔ outcome = .noValue := by
  cases outcome <;>
    simp [NumericTargetOutcome.dependencyObservation]

/-- An exact stored dependency value comes exactly from the matching accepted producer outcome. -/
theorem numericDependency_value_iff_accepted
    (outcome : NumericTargetOutcome) (stored : StoredNumber) :
    outcome.dependencyObservation = .value stored ↔
      outcome = .accepted stored := by
  cases outcome <;>
    simp [NumericTargetOutcome.dependencyObservation]

/-- A calculation-local invalid result is poison rather than clean empty at the dependency boundary. -/
theorem numericInvalidity_dependency_is_poisoned
    (cause : NumericTargetInvalidity) :
    (NumericTargetOutcome.invalidNoValue cause).dependencyObservation =
      .poisoned := by
  rfl

/-- The dependency projection never exposes a rejected attempted value or its target-check subclass. -/
theorem rejectedNumericDependency_doesNotExposeAttempt
    (first second : StoredNumber)
    (firstCause secondCause : NumericTargetError) :
    (NumericTargetOutcome.rejected first firstCause).dependencyObservation =
      (NumericTargetOutcome.rejected second secondCause).dependencyObservation := by
  rfl

/-- Every Number dependency projection satisfies the checked-cell representation invariant. -/
theorem numericDependencyCell_wellFormed
    (outcome : NumericTargetOutcome) :
    (NumericDependencyCell.ofOutcome outcome).checked.WellFormed :=
  (NumericDependencyCell.ofOutcome outcome).wellFormed

/-- Clean no-result is a clean empty read after entering the checked-cell boundary. -/
theorem noValueNumericDependency_reads_empty :
    observeCell .computation
      (NumericDependencyCell.ofOutcome .noValue).checked = .empty := by
  rfl

/-- An accepted Number producer exposes its exact rational amount to a later numeric read. -/
theorem acceptedNumericDependency_reads_exactAmount
    (stored : StoredNumber) :
    observeCell .computation
      (NumericDependencyCell.ofOutcome (.accepted stored)).checked =
        .value (.num stored.amount) := by
  rfl

/-- Rejected attempts, calculation-local invalidity, and inherited poison all become the same cause-blind computed-dependency read. -/
theorem invalidNumericDependencies_read_computedDependencyPoison
    (attempted : StoredNumber) (targetError : NumericTargetError)
    (invalidity : NumericTargetInvalidity) (inherited : FormalCause) :
    observeCell .computation
        (NumericDependencyCell.ofOutcome
          (.rejected attempted targetError)).checked =
          .poison .computedDependency ∧
      observeCell .computation
        (NumericDependencyCell.ofOutcome
          (.invalidNoValue invalidity)).checked =
          .poison .computedDependency ∧
      observeCell .computation
        (NumericDependencyCell.ofOutcome
          (.inheritedPoison inherited)).checked =
          .poison .computedDependency := by
  exact ⟨rfl, rfl, rfl⟩

/-- Clean no-result and calculation invalidity remain distinct after entering the checked-cell dependency boundary. -/
theorem noValueNumericDependency_ne_invalidityCell
    (cause : NumericTargetInvalidity) :
    (NumericDependencyCell.ofOutcome .noValue).checked ≠
      (NumericDependencyCell.ofOutcome (.invalidNoValue cause)).checked := by
  cases cause
  decide

/-- Exact application plus observable delta still cannot determine dependency meaning: quiet no-result is clean empty, while calculation invalidity is poison. -/
theorem same_numericApplicationAndDelta_doesNotImply_sameDependency
    (prior : NumericTargetState) (cause : NumericTargetInvalidity) :
    NumericTargetOutcome.noValue.applyTo prior =
        (NumericTargetOutcome.invalidNoValue cause).applyTo prior ∧
      NumericTargetOutcome.noValue.projectDelta prior.toDeltaPrior =
        (NumericTargetOutcome.invalidNoValue cause).projectDelta
          prior.toDeltaPrior ∧
      NumericTargetOutcome.noValue.dependencyObservation ≠
        (NumericTargetOutcome.invalidNoValue cause).dependencyObservation := by
  exact ⟨rfl, rfl, by
    simp [NumericTargetOutcome.dependencyObservation]⟩

end A12Kernel
