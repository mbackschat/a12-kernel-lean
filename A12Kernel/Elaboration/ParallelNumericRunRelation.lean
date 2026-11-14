module

public import A12Kernel.Elaboration.ParallelNumericRun

@[expose] public section

/-! # Dependency-enabled repeatable Number batch relation

This purpose-specific relation schedules whole checked repeatable Number tables. Its state records completed table targets separately from emitted addressed outcomes, because a structurally suppressed table may emit no rows and must still enable a dependent table. Table execution, exact addressed overlay, and rich outcomes remain owned by the existing parallel Number run.
-/

namespace A12Kernel

abbrev ParallelNumericRunBatch := FieldId × List ParallelNumericDirectOutcome

/-- Private scheduling state for successful repeatable Number table batches. -/
structure ParallelNumericTransitionState where
  completedTargets : List FieldId := []
  outcomes : List ParallelNumericDirectOutcome := []
  skipped : List CellAddr := []
  deriving Repr, DecidableEq

namespace ParallelNumericTransitionState

def runState (state : ParallelNumericTransitionState) :
    ParallelNumericRunState :=
  { completed := state.outcomes, skipped := state.skipped }

end ParallelNumericTransitionState

/-- Every other plan target statically referenced by the table has completed, including an
action-free completion. The table's own target never blocks it: a positive read of its containing
group is admitted, and every other self-read is the operation's own target ban. -/
def ParallelNumericDependenciesEnabled
    (plan : CheckedParallelNumericPlan model)
    (table : CheckedParallelNumericAlternativeTable model)
    (state : ParallelNumericTransitionState) : Prop :=
  ∀ dependency ∈ plan.targetFields, dependency ≠ table.targetField →
    table.referencesField dependency = true →
      dependency ∈ state.completedTargets

/-- One independently chosen successful whole-table batch. -/
inductive ParallelNumericRunTransition
    (plan : CheckedParallelNumericPlan model)
    (preliminary : CheckedIndexPreliminary model) :
    ParallelNumericTransitionState → ParallelNumericRunBatch →
      ParallelNumericTransitionState → Prop where
  | compute
      (table : CheckedParallelNumericAlternativeTable model)
      (member : table ∈ plan.tables)
      (pending : table.targetField ∉ state.completedTargets)
      (enabled : ParallelNumericDependenciesEnabled plan table state)
      (outcomes : List ParallelNumericDirectOutcome)
      (executed :
        table.executeWithRead preliminary
          (plan.readPolicy state.runState preliminary.base) preliminary.base.parallelGuardContextAt = .ok outcomes)
      (skipped : List CellAddr)
      (covered : table.skippedTargets preliminary = .ok skipped) :
      ParallelNumericRunTransition plan preliminary state
        (table.targetField, outcomes) {
          completedTargets := state.completedTargets ++ [table.targetField]
          outcomes := state.outcomes ++ outcomes
          skipped := state.skipped ++ skipped
        }

/-- One independently chosen enabled repeatable Number table whose structural
execution or skipped-target coverage fault terminates the run without advancing
any transition state. Rich no-value, rejected, and poison outcomes remain
successful batches rather than failures here. -/
inductive ParallelNumericRunFailureTransition
    (plan : CheckedParallelNumericPlan model)
    (preliminary : CheckedIndexPreliminary model) :
    ParallelNumericTransitionState →
      CheckedParallelNumericPlan.ExecutionFault → Prop where
  | fail
      (table : CheckedParallelNumericAlternativeTable model)
      (member : table ∈ plan.tables)
      (pending : table.targetField ∉ state.completedTargets)
      (enabled : ParallelNumericDependenciesEnabled plan table state)
      (error : CheckedIsolatedParallelNumericDirectRun.ExecutionError)
      (executed :
        table.executeWithRead preliminary
          (plan.readPolicy state.runState preliminary.base) preliminary.base.parallelGuardContextAt = .error error) :
      ParallelNumericRunFailureTransition plan preliminary state
        (.table table.targetField error)
  | uncovered
      (table : CheckedParallelNumericAlternativeTable model)
      (member : table ∈ plan.tables)
      (pending : table.targetField ∉ state.completedTargets)
      (enabled : ParallelNumericDependenciesEnabled plan table state)
      (outcomes : List ParallelNumericDirectOutcome)
      (executed :
        table.executeWithRead preliminary
          (plan.readPolicy state.runState preliminary.base) preliminary.base.parallelGuardContextAt = .ok outcomes)
      (error : CheckedIsolatedParallelNumericDirectRun.ExecutionError)
      (covered : table.skippedTargets preliminary = .error error) :
      ParallelNumericRunFailureTransition plan preliminary state
        (.table table.targetField error)

/-- Finite successful closure used only for fixed-executor soundness. -/
inductive ParallelNumericRunTrace
    (plan : CheckedParallelNumericPlan model)
    (preliminary : CheckedIndexPreliminary model) :
    ParallelNumericTransitionState → List ParallelNumericRunBatch →
      ParallelNumericTransitionState → Prop where
  | nil (state) : ParallelNumericRunTrace plan preliminary state [] state
  | cons
      (step : ParallelNumericRunTransition plan preliminary state batch next)
      (rest : ParallelNumericRunTrace plan preliminary next batches final) :
      ParallelNumericRunTrace plan preliminary state (batch :: batches) final

/-- A finite successful whole-table prefix followed by one enabled structural
table failure at the unchanged terminal state. -/
inductive ParallelNumericRunFailureTrace
    (plan : CheckedParallelNumericPlan model)
    (preliminary : CheckedIndexPreliminary model) :
    ParallelNumericTransitionState → List ParallelNumericRunBatch →
      ParallelNumericTransitionState →
      CheckedParallelNumericPlan.ExecutionFault → Prop where
  | failed
      (failure : ParallelNumericRunFailureTransition plan preliminary
        state fault) :
      ParallelNumericRunFailureTrace plan preliminary
        state [] state fault
  | cons
      (step : ParallelNumericRunTransition plan preliminary state batch next)
      (rest : ParallelNumericRunFailureTrace plan preliminary
        next batches final fault) :
      ParallelNumericRunFailureTrace plan preliminary
        state (batch :: batches) final fault

end A12Kernel
