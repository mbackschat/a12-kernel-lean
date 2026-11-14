module

public import A12Kernel.Conformance.ParallelComputationClearingPlan
public meta import A12Kernel.Conformance.ParallelComputationClearingPlan

@[expose] public section

/-! # Parallel Number same-group guard locks

These cases keep direct computation presence kind-neutral, preserve target exclusion, and read joined guards from the matched operand-group environment.
-/

namespace A12Kernel.Conformance.ParallelNumericSameGroupGuard

open A12Kernel
open A12Kernel.Conformance.ParallelComputationClearingPlan

private def checked? :=
  (checkIsolatedParallelNumericDirectRunWithGuard
    model ["Plan"] 2 operandPath (some (.ofUnjoined (.fieldFilled 3)))).toOption

private def shortCircuitChecked? :=
  (checkIsolatedParallelNumericDirectRunWithGuard
    model ["Plan"] 2 operandPath
      (some (.ofUnjoined (.or (.fieldFilled 3) (.fieldFilled 6))))).toOption

private def outcomes? (cells : List ClassifiedCellInput) :
    Option (List NumericTargetOutcome) := do
  let checked ← checked?
  let preliminary ← preliminaryFor cells
  let outcomes ← (checked.execute preliminary).toOption
  pure (outcomes.map (·.outcome))

private def shortCircuitHead? (cells : List ClassifiedCellInput) :
    Option NumericTargetOutcome := do
  let checked ← shortCircuitChecked?
  let preliminary ← preliminaryFor cells
  let outcomes ← (checked.execute preliminary).toOption
  outcomes.head?.map (·.outcome)

/- The target remains forbidden even though other fields bound by its row are admitted (spec/09 §1). -/
example :
    (match checkIsolatedParallelNumericDirectRunWithGuard
        model ["Plan"] 2 operandPath (some (.ofUnjoined (.fieldFilled 2))) with
    | .error error => some error
    | .ok _ => none) =
      some .guardNotLimitedToOperand := by
  native_decide

/- Presence of the String index field in the same matched operand row guards the Number operation without becoming a value operand. -/
example :
    let clean := cleanIndexCells ++ [
      operandNumericCell [1] { unscaled := 100, scale := 0 },
      operandNumericCell [2] { unscaled := 200, scale := 0 }
    ]
    outcomes? clean =
      some [
        .accepted { unscaled := 100, scale := 0 },
        .noValue,
        .accepted { unscaled := 200, scale := 0 }
      ] := by
  native_decide

/- Carrier lookup is not eager semantic observation: a holding left presence guard hides the malformed same-group field on its right. -/
example :
    let shortCircuit := cleanIndexCells ++ [
      operandNumericCell [1] { unscaled := 100, scale := 0 },
      { address := { field := 6, path := [1] },
        stored := "bad", raw := .rejected .malformed }
    ]
    shortCircuitHead? shortCircuit =
      some (.accepted { unscaled := 100, scale := 0 }) := by
  native_decide

end A12Kernel.Conformance.ParallelNumericSameGroupGuard
