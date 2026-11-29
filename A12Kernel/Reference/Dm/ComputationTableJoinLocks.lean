module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.ComputationTableControlLocks
public meta import A12Kernel.Reference.Dm.ComputationTableControlLocks

@[expose] public section

/-! # The computation-table controls of a keyed join

The [join capture](../../../evidence/kernel-31.3.1/captures/fc1b-table-joins-2026-11-29/MANIFEST.sha256) runs
the controls FC1b's `joins` request needs, a table whose preconditions read the partner of a keyed sibling
pair, [spec/09 §5.4](../../../spec/09-computations.md#54-parallel-joins). `QJoin` holds two two-slot repeatable
siblings indexed by a String `K`: `R`, of a Number `X`, holding every table, and its partner `P`, of a Number
`Y`, a String `L` and the computed `Src`, `RoundAccounting(0 / {[Y] - 3}, 0)`, poisoned at `Y` 3; `X` and `Y`
are bounded to 0 to 9. Each table follows the [control capture](../../../evidence/kernel-31.3.1/captures/q3-controls-2026-11-13)'s
probes, declared in `R`, where `p` is `/Probe/P`:

| Table | Common precondition | Alternatives |
|---|---|---|
| `JGap` | `[p/Y] > 0` | `[p/Y] < 3` → 1, `[p/Y] > 5` → 2 |
| `JEmpty` | none | `[p/Y] < 3` → 1, `[p/Y] >= 3` → 2 |
| `JPoison` | `[X] > 0` | `[p/Src] > 100` → 1, `[X] > 0` → 2 |
| `JMix` | none | `[X] > [p/Y]` → 1, `[X] < [p/Y]` → 2 |
| `JGuard` | `[p/Y] > 4` | `[X] > 0` → 1, `[X] > 5` → 2 |
| `JOwn` | `[X] > 0` | `[X] < 3` → 1, `[X] > 5` → 2 |
| `JStr` | none | `[p/L] == "x"` → 1, `[p/L] != "x"` → 2 |
| `JFill` | none | `FieldFilled(p/Y)` → 1, `FieldNotFilled(p/Y)` → 2 |
| `JOp` | `[X] > 0` | `[X] < 5` → `[p/Y] + 1`, `[X] > 3` → 2 |

The 41 documents are one row on each side under one key, with `X` empty, 0, 4 or 7 crossed with `Y` empty, 0,
2, 3, 4, 5 or 7, `L` `x` at an even `Y`, `y` at an odd one and empty beside an empty `Y`; `R`'s row without a
partner, and beside a partner holding another key; two `R` rows whose partners sit in the other slot, one of
them poisoned, or of which only one has a partner; and a partner alone. `QJoinE` is `QJoin` with `K` an
Enumeration of `a`, `b` and `c`, over nine of those documents. Each `R` row is judged as a root table is, its
probes renamed to the root's spelling. The rows agree with the Kernel's computed outcomes and
formal-error channel on both strategies; each answer is then judged by Lean alone over the same run. -/

namespace A12Kernel.Dm.ComputationTableJoinLocks

open Lean ComputeCapture ComputationTableControlLocks

private def tables : List String :=
  ["JGap", "JEmpty", "JPoison", "JMix", "JGuard", "JOwn", "JStr", "JFill", "JOp"]

/-- The outcomes under `R`'s rows, the partner's left out. -/
private def targetSide (outcomes : List ComputedOutcome) : List ComputedOutcome :=
  outcomes.filter (·.pointer.startsWith "Probe/R")

private def valueAt (outcomes : List ComputedOutcome) (field : String) : Option String :=
  (outcomes.find? (·.pointer == s!"Probe/{field}")).map (·.outcome)

/-- The tables' answers over every `R` row; whether every target but `JOp`'s, whose first operation reads the
partner, follows its scan; `JOp`'s target at `R` of `match.x4.y7`, `nop.x4` and `swap`; whether a row without
a partner, or beside a partner of another key, computes as beside a partner of empty cells; whether the
partner alone computes nothing under `R`; and whether `QJoinE`'s `R` computes as `QJoin`'s on the same
documents. -/
private def joins : Option (List Answers × Bool × List (Option String) × Bool × Bool × Bool) := do
  let all ← agreedOutcomes
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-joins-2026-11-29/QJoin.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-joins-2026-11-29/request-QJoin.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-joins-2026-11-29/artifact-QJoin.json")
  let rows := rowOutcomes all "R" "JOwnGuardS" ++ rowOutcomes all "R[2]" "JOwnGuardS"
  let answers ← tables.mapM (answersOver rows ·)
  let follows ← ((tables.erase "JOp").mapM (followsScanOver rows ·))
  let opValues ← [20, 32, 36].mapM fun i => (valueAt · "R/JOpT") <$> all[i]?
  -- Documents 0, 7, 14 and 21 are `match.x<X>.y<empty>`; 28 to 35 alternate `nop` and `other` per `X`.
  let unmatched ← (List.range 4).mapM fun x => do
    let matched := targetSide (← all[7 * x]?)
    pure (targetSide (← all[28 + 2 * x]?) == matched && targetSide (← all[29 + 2 * x]?) == matched)
  let partnerAlone := (targetSide (← all[40]?)).isEmpty
  let enumerated ← agreedOutcomes
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-joins-2026-11-29/QJoinE.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-joins-2026-11-29/request-QJoinE.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-joins-2026-11-29/artifact-QJoinE.json")
  -- `QJoinE`'s documents are `QJoin`'s at these positions, in the same order.
  let same ← [16, 17, 32, 33, 36, 37, 38, 39, 40].mapM fun i => targetSide <$> all[i]?
  pure (answers, follows.all id, opValues, unmatched.all id, partnerAlone, enumerated.map targetSide == same)

/-- `QJoin.json` agrees with the Kernel on every row. Every partner read binds `P`'s row by key, whatever its
slot, and a row without a partner reads one of empty cells, whose Number reads as 0, so `JEmpty` selects its
first alternative there, `JGap`'s guard fails and `JPoison` selects its second; a poisoned partner `Src`
aborts `JPoison`'s scan; `JStr` falls through both alternatives on an empty `L`; `JGuard` joins through its
common precondition alone; `JOwn` reads no partner; and `JOp`'s first operation adds 1 to the partner's `Y`,
or to 0 without a partner; and Enumeration keys pair as the String keys do. -/
example : joins == some ([
    answer true [true, true] false true false, answer true [true, true] false false false,
    answer true [false, true] false false true, answer true [true, true] false true false,
    answer true [true, false] true true false, answer true [false, true] false true false,
    answer true [true, true] false true false, answer true [true, true] false false false,
    answer true [true, true] true false false],
    true, [some "value 8", some "value 1", some "value 8"], true, true, true) := by
  native_decide

end A12Kernel.Dm.ComputationTableJoinLocks
