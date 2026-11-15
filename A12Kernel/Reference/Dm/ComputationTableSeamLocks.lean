module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.ComputationTableControlLocks
public meta import A12Kernel.Reference.Dm.ComputationTableControlLocks

@[expose] public section

/-! # The computation-table controls that break row symmetry

The [seam capture](../../../evidence/kernel-31.3.1/captures/fc1b-table-seams-2026-11-15/MANIFEST.sha256) runs
the controls that let FC1b's `rows` and `filters` requests guard accounts which two interchangeable rows hide
from Q3's one answer per target. `QSeams` holds a root Number `A`; a two-slot repeatable `R` of Numbers `X`
and `K` and the computed `E := [X] * CurrentRepetition(R) - [X] + [../A] * CurrentRepetition(R) - [../A]`,
bounded to 9, which is 0 at row 1 and `X + A` at row 2, so only row 2 can hold a rejected attempt; and a
three-slot repeatable `T` of a Number `X` with the computed `C := [X] + [../A]`, bounded to 9, and
`D := [X] + 0`, always filled. Each table follows the
[control capture](../../../evidence/kernel-31.3.1/captures/q3-controls-2026-11-13)'s probe layout:

| Table | Target | Alternatives | What it separates |
|---|---|---|---|
| `StarOther` | `R`, row 1 only | `Sum(/Probe/R*/E)` above 4 or not | row 1 aborts through row 2's rejected `E` alone |
| `DeclRow` | `R`, declared at the root | `CurrentRepetition(R)` 2, then 1 | the first alternative holds at row 2 alone |
| `Spread` | the root | `MaxValue(R*/X) - MinValue(R*/X)` above 4 or not | Max and Min over every row |
| `Count` | the root | `NumberOfFilledFields(R*/X)` above 1 or not | a count over every row |
| `MaxOnly` | the root | `MaxValue(R*/X) < 5 And Sum(R*/X) > 8`, then always | never first: a maximum below 5 bounds two rows' sum by 8 |
| `MinOnly` | the root | `MinValue(R*/X) > 4 And Sum(R*/X) < 10 And NumberOfFilledFields(R*/X) > 1`, then always | never first: two filled rows above 4 sum to at least 10 |
| `AnyE` | the root | `AtLeastOneFieldFilled(R*/E)`, then always | the quantifier stops at row 1's filled `E` |
| `AllT` | the root | `AllFieldsFilled(T*/X) And NumberOfFilledFields(T*/X) < 3`, then always | the quantifier reads every declared slot |
| `CorrRow` | `R`, row 2 only | `Sum(…R*/X Having CurrentRepetition(R) < CurrentRepetition($R))` above 5 or not | `$` reads row 2 |
| `FirstOne` | the root | `FirstFilledValue(T*/D Having CurrentRepetition(T) <= 2 Or [T/C] > 3)` above 4 or not | the lookahead stops at the kept row 2 |
| `MaxFilt`, `CountFilt`, `AnyFilt`, `FirstFilt` | the root | the operator over `R*/X` filtered by `[R/K] > 4`, then by `<= 4` | an overlap only through two rows kept by different filters |
| `AnyLook` | the root | `AtLeastOneFieldFilled` over `FirstOne`'s filtered `T*/D`, then always | the quantifier never reads row 3's filter |
| `AnyRow2` | the root | `AtLeastOneFieldFilled(R*/E Having CurrentRepetition(R) == 2)`, then always | a rejected `E` the quantifier reaches aborts it |

`StarOther` to `AllT` are `rows`' controls, the rest `filters'`. Full validation draws no finding on any row, so Q3
searches every document. Every row agrees with the Kernel's computed outcomes and formal-error channel on both
strategies; each answer is then judged by Lean alone over the same run of the model. -/

namespace A12Kernel.Dm.ComputationTableSeamLocks

open Lean ComputeCapture ComputationTableControlLocks

private def rootTables : List String :=
  ["Spread", "Count", "MaxOnly", "MinOnly", "AnyE", "AllT", "FirstOne", "MaxFilt", "CountFilt", "AnyFilt",
    "FirstFilt", "AnyLook", "AnyRow2"]

private def rowTables : List String := ["StarOther", "DeclRow", "CorrRow"]

/-- The root tables' answers, then each row table's at `R` and at `R[2]`, and whether every target follows its
scan, from one agreeing run. -/
private def seams : Option (List Answers × Bool) := do
  let all ← agreedOutcomes
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-seams-2026-11-15/QSeams.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-seams-2026-11-15/request-QSeams.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-seams-2026-11-15/artifact-QSeams.json")
  let root ← rootTables.mapM (answersOver all ·)
  let perRow ← ["R", "R[2]"].mapM fun row => rowTables.mapM (answersOver (rowOutcomes all row "StarOtherGuardS") ·)
  let follows ← (rootTables.map (followsScanOver all ·) ++
    (["R", "R[2]"].flatMap fun row => rowTables.map (followsScanOver (rowOutcomes all row "StarOtherGuardS") ·))).mapM id
  pure (root ++ perRow.flatten, follows.all id)

/-- `QSeams.json` agrees with the Kernel on every row. `Spread`, `Count` and `CorrRow` select their first
alternative only through two rows; `MaxOnly`'s and `MinOnly`'s first alternatives never hold, since `X` is
whole and `R` holds at most two rows, and `AllT`'s never does, since every declared slot of `T` counts; `AnyE`, `FirstOne` and `AnyLook` never abort, while `AnyRow2` and row 1's `StarOther` do; the filtered
`MaxFilt`, `CountFilt`, `AnyFilt` and `FirstFilt` overlap; and `DeclRow` selects its first alternative at `R[2]` alone. -/
example : seams == some ([
    answer true [true, true] false false false, answer true [true, true] false false false,
    answer true [false, true] false false false, answer true [false, true] false false false,
    answer true [true, true] true false false, answer true [false, true] false false false,
    answer true [true, true] false false false, answer true [true, true] true true false,
    answer true [true, true] true true false, answer true [true, true] true true false,
    answer true [true, true] true true false, answer true [true, true] true false false,
    answer true [true, true] true false true,
    answer true [true, true] false false true, answer true [false, true] false false false,
    answer false [false, false] false false false,
    answer false [false, false] false false false, answer true [true, false] false false false,
    answer true [true, true] false false false],
    true) := by
  native_decide

end A12Kernel.Dm.ComputationTableSeamLocks
