module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.ComputationTableControlLocks
public meta import A12Kernel.Reference.Dm.ComputationTableControlLocks

@[expose] public section

/-! # The computation-table controls over filtered stars and `SumOfTerms`

The [filter capture](../../../evidence/kernel-31.3.1/captures/fc1b-table-filters-2026-11-15/MANIFEST.sha256)
runs FC1b's `filters` controls. `QFilters` holds a root Number `A` and a two-slot repeatable `R` whose rows hold
the Numbers `X` and `K`, the computed `C := [X] + [../A]`, bounded to 9 so that a larger sum is a rejected
attempt, and the computed `D := [X] + 0`, always filled. Each table follows the [control capture](../../../evidence/kernel-31.3.1/captures/q3-controls-2026-11-13)'s
probe layout, a Number target computing its alternative's number:

| Table | Target | Alternatives | What it separates |
|---|---|---|---|
| `RootFilt` | the root | `Sum(R*/X Having [R/K] > 4) > 5`, then the same with `<= 4` | an overlap only where the filter keeps each row by that row's `K` |
| `RowCorr` | `R` | `Sum(/Probe/R*/X Having [/Probe/R/K] > [$/Probe/R/K])` above 5 or not | `$` reads the target's row, the unmarked read each candidate |
| `FiltPoison` | the root | `Sum(R*/X Having [R/C] > 3)` above 5 or not | a rejected `C` the filter reads aborts rather than dropping its row |
| `SumDrop` | the root | `Sum(R*/C Having [R/X] == 0)` above 9 or not | a row the filter drops leaves its rejected `C` unread |
| `Terms` | the root | `SumOfTerms(R*, [R/X] * [R/K])` above 81 or not | the term added over every row |
| `TermsFilt` | the root | `SumOfTerms(R* Having [R/K] > 4, [R/C])` above 9 or not | a kept row's rejected term aborts |
| `TermsDrop` | the root | `SumOfTerms(R* Having [R/X] == 0, [R/C])` above 9 or not | a dropped row's term is never read |
| `FirstLook` | the root | `FirstFilledValue(R*/D Having CurrentRepetition(R) == 1 Or [R/C] > 3)` above 4 or not | row 2's rejected `C` aborts through the kept-successor lookahead alone |

`SumDrop`'s, `Terms`', `TermsFilt`'s and `TermsDrop`'s first alternatives need two rows, a row's `X`, `K` and `C`
being at most 9. `FirstLook`'s filter keeps row 1 without reading its `C`, and row 1's `D` is filled, so only the
lookahead reads row 2's `C` before the scan stops. Full validation
draws no finding on any row, so Q3 searches every document. Every row agrees with the Kernel's computed outcomes
and formal-error channel on both strategies; each answer is then judged by Lean alone over the same run of the
model. -/

namespace A12Kernel.Dm.ComputationTableFilterLocks

open Lean ComputeCapture ComputationTableControlLocks

/-- The root tables' answers, then `RowCorr`'s at `R` and at `R[2]`, and whether every target follows its scan,
from one agreeing run. -/
private def filters : Option (List Answers × Bool) := do
  let all ← agreedOutcomes
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-filters-2026-11-15/QFilters.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-filters-2026-11-15/request-QFilters.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-filters-2026-11-15/artifact-QFilters.json")
  let rootTables := ["RootFilt", "FiltPoison", "SumDrop", "Terms", "TermsFilt", "TermsDrop", "FirstLook"]
  let root ← rootTables.mapM (answersOver all ·)
  let perRow ← ["R", "R[2]"].mapM fun row => answersOver (rowOutcomes all row "RowCorrGuardS") "RowCorr"
  let follows ← (rootTables.map (followsScanOver all ·) ++
    ["R", "R[2]"].map fun row => followsScanOver (rowOutcomes all row "RowCorrGuardS") "RowCorr").mapM id
  pure (root ++ perRow, follows.all id)

/-- `QFilters.json` agrees with the Kernel on every row; `RootFilt` overlaps through two rows kept by different
filters; `FiltPoison` and `TermsFilt` abort at a rejected `C` they reach, `SumDrop` and `TermsDrop` never, since
their filters drop every row whose `C` can be rejected; `FirstLook` aborts through its lookahead; and both rows of `R` answer `RowCorr` alike. -/
example : filters == some ([
    answer true [true, true] true true false, answer true [true, true] false false true,
    answer true [true, true] false false false, answer true [true, true] false false false,
    answer true [true, true] false false true, answer true [true, true] false false false,
    answer true [true, true] false false true,
    answer true [true, true] false false false, answer true [true, true] false false false],
    true) := by
  native_decide

/-- Whether Lean's computed outcomes and operand errors equal the Kernel's on the
[filter observations](../../../docs/sources/fc1b-computation-table-probes.md#src-fc1b-filters-observations):
`Extent0` to `Extent2`, then `FirstDate` with and without the shift leaving the range, each with and without the
`Max` beside `Today`. -/
private def observations : List Bool := [
    agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-filters-observations-2026-11-20/Extent0.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-filters-observations-2026-11-20/request-Extent0.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-filters-observations-2026-11-20/artifact-Extent0.json"),
    agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-filters-observations-2026-11-20/Extent1.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-filters-observations-2026-11-20/request-Extent1.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-filters-observations-2026-11-20/artifact-Extent1.json"),
    agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-filters-observations-2026-11-20/Extent2.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-filters-observations-2026-11-20/request-Extent2.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-filters-observations-2026-11-20/artifact-Extent2.json"),
    agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-filters-observations-2026-11-20/FirstDate-true-false.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-filters-observations-2026-11-20/request-FirstDate-true-false.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-filters-observations-2026-11-20/artifact-FirstDate-true-false.json"),
    agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-filters-observations-2026-11-20/FirstDate-true-true.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-filters-observations-2026-11-20/request-FirstDate-true-true.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-filters-observations-2026-11-20/artifact-FirstDate-true-true.json"),
    agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-filters-observations-2026-11-20/FirstDate-false-false.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-filters-observations-2026-11-20/request-FirstDate-false-false.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-filters-observations-2026-11-20/artifact-FirstDate-false-false.json"),
    agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-filters-observations-2026-11-20/FirstDate-false-true.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-filters-observations-2026-11-20/request-FirstDate-false-true.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-filters-observations-2026-11-20/artifact-FirstDate-false-true.json")]

/-- A filter reaching a shift that leaves the representable range fails its computation with the Kernel's value
fault at the target, not a calendar refusal, as the rowless documents of `Extent1` and of both `FirstDate-true`
models measure; a `Max` over the cleanly exhausted selection keeps `Today`. -/
example : observations == [true, true, true, true, true, true, true] := by
  native_decide

end A12Kernel.Dm.ComputationTableFilterLocks
