module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.ComputationTableControlLocks
public meta import A12Kernel.Reference.Dm.ComputationTableControlLocks
public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes
public import A12Kernel.Reference.Dm.ComputationCheck
public meta import A12Kernel.Reference.Dm.ComputationCheck
public import A12Kernel.Reference.Dm.Validate
public meta import A12Kernel.Reference.Dm.Validate

@[expose] public section

/-! # The computation-table controls of `SumOfProducts`

The [aggregate capture](../../../evidence/kernel-31.3.1/captures/fc7d-table-aggregates-2026-11-24/MANIFEST.sha256)
runs the controls that let FC7d's `aggregates` request admit `SumOfProducts` in a table's preconditions and
operations. `QAggregates`' root holds a Number `A` bounded 0 to 9 and a two-slot repeatable `R` whose rows hold
a Number `W` bounded 1 to 9, a one-place `U` bounded 1 to 9, and computed fields: `RC := [W]`, poisoned at `W` 3
by a division by zero; `RN`, computed only above `A` 9, so never; and `RowOp`, the product sum over every row of
`R`. The root's operation targets are `OpSp`, `OpSpB`, bounded 0 to 5, both the product sum of `W` and `U`, and
`OpSpP`, that of `RC` and `U`. Each table's first alternative is the read under test, its second `[A] >= 0`,
which every searched document meets, so no table has a gap; each follows the
[control capture](../../../evidence/kernel-31.3.1/captures/q3-controls-2026-11-13)'s probe layout, a row
table's probes declared in `R`. As `W` and `U` are at least 1, only an empty slot makes a filled row's product 0:

| Tables | First alternative | Its answer separates |
|---|---|---|
| `SpE` | the product sum equal to 0 | an empty slot or row reads 0, not UNKNOWN |
| `SpFrac` | the product sum equal to 1.5 | each product is exact, not rounded |
| `SpPair` | the product sum 0 where `Sum(R*/W)` and `Sum(R*/U)` are positive | products pair each row's cells, not the two sums |
| `SpNone` | the product sum over `RN` below 1 | a computed operand's clean no value reads 0 |
| `SpPoi`, `SpPoiR` | the product sum over `RC`, either operand first, above 300 | a poisoned cell aborts the scan, even beside an empty slot |
| `RdSpE` | `OpSp` filled and 0 | an empty source computes a filled 0, not nothing |
| `RdSpB` | `[OpSpB] > 4` | an operation's result is fitted to its target, a rejected attempt poisoning its reader |
| `RdSpP` | `[OpSpP] < -1` | a poisoned operand poisons the operation's target |
| `RowSp` | from `R`'s rows, the product sum above 81 | a star read per row spans every row, a single row's product being at most 81 |
| `RdRowOp` | `Sum(R*/RowOp) > 162` | an operation in a row reads every row, two rows' own products summing to at most 162 |

Full validation draws no finding on any row, so Q3 searches every document. Every row agrees with the Kernel's
computed outcomes and formal-error channel on both strategies; each answer is then judged by Lean alone over the
same run of the model.

The capture's one-computation models bound the shapes beside them. A `SumOfTerms` star over a group that is not
repeatable, a fixed group at the root or inside a row's, filtered or not, in an operation or a precondition,
draws the wildcard class (`AggFx…`, `AggSub…`), so no admitted model holds a filtered `SumOfTerms` whose star
ranges over no repeatable rows, while one over a repeatable group's rows is admitted (`AggRowsF`).
`SumOfProducts` is admitted from the root in a precondition and from a row in an operation (`AggSpPre`,
`AggSpRow`); unstarred, over a fixed group's stars, across two groups or into a target of another scale it
draws the class each names (`AggSpPlain`, `AggSpFx`, `AggSpMixed`, `AggSpScale`). Lean's static class of each
model's computation agrees with the 31.3.1 model check. -/

namespace A12Kernel.Dm.ComputationTableAggregateLocks

open Lean ComputeCapture ComputationTableControlLocks CaptureCodes

private def staticModels : List (String × String) := [
  ("AggFxF", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-aggregates-2026-11-24/AggFxF.json"),
  ("AggFxFPre", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-aggregates-2026-11-24/AggFxFPre.json"),
  ("AggFxU", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-aggregates-2026-11-24/AggFxU.json"),
  ("AggSubF", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-aggregates-2026-11-24/AggSubF.json"),
  ("AggSubU", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-aggregates-2026-11-24/AggSubU.json"),
  ("AggRowsF", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-aggregates-2026-11-24/AggRowsF.json"),
  ("AggSpPre", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-aggregates-2026-11-24/AggSpPre.json"),
  ("AggSpRow", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-aggregates-2026-11-24/AggSpRow.json"),
  ("AggSpPlain", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-aggregates-2026-11-24/AggSpPlain.json"),
  ("AggSpFx", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-aggregates-2026-11-24/AggSpFx.json"),
  ("AggSpMixed", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-aggregates-2026-11-24/AggSpMixed.json"),
  ("AggSpScale", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-aggregates-2026-11-24/AggSpScale.json")]

/-- The 31.3.1 model check's codes per static model, `QAggregates`' own check left out. -/
private def kernelClasses : Option (List (String × List String)) := do
  let checks ← ((Json.parse (include_str
    "../../../evidence/kernel-31.3.1/captures/fc7d-table-aggregates-2026-11-24/model-check.json")).toOption >>=
    (·.getObjValAs? (Array Json) "checks" |>.toOption))
  let all ← checks.toList.mapM fun check => do
    let model ← (check.getObjValAs? String "model").toOption
    let codes ← (check.getObjValAs? (Array String) "codes").toOption
    pure ((model.dropEnd 5).toString, codes.toList)
  pure (all.filter (·.1 != "QAggregates"))

/-- Lean's static classes of each model's one computation, `[]` when admitted; a refusal the Kernel has no class
for keeps its detail, so it never reads as an admission. -/
private def leanClasses : Option (List (String × List String)) :=
  staticModels.mapM fun (name, text) => do
    let dm ← ((parseModelJson text).bind (readModel ·)).toOption
    let language ← Language.ofCode? dm.conditionLanguage
    let computation ← dm.computations.head?
    pure (name, match checkComputation dm language computation with
      | .ok _ => []
      | .error refusal => if refusal.kernelClasses.isEmpty then [refusal.detail] else refusal.kernelClasses)

/-- Every static model has the model check's classes. -/
example : (do
    let kernel ← kernelClasses
    let lean ← leanClasses
    pure (kernel.length, (kernel.zip lean).all fun ((k, kc), (l, lc)) => k == l && kc == lc)) =
    some (12, true) := by
  native_decide

private def rootTables : List String :=
  ["SpE", "SpFrac", "SpPair", "SpNone", "SpPoi", "SpPoiR", "RdSpE", "RdSpB", "RdSpP", "RdRowOp"]

/-- The root tables' answers, then `RowSp`'s at `R` and at `R[2]`, and whether every target follows its scan,
from one agreeing run. -/
private def aggregates : Option (List Answers × Bool) := do
  let all ← agreedOutcomes
    (include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-aggregates-2026-11-24/QAggregates.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-aggregates-2026-11-24/request-QAggregates.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-aggregates-2026-11-24/artifact-QAggregates.json")
  let root ← rootTables.mapM (answersOver all ·)
  let perRow ← ["R", "R[2]"].mapM fun row => answersOver (rowOutcomes all row "RowSpGuardS") "RowSp"
  let follows ← (rootTables.map (followsScanOver all ·) ++
    ["R", "R[2]"].map fun row => followsScanOver (rowOutcomes all row "RowSpGuardS") "RowSp").mapM id
  pure (root ++ perRow, follows.all id)

/-- `QAggregates.json` agrees with the Kernel on every row. Over the whole searched domain, not only the captured
documents: `SpNone`'s first alternative always holds, since `RN` never holds a value, so its second is never
selected; those of `SpPoi`, `SpPoiR` and `RdSpP` never hold, since two rows' products sum to at most 162 and
none is negative; and only the reads of `RC`, through `SpPoi`, `SpPoiR` and `OpSpP`, and of `OpSpB`, past its
bound of 5, abort. -/
example : aggregates == some ([
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, false] true false false,
    answer true [false, true] false false true, answer true [false, true] false false true,
    answer true [true, true] true false false, answer true [true, true] true false true,
    answer true [false, true] false false true, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, true] true false false],
    true) := by
  native_decide

end A12Kernel.Dm.ComputationTableAggregateLocks
