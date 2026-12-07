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
a Number `W` bounded 1 to 9, one-place `U` and `V` bounded 1 to 9, and computed fields: `RC`, `[W]` plus a
division by `[W] - 3`, so `W`'s value, 0 where `W` is unfilled, and poison by division by zero at `W` 3; `RN`,
computed only above `A` 9, so never; and `RowOp`, the product sum over every row of `R`. The root's operation
targets are `OpSp`, `OpSpB`, bounded 0 to 5, both the product sum of `W` and `U`, and `OpSpP`, that of `RC` and
`U`. Each table's first alternative is the read under test, its second `[A] >= 0`, which every searched document
meets, so no table has a gap; each follows the
[control capture](../../../evidence/kernel-31.3.1/captures/q3-controls-2026-11-13)'s probe layout, a row
table's probes declared in `R`. A question asks whether some document has its property, so a table separates an
account only where its first alternative holds on no document under that account. As `W`, `U` and `V` are at
least 1, only an empty slot makes a filled row's product 0:

| Tables | First alternative | Its answer separates |
|---|---|---|
| `SpE` | the product sum equal to 0 | none alone: a document without rows meets it under any reading of a cell |
| `SpFrac`, `SpScale` | the product sum equal to 1.5; that of `U` and `V` equal to 2.25 | each product is exact at the sum of its operands' scales, not rounded |
| `SpPair` | the product sum 0 where `Sum(R*/W)` and `Sum(R*/U)` are positive | an empty slot reads 0, not UNKNOWN, and products pair each row's cells, not the two sums |
| `SpNone` | the product sum over `RN` below 1 | a computed operand's clean no value reads 0: as UNKNOWN the second alternative is selected, as poison the scan aborts |
| `SpRc` | the product sum over `RC` equal to 1.5 | a computed operand's value is read, not as empty |
| `SpPoi`, `SpPoiR` | the product sum over `RC`, either operand first, above 300 | a poisoned cell aborts the scan |
| `RdSpE`, `RdSpE0` | `OpSp` filled and 0; filled where no `W` or `U` is | an operation over unfilled cells computes a filled 0, not nothing |
| `RdSpB` | `[OpSpB] > 4` | an operation's result is fitted to its target, a rejected attempt poisoning its reader |
| `RdSpP` | `[OpSpP] < -1` | a poisoned operand poisons the operation's target |
| `RowSp` | from `R`'s rows, the product sum above 81 | a star read per row spans more than its row, a single row's product being at most 81 |
| `RowLater`, `RowEarlier` | from `R`'s first or second row, the product sum above that row's own product | the star reaches the rows after and before its own |
| `RowStop` | from the second row, the sum above 3 with that row's `W` above 3 and the only `W` filled | a row with an unfilled cell does not end the scan |
| `RdRowOp` | `Sum(R*/RowOp) > 162` | an operation in a row reads every row, two rows' own products summing to at most 162 |

Full validation draws no finding on any row, so Q3 searches every document. Every row agrees with the Kernel's
computed outcomes and formal-error channel on both strategies; each answer is then judged by Lean alone over the
same run of the model, a row table's at `R` and at `R[2]`, Q3's answer for it being either row's.

The capture's one-computation models bound the shapes beside them. A `SumOfTerms` star over a group that is not
repeatable draws the wildcard class over a fixed group at the root, filtered or not in an operation and filtered
in a precondition, and over a fixed group inside a row's, filtered or not in an operation (`AggFx…`,
`AggSub…`), while a filtered one over a repeatable group's rows is admitted (`AggRowsF`). `SumOfProducts` is
admitted from the root in a precondition and from a row in an operation (`AggSpPre`, `AggSpRow`); unstarred
inside a row, over a fixed group's stars, across two groups or into a target of a smaller scale it draws the
class each names (`AggSpPlain`, `AggSpFx`, `AggSpMixed`, `AggSpScale`). Lean's static class of each model's
computation agrees with the 31.3.1 model check. -/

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
  ["SpE", "SpFrac", "SpPair", "SpNone", "SpPoi", "SpPoiR", "RdSpE", "RdSpB", "RdSpP", "RdRowOp", "SpScale", "SpRc",
    "RdSpE0"]

private def rowTables : List String := ["RowSp", "RowLater", "RowEarlier", "RowStop"]

/-- The root tables' answers, then the row tables' at `R` and at `R[2]`, and whether every target follows its
scan, from one agreeing run. -/
private def aggregates : Option (List Answers × Bool) := do
  let all ← agreedOutcomes
    (include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-aggregates-2026-11-24/QAggregates.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-aggregates-2026-11-24/request-QAggregates.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-aggregates-2026-11-24/artifact-QAggregates.json")
  let root ← rootTables.mapM (answersOver all ·)
  let perRow ← ["R", "R[2]"].mapM fun row => rowTables.mapM (answersOver (rowOutcomes all row "RowSpGuardS") ·)
  let follows ← (rootTables.map (followsScanOver all ·) ++
    (["R", "R[2]"].flatMap fun row => rowTables.map (followsScanOver (rowOutcomes all row "RowSpGuardS") ·))).mapM id
  pure (root ++ perRow.flatten, follows.all id)

/-- `QAggregates.json` agrees with the Kernel on every row. Derived by hand over the whole searched domain, which this
example does not check, **unverified**: `SpNone`'s first alternative always holds, since `RN` never holds a value, so its second is never
selected; those of `SpPoi`, `SpPoiR` and `RdSpP` never hold, since two rows' products sum to at most 162 and
none is negative; only the reads of `RC`, through `SpPoi`, `SpPoiR`, `SpRc` and `OpSpP`, and of `OpSpB`, past
its bound of 5, abort; and `RowLater` holds only at `R`, `RowEarlier` and `RowStop` only at `R[2]`, by their
`CurrentRepetition` conjuncts. -/
example : aggregates == some ([
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, false] true false false,
    answer true [false, true] false false true, answer true [false, true] false false true,
    answer true [true, true] true false false, answer true [true, true] true false true,
    answer true [false, true] false false true, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, true] true false true,
    answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [false, true] false false false, answer true [false, true] false false false,
    answer true [true, true] true false false, answer true [false, true] false false false,
    answer true [true, true] true false false, answer true [true, true] true false false],
    true) := by
  native_decide

/-- The [empty-placement documents](../../../evidence/kernel-31.3.1/captures/fc7d-empty-placement-2026-11-30/MANIFEST.sha256) hold one
`R` row, its `U` and `W` omitted or written empty in each combination: Lean agrees with the Kernel on every
outcome, and `SpNone`'s first alternative selects 1 on all four, a present-empty cell reading as an omitted one
in each product. -/
example : ((agreedOutcomes
    (include_str "../../../evidence/kernel-31.3.1/captures/fc7d-empty-placement-2026-11-30/QAggregates.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc7d-empty-placement-2026-11-30/request-QAggregates.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc7d-empty-placement-2026-11-30/artifact-QAggregates.json")).map fun rows =>
      rows.map fun outcomes => (answersOver [outcomes] "SpNone").map (·.selected)) =
    some (List.replicate 4 (some [true, false])) := by
  native_decide

end A12Kernel.Dm.ComputationTableAggregateLocks
