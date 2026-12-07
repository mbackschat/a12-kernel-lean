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

/-! # The computation-table controls of `ValueAsDate` and the `DateRange` constructor

The [temporal capture](../../../evidence/kernel-31.3.1/captures/fc7d-table-temporal-2026-11-24/MANIFEST.sha256)
runs the controls that let FC7d's `temporal` request admit `ValueAsDate` and the `DateRange` constructor in a
table's preconditions and operations. `QTemporal`'s root holds a Number `A` bounded 0 to 9, a month-optional
Date `PD`, a year-optional Date `PY`, Dates `Ref`, `S` and `E`, a range `Rg`, and computed fields: `CN`, above
`A` 0 the value of `A` plus a division by `[A] - 3`, so poison at `A` 3 and no value where `A` is unfilled;
`CS`, `S` shifted by one day where `[CN] >= 0`, so poison at `A` 3, an unfilled `CN` reading 0; `Vf`, `Vl` and `Vy`, `ValueAsDate` of `PD` at its first and last day and of
`PY` at its first; and the ranges `Dr`, constructed from `S` and `E`, and `DrC`, from `CS` and `E`. A two-slot
repeatable `R` holds a month-optional `PDr`. Each table's first alternative is the read under test, its second
`[A] >= 0`; each follows the [control capture](../../../evidence/kernel-31.3.1/captures/q3-controls-2026-11-13)'s
probe layout, the row table's probes declared in `R`. A question asks whether some document has its property, so
a table separates an account only where its first alternative holds on no document under that account:

| Tables | First alternative | Its answer separates |
|---|---|---|
| `VfLt`, `VfGe`, `VfEq` | `ValueAsDate(PD, FirstDay)` against `Ref` | a month-only value resolves to its month's first day, a full one to itself |
| `VlLeap`, `VlDec` | `ValueAsDate(PD, LastDay)` on February 29 or December 31 | none alone: a full value on that day meets it under any reading of the last day |
| `VfYear`, `VFull` | in 2024, both days of a value 365 days apart, then both days of a full value on a 15th | a year-only value spans its whole year, its last day not the next year's first; a full one resolves to itself either way |
| `VSpan` | in 2024, the first day equal to `Ref` and the last 28 days later | only a leap February's month-only value, so the last day follows the leap year, is not the next month's first, and the two days are not swapped |
| `VyLt` | `ValueAsDate(PY, FirstDay) < [Ref]` | a year-only value's first day, not its year's end |
| `VfAdd` | `AddDays` of the first day, equal to `Ref` | the resolved day is a Date operand of a shift |
| `VfEmpty` | `ValueAsDate` of an unfilled `PD` either below or not below `Ref` | none alone: it never holds, an unfilled source comparing neither way |
| `VfDiff`, `VfDiffE` | `DifferenceInDays` of the first day and `Ref` equal to 0, then only with `PD` unfilled | an unfilled source's difference reads 0, not UNKNOWN |
| `DrEq`, `DrNe` | `DateRange(S, E)` equal to, then unequal to, `Rg` | the constructor compares as a range |
| `DrRev`, `DrRevEq` | with `S` after `E`, the construction unequal, then equal, to `Rg` | a reversed construction compares as the pair `(S, E)` as written, neither aborting, reading UNKNOWN nor swapped into order |
| `DrNeRgEmpty`, `DrNeEmpty` | the constructed range unequal to `Rg` with `Rg`, then `E`, unfilled | none alone: they never hold, `!=` beside an unfilled side not holding |
| `DrCs` | the range from `CS` equal to `Rg` | the constructor reads a computed endpoint; a poisoned one aborts the scan, also beside an unfilled `E` |
| `RdVf`, `RdVl`, `RdVfE`, `RdVyE` | the targets of `Vf`, `Vl`, `Vy` read, filled or not | an operation computes a day, and nothing from an unfilled source or an omitted year; `RdVl` alone separates no reading of the last day |
| `RdSpan`, `RdYear` | in 2024, `Vf` equal to `Ref` and `Vl` 28, then 365, days later | the operation resolves a leap February and a leap year's whole span, neither swapped nor ending at the next period's first day |
| `RdDr`, `RdDrNoE`, `RdDrNoS` | `Dr` read, filled or with either endpoint unfilled | an operation computes the range, nothing without an endpoint, and a reversed range is a rejected attempt whose readers abort |
| `RdDrC` | `DrC` read where `E` is more than 9 days after `S`, so `CS` never passes `E` | a poisoned endpoint poisons the constructed target, the only abort left |
| `RowVf` | from `R`'s second row, its own `PDr`'s first day equal to `Ref` | the source is read in the evaluating row |

Full validation draws no finding on any row, so Q3 searches every document. Every row agrees with the Kernel's
computed outcomes and formal-error channel on both strategies; each answer is then judged by Lean alone over the
same run of the model, the row table's at `R` and at `R[2]`, Q3's answer for it being either row's.

The capture's one-computation models bound the shapes beside them. Both operators are admitted from a row over
the row's own field (`TfDrRow`, `TfVadRow`); a starred source draws `MVK_NO_WILDCARDS_ALLOWED` and a row's field
named from the root `MVK_NO_WILDCARD` (`TfDrStar`, `TfVadStar`, `TfDrParent`, `TfVadParent`). A constructed
range into a target of another format draws `MVK_INVALID_COMPARE_TO_DATE_RANGE` (`TfDrFmt`); `ValueAsDate` over
a full Date `MVK_INVALID_DATE_TYPE_FOR_OP` (`TfVadFull`) and into a partial target `MVK_INVALID_DATE_TYPE`
(`TfVadTgt`). Every range operator's slot reads a field, so a String literal, a bracketed read, a braced
operation, a constructed range, a shifted Date or `Today` there, and `ValueAsDate` as an extractor's operand, draw
`MVK_UNEXPECTED_TOKEN` (`TfOvlStr`, `TfStartStr`, `TfOvlBr`, `TfEpBr`, `TfStartBr`, `TfEpBrace`, `TfOvl`, `TfStart`,
`TfEnd`, `TfEpCtor`, `TfEpShift`, `TfEpToday`, `TfVadYear`), while a digit-only number there is read as a field's name and draws
`MVK_INVALID_ENTITY` (`TfStartNum`). Lean's static class of each model's computation agrees with the 31.3.1
model check. -/

namespace A12Kernel.Dm.ComputationTableDateRangeLocks

open Lean ComputeCapture ComputationTableControlLocks CaptureCodes

private def staticModels : List (String × String) := [
  ("TfDrFmt", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-temporal-2026-11-24/TfDrFmt.json"),
  ("TfDrParent", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-temporal-2026-11-24/TfDrParent.json"),
  ("TfDrRow", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-temporal-2026-11-24/TfDrRow.json"),
  ("TfDrStar", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-temporal-2026-11-24/TfDrStar.json"),
  ("TfEnd", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-temporal-2026-11-24/TfEnd.json"),
  ("TfEpBr", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-temporal-2026-11-24/TfEpBr.json"),
  ("TfEpBrace", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-temporal-2026-11-24/TfEpBrace.json"),
  ("TfEpCtor", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-temporal-2026-11-24/TfEpCtor.json"),
  ("TfEpShift", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-temporal-2026-11-24/TfEpShift.json"),
  ("TfEpToday", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-temporal-2026-11-24/TfEpToday.json"),
  ("TfOvl", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-temporal-2026-11-24/TfOvl.json"),
  ("TfOvlBr", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-temporal-2026-11-24/TfOvlBr.json"),
  ("TfOvlStr", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-temporal-2026-11-24/TfOvlStr.json"),
  ("TfStart", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-temporal-2026-11-24/TfStart.json"),
  ("TfStartBr", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-temporal-2026-11-24/TfStartBr.json"),
  ("TfStartNum", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-temporal-2026-11-24/TfStartNum.json"),
  ("TfStartStr", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-temporal-2026-11-24/TfStartStr.json"),
  ("TfVadFull", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-temporal-2026-11-24/TfVadFull.json"),
  ("TfVadParent", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-temporal-2026-11-24/TfVadParent.json"),
  ("TfVadRow", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-temporal-2026-11-24/TfVadRow.json"),
  ("TfVadStar", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-temporal-2026-11-24/TfVadStar.json"),
  ("TfVadTgt", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-temporal-2026-11-24/TfVadTgt.json"),
  ("TfVadYear", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-temporal-2026-11-24/TfVadYear.json")]

/-- The 31.3.1 model check's codes per static model in `modelCheck`, the probe model `probe`'s own left out. -/
private def kernelClassesIn (modelCheck probe : String) : Option (List (String × List String)) := do
  let checks ← ((Json.parse modelCheck).toOption >>= (·.getObjValAs? (Array Json) "checks" |>.toOption))
  let all ← checks.toList.mapM fun check => do
    let model ← (check.getObjValAs? String "model").toOption
    let codes ← (check.getObjValAs? (Array String) "codes").toOption
    pure ((model.dropEnd 5).toString, codes.toList)
  pure (all.filter (·.1 != probe))

private def kernelClasses : Option (List (String × List String)) := kernelClassesIn (include_str
  "../../../evidence/kernel-31.3.1/captures/fc7d-table-temporal-2026-11-24/model-check.json") "QTemporal"

/-- Lean's static classes of each model's one computation, `[]` when admitted; a refusal the Kernel has no class
for keeps its detail, so it never reads as an admission. -/
private def leanClassesOf (models : List (String × String)) : Option (List (String × List String)) :=
  models.mapM fun (name, text) => do
    let dm ← ((parseModelJson text).bind (readModel ·)).toOption
    let language ← Language.ofCode? dm.conditionLanguage
    let computation ← dm.computations.head?
    pure (name, match checkComputation dm language computation with
      | .ok _ => []
      | .error refusal => if refusal.kernelClasses.isEmpty then [refusal.detail] else refusal.kernelClasses)

/-- Every static model has the model check's classes. -/
example : (do
    let kernel ← kernelClasses
    let lean ← leanClassesOf staticModels
    pure (kernel.length, (kernel.zip lean).all fun ((k, kc), (l, lc)) => k == l && kc == lc)) =
    some (23, true) := by
  native_decide

private def rootTables : List String :=
  ["VfLt", "VfGe", "VfEmpty", "VfEq", "VlLeap", "VlDec", "VfYear", "VFull", "VSpan", "VyLt", "VfDiff", "VfDiffE",
    "VfAdd", "DrEq", "DrNe", "DrRev", "DrRevEq", "DrNeRgEmpty", "DrNeEmpty", "DrCs", "RdVf", "RdVl", "RdSpan", "RdYear",
    "RdVfE", "RdVyE", "RdDr", "RdDrNoE", "RdDrNoS", "RdDrC"]

/-- The root tables' answers, then the row table's at `R` and at `R[2]`, and whether every target follows its
scan, from one agreeing run. -/
private def temporal : Option (List Answers × Bool) := do
  let all ← agreedOutcomes
    (include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-temporal-2026-11-24/QTemporal.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-temporal-2026-11-24/request-QTemporal.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-temporal-2026-11-24/artifact-QTemporal.json")
  let root ← rootTables.mapM (answersOver all ·)
  let perRow ← ["R", "R[2]"].mapM fun row => answersOver (rowOutcomes all row "RowVfGuardS") "RowVf"
  let follows ← (rootTables.map (followsScanOver all ·) ++
    (["R", "R[2]"].map fun row => followsScanOver (rowOutcomes all row "RowVfGuardS") "RowVf")).mapM id
  pure (root ++ perRow, follows.all id)

/-- `QTemporal.json` agrees with the Kernel on every row. Derived by hand over the whole searched domain, which this
example does not check, **unverified**: `VfEmpty`'s, `DrNeRgEmpty`'s and `DrNeEmpty`'s first alternatives never hold, each requiring an unfilled
side to compare, nor does `DrRevEq`'s, a reversed pair never equal to a stored ordered one; only `CS`'s poison at `A` 3,
through `DrCs` and `RdDrC`, and the reversed range rejected at `Dr`, through its readers `RdDr`, `RdDrNoE` and
`RdDrNoS`, abort; and `RowVf` holds only at `R[2]`, by its `CurrentRepetition` conjunct. -/
example : temporal == some ([
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [false, true] false false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [false, true] false false false, answer true [false, true] false false false,
    answer true [false, true] false false false, answer true [true, true] true false true,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false true, answer true [true, true] true false true,
    answer true [true, true] true false true, answer true [true, true] true false true,
    answer true [false, true] false false false, answer true [true, true] true false false],
    true) := by
  native_decide

/-! The [omitted-year capture](../../../evidence/kernel-31.3.1/captures/fc7d-temporal-omitted-year-2026-11-30/MANIFEST.sha256) reads `ValueAsDate` of a year-optional Date whose year
is omitted: a Number operation's day, month or year difference over it, alone, in arithmetic or with both operands
so read, writes the difference of an empty operand, `0`; a guard and a validation rule comparing that difference
read it UNKNOWN, unlike an empty source, whose difference reads `0` there too; and as a Date shift's amount or
shifted Date it leaves the target unwritten
([checkpoint](../../../docs/sources/fc1b-computation-table-probes.md#src-fc7d-temporal-omitted-year)). -/

private def omittedYear : List (String × Capture) := [
  ("OYCompose",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-omitted-year-2026-11-30/OYCompose.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-omitted-year-2026-11-30/request-OYCompose.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-omitted-year-2026-11-30/artifact-OYCompose.json" }),
  ("OYFallback",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-omitted-year-2026-11-30/OYFallback.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-omitted-year-2026-11-30/request-OYFallback.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-omitted-year-2026-11-30/artifact-OYFallback.json" }),
  ("OYValidation",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-omitted-year-2026-11-30/OYValidation.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-omitted-year-2026-11-30/request-OYValidation.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-omitted-year-2026-11-30/artifact-OYValidation.json" })]

/-! The [nested-shift capture](../../../evidence/kernel-31.3.1/captures/fc7d-temporal-nested-shift-2026-11-30/MANIFEST.sha256) composes that difference further: a Number
difference from a Date shifted by it, by it plus one, by a two-row `SumOfTerms` of it plus one, or by it plus a
day extracted from a shifted `ValueAsDate`, writes `0`, the shifted Date reading empty, while the same `SumOfTerms`
written to a Number sums the omitted-year row's term as 1
([checkpoint](../../../docs/sources/fc1b-computation-table-probes.md#src-fc7d-temporal-nested-shift)). `NSSum`
shifts by that `SumOfTerms` too, the omitted-year row's term staying non-relevant there and clearing the shift, and
`NSTerm`, `NSSum` without its shifts, isolates the direct sum. -/

private def nestedShift : List (String × Capture) := [
  ("NSArith",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-nested-shift-2026-11-30/NSArith.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-nested-shift-2026-11-30/request-NSArith.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-nested-shift-2026-11-30/artifact-NSArith.json" }),
  ("NSAxes",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-nested-shift-2026-11-30/NSAxes.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-nested-shift-2026-11-30/request-NSAxes.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-nested-shift-2026-11-30/artifact-NSAxes.json" }),
  ("NSMixed",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-nested-shift-2026-11-30/NSMixed.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-nested-shift-2026-11-30/request-NSMixed.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-nested-shift-2026-11-30/artifact-NSMixed.json" }),
  ("NSSum",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-nested-shift-2026-11-30/NSSum.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-nested-shift-2026-11-30/request-NSSum.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-nested-shift-2026-11-30/artifact-NSSum.json" }),
  ("NSTerm",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-nested-shift-2026-11-30/NSTerm.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-nested-shift-2026-11-30/request-NSTerm.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-nested-shift-2026-11-30/artifact-NSTerm.json" })]

/-- Lean's computed outcomes and formal-error channel agree with the Kernel's on every nested-shift row. -/
example : nestedShift.all fun (_, c) => agreed c.model c.request c.artifact := by
  native_decide

/-- Lean's full-validation codes agree with the Kernel's on every nested-shift row. -/
example : nestedShift.all fun (_, c) => (codeRows c).any (·.all fun (_, kernel, lean) => kernel == lean) := by
  native_decide

/-- Lean's computed outcomes and formal-error channel agree with the Kernel's on every row. -/
example : omittedYear.all fun (_, c) => agreed c.model c.request c.artifact := by
  native_decide

/-- Lean's full-validation codes agree with the Kernel's on every row. -/
example : omittedYear.all fun (_, c) => (codeRows c).any (·.all fun (_, kernel, lean) => kernel == lean) := by
  native_decide

/-! The [positions capture](../../../evidence/kernel-31.3.1/captures/fc7d-temporal-positions-2026-12-04/MANIFEST.sha256) reads `ValueAsDate` at
the Date positions the temporal capture left out, and the constructor beside a computed range
([checkpoint](../../../docs/sources/fc1b-computation-table-probes.md#src-fc7d-temporal-positions)). `QTempPos` keeps
`QTemporal`'s probe layout and its fields `A`, `PD`, `PY`, `Ref`, `S`, `E`, `CN`, `CS`, `Dr` and `DrC`, and adds a
Time `Tm`, a DateTime `DTf` and the computed `Am`, `AddMonths` of `PD`'s last day; `Ay`, `AddYears` of `PY`'s first;
`Dm` and `Dy`, the month and year differences from `PD`'s first and last day to `Ref`; `Dt`, `DateTime` of `PD`'s last
day and `Tm`; and `Sa`, `Ref` shifted by `Dm`'s difference. A table whose first alternative requires
`ValueAsDate(PD, FirstDay) != ValueAsDate(PD, LastDay)` holds only for a month-only or year-only value:

| Tables | First alternative | Its answer separates |
|---|---|---|
| `AmF`, `AmL` | a month shift of the first day landing on a first; of the last day landing on February 29 | the shift reads the day its argument names; `AddMonths` clamps a January 31 into a leap February |
| `AyL` | a year shift of the last day landing on February 29 | a non-leap February's last day corrects into the leap year |
| `AyPy` | a year shift of a year-optional value's first day equal to `Ref` | a known year resolves under a year shift |
| `DmF`, `DyL` | month differences of 1 from the first day and 0 from the last; year differences likewise | each difference reads the day its argument names |
| `DmE`, `DyE` | either difference over an unfilled `PD` equal to 0 | an unfilled source's difference reads 0, not UNKNOWN |
| `DtL`, `DtEq` | `DateTime` of the last day after that of the first, then equal to `DTf` | `DateTime` takes the resolved day, not its argument's earliest completion; `DtEq` alone separates nothing, `DTf` being free |
| `CtorEqC`, `CEqCtor`, `CtorNeC` | the constructor equal to `Dr`, on either side, and unequal to `DrC` | the constructor compares with a computed range; that range's rejected or poisoned attempt aborts the scan |
| `CtorEqCNo` | the constructor equal to `DrC` | none alone: it never holds, `DrC` starting a day after `S` |
| `RdAm`, `RdAy`, `RdAyE`, `RdDm`, `RdDyE`, `RdDt`, `RdDtEq`, `RdSa` | the targets read, `Dt` after `DateTime` of the first day, then equal to `DTf` | each operation computes its value, an omitted year nothing and an unfilled source's difference 0 |

Beside it, 19 one-computation models place each read in a precondition or an operation; the 31.3.1 model check
admits every one but the sub-day ones, `AddHours` and `DifferenceInHours` over the resolved day drawing
`MVK_WRONG_DATE_FORMAT_FOR_OP`. -/

private def positionModels : List (String × String) := [
  ("SAhOp", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-positions-2026-12-04/SAhOp.json"),
  ("SAmOp", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-positions-2026-12-04/SAmOp.json"),
  ("SAmPre", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-positions-2026-12-04/SAmPre.json"),
  ("SAmtOp", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-positions-2026-12-04/SAmtOp.json"),
  ("SAyOp", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-positions-2026-12-04/SAyOp.json"),
  ("SAyPre", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-positions-2026-12-04/SAyPre.json"),
  ("SAyPyOp", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-positions-2026-12-04/SAyPyOp.json"),
  ("SCEqCtor", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-positions-2026-12-04/SCEqCtor.json"),
  ("SCtorEqC", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-positions-2026-12-04/SCtorEqC.json"),
  ("SCtorNeC", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-positions-2026-12-04/SCtorNeC.json"),
  ("SDhOp", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-positions-2026-12-04/SDhOp.json"),
  ("SDhPre", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-positions-2026-12-04/SDhPre.json"),
  ("SDmOp", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-positions-2026-12-04/SDmOp.json"),
  ("SDmPre", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-positions-2026-12-04/SDmPre.json"),
  ("SDtLt", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-positions-2026-12-04/SDtLt.json"),
  ("SDtOp", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-positions-2026-12-04/SDtOp.json"),
  ("SDtPre", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-positions-2026-12-04/SDtPre.json"),
  ("SDyOp", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-positions-2026-12-04/SDyOp.json"),
  ("SDyPre", include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-positions-2026-12-04/SDyPre.json")]

/-- Every positions model has the model check's classes. -/
example : (do
    let kernel ← kernelClassesIn (include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-positions-2026-12-04/model-check.json") "QTempPos"
    let lean ← leanClassesOf positionModels
    pure (kernel.length, (kernel.zip lean).all fun ((k, kc), (l, lc)) => k == l && kc == lc)) =
    some (19, true) := by
  native_decide

private def positionTables : List String := ["AmF", "AmL", "AyL", "AyPy", "DmF", "DyL", "DmE", "DyE", "DtL", "CtorEqC", "CEqCtor", "CtorNeC", "CtorEqCNo", "RdAm", "RdAy", "RdAyE", "RdDm", "RdDyE", "RdDt", "RdSa", "DtEq", "RdDtEq"]

private def positions : Capture :=
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-positions-2026-12-04/QTempPos.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-positions-2026-12-04/request-QTempPos.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7d-temporal-positions-2026-12-04/artifact-QTempPos.json" }

/-- `QTempPos` agrees with the Kernel on every row, every target following its scan. Over the captured documents:
`CtorEqCNo`'s first alternative never holds; only a reversed construction, rejected at `Dr` and `DrC`, and `CN`'s
poison at `A` 3 through `DrC` abort. A shift past year 9999 or below the Gregorian floor is not captured. -/
example : (do
    let all ← agreedOutcomes positions.model positions.request positions.artifact
    let answers ← positionTables.mapM (answersOver all ·)
    let follows ← (positionTables.map (followsScanOver all ·)).mapM id
    pure (answers, follows.all id)) == some ([
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, true] true false true,
    answer true [true, true] true false true, answer true [true, true] true false true,
    answer true [false, true] false false true, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, true] true false false], true) := by
  native_decide

/-- Lean's full-validation codes agree with the Kernel's on every positions row. -/
example : (codeRows positions).any (·.all fun (_, kernel, lean) => kernel == lean) := by
  native_decide

end A12Kernel.Dm.ComputationTableDateRangeLocks
