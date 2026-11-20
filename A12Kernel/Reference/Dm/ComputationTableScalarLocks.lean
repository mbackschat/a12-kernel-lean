module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.ComputationTableControlLocks
public meta import A12Kernel.Reference.Dm.ComputationTableControlLocks

@[expose] public section

/-! # The computation-table controls of the field forms and `FieldValueAsNumber`

The [scalar capture](../../../evidence/kernel-31.3.1/captures/fc7d-table-scalar-2026-11-20/MANIFEST.sha256) runs the
controls that let FC7d's `scalar` request admit, in a table's preconditions and operations, the field forms
`AbsValue`, `RoundDownValue`, `RoundUpValue` and `RoundAccountingValue` and `FieldValueAsNumber`, stored or by
category. `QScalar`'s root holds a Number `A` bounded 0 to 9; a one-place `X` bounded 1 to 9, so only an empty `X`
is below 1; a one-place `G` bounded −9 to −1; a two-place `Y` bounded 1 to 9; Enumerations `NE` (`1`, `12`, `30`)
and `NC` (`a`, `b`, `c`, category `Num` `10`, `20`, `30`); a String `S`; and computed fields: `Src`, poisoned at
`A` 3 by a division by zero; `Nv`, computed only above `A` 9, so never; `EV`, `12` above `A` 5 and nothing
otherwise; `EnP := [S]` into an Enumeration of `1` and `12` under the preamble suppressing its class, so a text
that spells no token is a rejected attempt; and the operation targets `OpUp := RoundUpValue(X, 0)` bounded 0 to 2,
`OpUpE` the same unbounded, `OpAbsE := AbsValue(G)`, `OpFvn := FieldValueAsNumber(NE)` and
`OpFvnC := FieldValueAsNumber(NC -> Num)`. Each table's first alternative is the read under test, its second
`[A] >= 0`, which every searched document meets, so no table has a gap; each follows the
[control capture](../../../evidence/kernel-31.3.1/captures/q3-controls-2026-11-13)'s probe layout:

| Tables | First alternative | What its selection or abort separates |
|---|---|---|
| `AbsE`, `FvnE`, `FvnCE` | the read of an empty `X`, `NE` or `NC` against 0 | an empty source reads 0, not UNKNOWN |
| `AbsN` | `AbsValue(G) > 8.5` | the absolute value, not the stored negative |
| `DownN`, `UpX` | a rounding to 0 places just past an integer | `FLOOR` and `CEILING`, not truncation or nearest |
| `AccTie` | `RoundAccountingValue(G, 0) == -3` at `G` −2.5 only | a tie rounds away from zero |
| `DownDig` | `RoundDownValue(Y, 1) == 2.5 And [Y] > 2.5` | the `DecimalPlaces` argument is read |
| `FvnN`, `FvnC` | `NE`'s token `12` as a number; `NC`'s category value `20` | a stored token read as its number, a category read through its projection, not the stored token |
| `AbsPoi`, `AccPoi`, `FvnPoi` | a field form over `Src`, `FieldValueAsNumber(EnP)` | a poisoned source aborts the scan |
| `AbsNone`, `FvnEv`, `FvnEvE` | a field form over `Nv`; `FieldValueAsNumber(EV)` holding a value or none | a computed operand's clean no value reads as empty, its value as stored |
| `RdUp` | `[OpUp] == 2` | a field-form operation's result is fitted to its target, a rejected attempt poisoning its reader |
| `RdUpE`, `RdAbsE`, `RdFvnE` | the target filled and 0 | an empty source computes a filled 0, not nothing |
| `RdFvnC` | `[OpFvnC] == 20` | a category operation reads the projection |

Full validation draws no finding on any row, so Q3 searches every document. Every row agrees with the Kernel's
computed outcomes and formal-error channel on both strategies; each answer is then judged by Lean alone over the
same run of the model. -/

namespace A12Kernel.Dm.ComputationTableScalarLocks

open Lean ComputeCapture ComputationTableControlLocks

private def tables : List String :=
  ["AbsE", "AbsN", "DownN", "UpX", "AccTie", "DownDig", "AbsPoi", "AccPoi", "FvnE", "FvnN", "FvnC", "FvnCE",
    "AbsNone", "FvnEv", "FvnEvE", "FvnPoi", "RdUp", "RdUpE", "RdAbsE", "RdFvnE", "RdFvnC"]

/-- Every table's answers, and whether every target follows its scan, from one agreeing run. -/
private def scalar : Option (List Answers × Bool) := do
  let all ← agreedOutcomes
    (include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-scalar-2026-11-20/QScalar.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-scalar-2026-11-20/request-QScalar.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-scalar-2026-11-20/artifact-QScalar.json")
  let answers ← tables.mapM (answersOver all ·)
  let follows ← (tables.map (followsScanOver all ·)).mapM id
  pure (answers, follows.all id)

/-- `QScalar.json` agrees with the Kernel on every row. The first alternatives of `AbsPoi`, `AccPoi` and `FvnPoi`
are never selected, since `Src` reads 0 wherever it is not poisoned and `EnP` holds at most 12; `AbsNone`'s second
is never selected, since `Nv` never holds a value, so its first always does; `RdUp` aborts above `X` 2, where
`OpUp`'s attempt exceeds its bound; and no other table aborts, since its first alternative reads no field that can
be poisoned. -/
example : scalar == some ([
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [false, true] false false true, answer true [false, true] false false true,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, false] true false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [false, true] false false true,
    answer true [true, true] true false true, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false false],
    true) := by
  native_decide

end A12Kernel.Dm.ComputationTableScalarLocks
