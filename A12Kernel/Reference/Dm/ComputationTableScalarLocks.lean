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
category. `QScalar`'s root holds a Number `A` bounded 0 to 9; a one-place `X` bounded 1 to 9, so only an absent `X`
is below 1; a one-place `G` bounded −9 to −1; a two-place `Y` bounded 1 to 9; Enumerations `NE` (`1`, `12`, `30`)
and `NC` (`a`, `b`, `c`, category `Num` `10`, `20`, `30`); a String `S`; and computed fields: `Src`, poisoned at
`A` 3 by a division by zero; `Nv`, computed only above `A` 9, so never; `EV`, `12` above `A` 5 and nothing
otherwise; `EnP := [S]` into an Enumeration of `1` and `12` under the preamble suppressing its class, so a text
that spells no token is a rejected attempt; and the operation targets `OpUp := RoundUpValue(X, 0)` bounded 0 to 2,
`OpUpE`, `OpDownE` and `OpAccE`, the three roundings of `X` unbounded, `OpAbsE := AbsValue(G)`,
`OpFvn := FieldValueAsNumber(NE)` and `OpFvnC` and `OpFvnCE`, both `FieldValueAsNumber(NC -> Num)`. Each table's
first alternative is the read under test, its second `[A] >= 0`, which every searched document meets, so no table
has a gap; each follows the [control capture](../../../evidence/kernel-31.3.1/captures/q3-controls-2026-11-13)'s
probe layout. A question asks whether some document has its property, so a rounding that holds on more documents
than the account is separated only by a first alternative the account never selects:

| Tables | First alternative | Its answer separates |
|---|---|---|
| `AbsE`, `DownE`, `UpE`, `AccE`, `FvnE`, `FvnCE` | the read of an absent `X`, `NE` or `NC` against 0 or below 1 | an absent source reads 0, not UNKNOWN |
| `AbsN`, `AbsPos` | `AbsValue` of `G` and of `X` above 8.5 | the absolute value, not the signed value or its negation |
| `DownN`, `UpX`, `DownOmit` | a rounding equal to the integer just past `G` or `X` | `FLOOR` and `CEILING` reach it; omitted places are 0 |
| `DownNo`, `UpNo` | a rounding equal to the integer on the far side | never: nearest or truncation would reach it |
| `UpNeg` | `RoundUpValue(G, 0) == -2 And [G] < -2` | `CEILING`, not away from zero, below 0 |
| `AccTie`, `AccTieUp` | `RoundAccountingValue` of −2.5 equal to −3, of 2.5 equal to 3 | a tie rounds away from zero, not to even or toward one infinity |
| `AccNo` | `RoundAccountingValue(G, 0) == -3 And [G] > -2.5` | never: `FLOOR` would reach it |
| `DownDig`, `DownDigNo` | `RoundDownValue(Y, 1)` equal to 2.5 above it, to 2.6 below it | the places are read, and floor at them |
| `FvnN`, `FvnC` | `NE`'s token `12` as a number; `NC`'s category value `20` | a stored token read as its number, a category through its projection |
| `AbsPoi`, `AccPoi`, `FvnPoi` | a field form over `Src`, `FieldValueAsNumber(EnP)` | a poisoned source aborts the scan |
| `AbsNone`, `FvnEv`, `FvnEvE` | a field form over `Nv`; `FieldValueAsNumber(EV)` holding a value or none | a computed operand's clean no value reads as empty, its value as stored |
| `RdUp` | `[OpUp] == 2` | an operation's result is fitted to its target, a rejected attempt poisoning its reader |
| `RdUpE`, `RdDownE`, `RdAccE`, `RdAbsE`, `RdFvnE`, `RdFvnCE` | the target filled and 0 | an absent source computes a filled 0, not nothing |
| `RdFvnC` | `[OpFvnC] == 20` | a category operation reads the projection |

Full validation draws no finding on any row, so Q3 searches every document. Every row agrees with the Kernel's
computed outcomes and formal-error channel on both strategies; each answer is then judged by Lean alone over the
same run of the model. -/

namespace A12Kernel.Dm.ComputationTableScalarLocks

open Lean ComputeCapture ComputationTableControlLocks

private def tables : List String :=
  ["AbsE", "AbsN", "DownN", "UpX", "AccTie", "DownDig", "DownNo", "UpNo", "AccNo", "AccTieUp", "DownDigNo",
    "DownOmit", "UpNeg", "AbsPos", "DownE", "UpE", "AccE", "AbsPoi", "AccPoi", "FvnE", "FvnN", "FvnC", "FvnCE",
    "AbsNone", "FvnEv", "FvnEvE", "FvnPoi", "RdUp", "RdUpE", "RdAbsE", "RdFvnE", "RdFvnC", "RdDownE", "RdAccE",
    "RdFvnCE"]

/-- Every table's answers, and whether every target follows its scan, from one agreeing run. -/
private def scalar : Option (List Answers × Bool) := do
  let all ← agreedOutcomes
    (include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-scalar-2026-11-20/QScalar.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-scalar-2026-11-20/request-QScalar.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-scalar-2026-11-20/artifact-QScalar.json")
  let answers ← tables.mapM (answersOver all ·)
  let follows ← (tables.map (followsScanOver all ·)).mapM id
  pure (answers, follows.all id)

/-- `QScalar.json` agrees with the Kernel on every row. Derived by hand over the whole searched domain, which this
example does not check, **unverified**: `DownNo`'s first alternative never holds, since every `G` below −2 floors to −3 or lower; `UpNo`'s,
since every `X` above 2 rounds up to 3 or more; `AccNo`'s, since every `G` above −2.5, an absent one reading 0, rounds to −2, −1 or 0;
`DownDigNo`'s, since every `Y` below 2.6 floors to 2.5 or less at one place; those of `AbsPoi`, `AccPoi` and `FvnPoi`,
since `Src` reads 0 wherever it is not poisoned and `EnP` holds at most 12. `AbsNone`'s second is never selected,
since `Nv` never holds a value, so its first always holds; `RdUp` aborts above `X` 2, where `OpUp`'s attempt exceeds
its bound; and no other table aborts, since its first alternative reads no field that can be poisoned. -/
example : scalar == some ([
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [false, true] false false false, answer true [false, true] false false false,
    answer true [false, true] false false false, answer true [true, true] true false false,
    answer true [false, true] false false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [false, true] false false true,
    answer true [false, true] false false true, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, false] true false false,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [false, true] false false true, answer true [true, true] true false true,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false false],
    true) := by
  native_decide

end A12Kernel.Dm.ComputationTableScalarLocks
