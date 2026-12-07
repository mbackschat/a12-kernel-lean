module

public import A12Kernel.Reference.Dm.ComputationTableControlLocks
public meta import A12Kernel.Reference.Dm.ComputationTableControlLocks

@[expose] public section

/-! # The computation-table controls of pattern conditions, patterned declarations and `FieldValueAsNumber`

The [pattern capture](../../../evidence/kernel-31.3.1/captures/fc7d-table-patterns-2026-11-25/MANIFEST.sha256)
runs the controls that let FC7d's `patterns` request admit `PatternMatched` and `PatternViolated` in a table's
preconditions and `Having` filters, a model declaring a String pattern, and `FieldValueAsNumber` over a String
declared `[0-9]+`. `QPatterns`'s root holds a Number `A` bounded 0 to 9, a String `S` declared `[0-9]+`, a plain
String `T`, and computed fields: `CN`, above `A` 0 the value of `A` plus a division by `[A] - 3`, so poison at `A` 3;
`CP`, `"ab"` where `[CN] >= 0`, so poison at `A` 3; `CE`, `"ab"` above `A` 5 and no value otherwise; `CT`, `T` into
a String declared `[a-c]+`; and `Fv`, `FieldValueAsNumber(S)`. A two-slot repeatable `R` holds a String `RT` and a
Number `RN`. Each table's first alternative is the read under test, its second `[A] >= 0`; each follows the
[control capture](../../../evidence/kernel-31.3.1/captures/q3-controls-2026-11-13)'s probe layout, the row table's
probes declared in `R`. A question asks whether some document has its property, so a table separates an account
only where its first alternative holds on no document under that account:

| Tables | First alternative | Its answer separates |
|---|---|---|
| `PmT`, `PvT` | `T` matching, then violating, `[a-c]+` | either condition holds on a filled value |
| `PmAnch` | `T` violating `[a-c]` and matching `[a-c]+` | a pattern matches the whole value, not a part of it, and the two conditions are not swapped |
| `PmEmpty` | either condition over an unfilled `T` | none alone: it never holds, a nonempty pattern not evaluated on an unfilled operand |
| `PmEp`, `PvEp` | the empty pattern over `T`, then only where `T` is unfilled | an empty authored pattern aborts the scan when reached, whatever its operand holds |
| `PmS`, `PvS` | `S` matching `1[0-9]*`, then violating its own `[0-9]+` | a condition reads a patterned field; the declared pattern bounds the searched values, so the second never holds |
| `PmCP`, `PmCE`, `PmCEv` | `CP` matching `ab`; either condition over `CE` without a value; `CE` matching `ab` | a computed operand's poison aborts, its clean no value is not evaluated, its value is read |
| `RdCT`, `RdCTNo` | `CT` filled, then unfilled beside a filled `T` | a computed value violating its target's pattern is a rejected attempt whose readers abort |
| `FvnT`, `FvnZ`, `FvnE` | `FieldValueAsNumber(S)` equal to 12, to 7 over three characters, to 0 with `S` unfilled | the number a digit string spells, leading zeros dropped, and 0 for an unfilled `S` |
| `RdFv`, `RdFvE` | `Fv` equal to 7, then filled with `S` unfilled | the operation computes that number, and a filled 0 from an unfilled `S` |
| `PmHav` | the `RN` of `R`'s rows whose `RT` matches `a+` summing to 2 of 5 | a `Having` filter's pattern condition selects rows |
| `RowPm` | from `R`'s second row, its own `RT` matching `a+` | the condition reads the evaluating row |

Full validation draws no finding on any row, so Q3 searches every document. Every row agrees with the Kernel's
computed outcomes and formal-error channel on both strategies; each answer is then judged by Lean alone over the
same run of the model, the row table's at `R` and at `R[2]`, Q3's answer for it being either row's. -/

namespace A12Kernel.Dm.ComputationTablePatternLocks

open ComputeCapture ComputationTableControlLocks

private def rootTables : List String :=
  ["PmT", "PvT", "PmAnch", "PmEmpty", "PmEp", "PvEp", "PmS", "PvS", "PmCP", "PmCE", "PmCEv", "RdCT", "RdCTNo",
    "FvnT", "FvnZ", "FvnE", "RdFv", "RdFvE", "PmHav"]

/-- The root tables' answers, then the row table's at `R` and at `R[2]`, and whether every target follows its
scan, from one agreeing run. -/
private def patterns : Option (List Answers × Bool) := do
  let all ← agreedOutcomes
    (include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-patterns-2026-11-25/QPatterns.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-patterns-2026-11-25/request-QPatterns.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-patterns-2026-11-25/artifact-QPatterns.json")
  let root ← rootTables.mapM (answersOver all ·)
  let perRow ← ["R", "R[2]"].mapM fun row => answersOver (rowOutcomes all row "RowPmGuardS") "RowPm"
  let follows ← (rootTables.map (followsScanOver all ·) ++
    (["R", "R[2]"].map fun row => followsScanOver (rowOutcomes all row "RowPmGuardS") "RowPm")).mapM id
  pure (root ++ perRow, follows.all id)

/-- `QPatterns.json` agrees with the Kernel on every row. Derived by hand over the whole searched domain, which this
example does not check, **unverified**: `PmEmpty`'s and `PmCE`'s first alternatives never hold, a nonempty pattern never evaluated without a
value, nor does `PvS`'s, a searched `S` matching its declared pattern, nor `RdCTNo`'s, `CT` filled or rejected
wherever `T` is filled; `PmEp`'s aborts wherever reached, `PvEp`'s wherever `T` is unfilled, `PmCP`'s at `A` 3 and
the readers of `CT` wherever `T` violates `[a-c]+`; `PmCP`'s first alternative holds wherever it does not abort,
so its second is never selected; and `RowPm` holds only at `R[2]`, by its `CurrentRepetition` conjunct. -/
example : patterns == some ([
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [false, true] false false false,
    answer true [false, false] false false true, answer true [false, true] false false true,
    answer true [true, true] true false false, answer true [false, true] false false false,
    answer true [true, false] true false true, answer true [false, true] false false false,
    answer true [true, true] true false false, answer true [true, true] true false true,
    answer true [false, true] false false true, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false false,
    answer true [false, true] false false false, answer true [true, true] true false false],
    true) := by
  native_decide

end A12Kernel.Dm.ComputationTablePatternLocks
