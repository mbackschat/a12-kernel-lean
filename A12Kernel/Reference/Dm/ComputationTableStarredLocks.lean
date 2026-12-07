module

public import A12Kernel.Reference.Dm.ComputationTableControlLocks
public meta import A12Kernel.Reference.Dm.ComputationTableControlLocks

@[expose] public section

/-! # The computation-table controls of the starred category and group lists over a starred field

The [starred capture](../../../evidence/kernel-31.3.1/captures/fc7d-table-starred-2026-11-25/MANIFEST.sha256)
runs the controls that let FC7d's `starred` request admit two shapes in a table's preconditions, operations and
computed operands: the starred category `/Probe/R*/G -> Tier` under the value-list conditions and
`FirstFilledValue`, and the group-list pair `NoGroupFilled` and `AtLeastOneGroupFilled` over a starred field,
with a `Having` filter or without. `QStarred`'s root group holds a Number `A`, a String `CatOp` computing
`FirstFilledValue` of the category, and a Number `Fq` computing 1 where the filtered pair's second member
holds. A two-slot repeatable `R` holds an Enumeration `G` over `a`, `b`, `c`, whose category `Tier` maps `a` and `b`
to `High` and `c` to `Low`, and Numbers `X` and `Y` bounded 0 to 9. Each table's first alternative is the read
under test, its second `[A] >= 0`; each follows the
[control capture](../../../evidence/kernel-31.3.1/captures/q3-controls-2026-11-13)'s probe layout, the row
tables' probes declared in `R`. A question asks whether some document has its property, so a table separates an
account only where its first alternative holds on no document under that account:

| Tables | First alternative | Its answer separates |
|---|---|---|
| `CatAlo`, `CatFfv`, `RdCatOp` | some filled row's category `High`; the first filled row's category `High`; `CatOp` equal to `High` | the category, not the raw value, is listed, compared and computed |
| `CatMap` | a `High` row beside no raw `a` | `b` maps to `High`, so a `b` row alone satisfies it |
| `CatNoE` | no filled row's category `High` | the category is listed: a `High` row makes it false |
| `CatLow`, `CatNotAll` | none in `High` beside a filled `G`; some filled row outside `High` | none alone: the value-list quantifiers over the category, holding where their reading says |
| `CatNone`, `NgfNone` | no filled row in `High` with no `G` filled; no selected row's `X` filled with no `Y` filled | the empty-list quantifier holds over no filled row, and `NoGroupFilled` over a filter that selects no row; the pair's members are not swapped |
| `CatNotAllE` | a row outside `High`, none in `Low`, two `X` filled | the category is read and an unfilled `G` is skipped, not counted outside the list; it never holds |
| `CatFfvOrd` | the first filled row's category `Low`, its `X` 1, the `c` rows' `X` summing to 0, both `G` and both `X` filled | the category of the first filled row in row order, not the last, and `b` in `High`; it never holds |
| `CatFfvSkip` | the first filled row's category `High`, its `X` 1, the filled-`G` rows' `X` summing to 0, two `X` filled | an unfilled first row is skipped, the category being that of the first row whose `G` is filled |
| `RdCatOpE` | `CatOp` filled with no `G` filled | the operation yields no value, not a filled empty one, when no `G` is filled; it never holds |
| `NgfF` | no selected row's `X` filled beside an `X` filled | the filter selects rows: an `X` filled outside the selection leaves the pair true |
| `NgfE`, `AlogF`, `RdFq` | no selected row's `X` filled; some selected row's `X` filled; `Fq` equal to 1 | none alone: the pair over the selected rows, and the operation's precondition being its second member |
| `AlogFE` | a selected row's `X` filled with no `X` filled | the pair counts its own field, not any field of the row, and its members are not swapped; it never holds |
| `AlogFU` | a selected row's `X` filled with no `Y` filled | the filter keeps only a row whose `Y` is filled and above 0, and the members are not swapped; it never holds |
| `AlogU` | some row's `X` filled with no `X` filled | the pair without a filter reads its own field, not any field of the row, and its members are not swapped; it never holds |
| `NgfU` | no row's `X` filled beside a `Y` filled | a row holding only a `Y` leaves the unfiltered `NoGroupFilled` over `X` true |
| `RowCat`, `RowAlog` | from `R`'s second row, a starred read over every row with that row's own `G`, then `X`, unfilled | a starred read inside a row table reads every row, not the evaluating one alone; `R`'s first row never holds it |

Full validation draws no finding on any row, so Q3 searches every document. Every row agrees with the Kernel's
computed outcomes and formal-error channel on both strategies; each answer is then judged by Lean alone over the
same run of the model, the row tables' at `R` and at `R[2]`, Q3's answer for each being either row's. -/

namespace A12Kernel.Dm.ComputationTableStarredLocks

open ComputeCapture ComputationTableControlLocks

private def rootTables : List String :=
  ["CatAlo", "CatMap", "CatLow", "CatNoE", "CatNotAll", "CatNotAllE", "CatFfv", "CatFfvOrd", "CatFfvSkip", "RdCatOp",
    "RdCatOpE", "NgfF", "NgfE", "AlogF", "AlogFE", "AlogFU", "RdFq", "CatNone", "NgfNone", "AlogU", "NgfU"]

/-- The root tables' answers, then each row table's at `R` and at `R[2]`, and whether every target follows its
scan, from one agreeing run. -/
private def starred : Option (List Answers × Bool) := do
  let all ← agreedOutcomes
    (include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-starred-2026-11-25/QStarred.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-starred-2026-11-25/request-QStarred.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc7d-table-starred-2026-11-25/artifact-QStarred.json")
  let rowPlaces := ["RowCat", "RowAlog"].flatMap fun t => ["R", "R[2]"].map fun row => (t, row)
  let root ← rootTables.mapM (answersOver all ·)
  let perRow ← rowPlaces.mapM fun (t, row) => answersOver (rowOutcomes all row s!"{t}GuardS") t
  let follows ← (rootTables.map (followsScanOver all ·) ++
    (rowPlaces.map fun (t, row) => followsScanOver (rowOutcomes all row s!"{t}GuardS") t)).mapM id
  pure (root ++ perRow, follows.all id)

/-- `QStarred.json` agrees with the Kernel on every row. Derived by hand over the whole searched domain, which this
example does not check, **unverified**: no first alternative aborts or leaves a gap. `CatNotAllE`'s never holds, a row outside `High` being a
row in `Low`; `CatFfvOrd`'s, the first filled row holding `X` 1 and so being no `c` row, whose `X` sum to 0;
`RdCatOpE`'s, `CatOp` being filled only with a `G` filled; `AlogFE`'s and `AlogFU`'s, a selected row's `X`, or `Y`,
filled while none is; `AlogU`'s, some row's `X` filled while none is. The row tables' first alternatives hold only
at `R[2]`, by their `CurrentRepetition` conjunct, so at `R` they never do. -/
example : starred == some ([
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [false, true] false false false,
    answer true [true, true] true false false, answer true [false, true] false false false,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [false, true] false false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [false, true] false false false, answer true [false, true] false false false,
    answer true [true, true] true false false, answer true [true, true] true false false,
    answer true [true, true] true false false, answer true [false, true] false false false,
    answer true [true, true] true false false,
    answer true [false, true] false false false, answer true [true, true] true false false,
    answer true [false, true] false false false, answer true [true, true] true false false],
    true) := by
  native_decide

/-- The [survivor documents](../../../evidence/kernel-31.3.1/captures/fc7d-starred-survivors-2026-12-01/MANIFEST.sha256)
separate three readings `QStarred`'s answers leave open, each document beside its searched domain: in one `R` row
`X` 0 and `Y` 1, `AlogF` selects its first alternative, a stored 0 counting as filled; in two rows, the first `X` 1
and `Y` 1, the second `Y` 0, `RowAlog` at `R[2]` selects its first, its filter reading each candidate row's `Y`, not
the evaluating row's; in two empty rows `CatNoE` selects its first and `CatNotAll` its second, an unfilled row
reading no value's category in either scan. Lean agrees with the Kernel on every outcome of the three. -/
example : (do
    let all ← agreedOutcomes
      (include_str "../../../evidence/kernel-31.3.1/captures/fc7d-starred-survivors-2026-12-01/QStarred.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc7d-starred-survivors-2026-12-01/request-QStarred.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc7d-starred-survivors-2026-12-01/artifact-QStarred.json")
    let (zero, candidate, missing) ← match all with
      | [zero, candidate, missing] => some (zero, candidate, missing)
      | _ => none
    [← answersOver [zero] "AlogF", ← answersOver (rowOutcomes [candidate] "R[2]" "RowAlogGuardS") "RowAlog",
      ← answersOver [missing] "CatNoE", ← answersOver [missing] "CatNotAll"].map (·.selected)) =
    some [[true, false], [true, false], [true, false], [false, true]] := by
  native_decide

end A12Kernel.Dm.ComputationTableStarredLocks
