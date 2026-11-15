module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.ComputationTableControlLocks
public meta import A12Kernel.Reference.Dm.ComputationTableControlLocks

@[expose] public section

/-! # The computation-table controls across row scopes

The [row-scope capture](../../../evidence/kernel-31.3.1/captures/fc1b-table-rows-2026-11-15/MANIFEST.sha256)
runs FC1b's `rows` controls. `QRows` holds a root Number `A`, a two-slot repeatable `R` whose rows hold a
Number `X` and the computed `C := [X] + [../A]`, bounded to 9 so that a larger sum is a rejected attempt, and a
two-slot repeatable `R2` of a Number `Y`. Each table follows the
[control capture](../../../evidence/kernel-31.3.1/captures/q3-controls-2026-11-13)'s probe layout, a Number
target computing its alternative's number:

| Table | Target, declared in | Alternatives | What it separates |
|---|---|---|---|
| `RootAgg` | the root, the root | `Sum(R*/C)` above 9 or not | a star over computed rows: every row counts, and a rejected `C` in any row aborts |
| `RowStar` | `R`, `R` | the same sum, from `R`'s rows | a same-group star read per row spans every row |
| `RowOther` | `R`, `R` | `Sum(../R2*/Y)` above 9 or not | a star over another repeatable group, every `R2` row counting |
| `CRead` | `R`, `R` | `[C]` above 5 or not | a row's own rejected `C` aborts that row |
| `RootDecl` | `R`, the root | `[R/X]` above 4 or not | a declaration above its target's rows still runs per row |
| `FixedInRow` | the root, `R` | `Sum(../R*/X)` above 9 or not | a declaration in `R`'s rows for a fixed target runs once |

Each threshold above 9 needs two rows, a row's `C`, `X` or `Y` being at most 9, so a star reading only one row
selects no first alternative. The guard and alternative probes of `RootDecl` and `FixedInRow` are declared where
their source is, their status probes beside their fields. Full validation draws no finding on any row, so Q3 searches every document. Every row agrees with the Kernel's
computed outcomes and formal-error channel on both strategies; each answer is then judged by Lean alone over
the same run of the model. -/

namespace A12Kernel.Dm.ComputationTableRowLocks

open Lean ComputeCapture ComputationTableControlLocks

/-- The root tables' answers, then each row table's at `R` and at `R[2]`, and whether every target follows its
scan, from one agreeing run. -/
private def rows : Option (List Answers × Bool) := do
  let all ← agreedOutcomes
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-rows-2026-11-15/QRows.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-rows-2026-11-15/request-QRows.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-rows-2026-11-15/artifact-QRows.json")
  let rowTables := ["RowStar", "RowOther", "CRead", "RootDecl"]
  let root ← ["RootAgg", "FixedInRow"].mapM (answersOver all ·)
  let perRow ← ["R", "R[2]"].mapM fun row => rowTables.mapM (answersOver (rowOutcomes all row "CReadGuardS") ·)
  let follows ← (["RootAgg", "FixedInRow"].map (followsScanOver all ·) ++
    (["R", "R[2]"].flatMap fun row => rowTables.map (followsScanOver (rowOutcomes all row "CReadGuardS") ·))).mapM id
  pure (root ++ perRow.flatten, follows.all id)

/-- `QRows.json` agrees with the Kernel on every row; each star selects its first alternative only through two
rows; `RootAgg`, `RowStar` and `CRead` abort at a rejected `C`, `RowOther` and the cross-scope declarations
never; and both rows of `R` answer alike. -/
example : rows == some ([
    answer true [true, true] false false true, answer true [true, true] false false false] ++
    (List.replicate 2 [
      answer true [true, true] false false true, answer true [true, true] false false false,
      answer true [true, true] false false true, answer true [true, true] false false false]).flatten,
    true) := by
  native_decide

end A12Kernel.Dm.ComputationTableRowLocks
