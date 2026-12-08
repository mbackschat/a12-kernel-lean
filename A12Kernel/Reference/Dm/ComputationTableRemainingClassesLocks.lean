module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.ComputationTableControlLocks
public meta import A12Kernel.Reference.Dm.ComputationTableControlLocks
public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # The computation-table controls of Q3's remaining completeness classes

The [capture](../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/MANIFEST.sha256) runs the
[control capture](../../../evidence/kernel-31.3.1/captures/q3-controls-2026-11-13)'s probe layout under UTC over
the classes Q3 still refuses after its [completeness controls](ComputationTableCompletenessLocks.lean), each table
alone in what it refuses. Each table `X` computes `XT`:

| Model | Table | Alternatives | What it separates |
|---|---|---|---|
| `QYlCtl`, `QYlBig`, `QYlM1`, `QYlFar` | `Dmf` | `FieldNotFilled(DM)`, `DayFromDate(DM) > 5`, behind `[A] > 0` | an `MM-dd` Date beside the Base Year 2000, 10000, −1 and 1000000000 |
| the same | `Dmt` | `[A] > 5` → `"13.07."`, `[A] > 0` → `[DM]`, into an `MM-dd` target | a day-and-month target |
| the same | `Dot` | `DayFromDate(Dot) > 5`, `FieldFilled(Rg)` | a `dd.MM.` Date and an `MM-dd` DateRange |
| `QYlCtl`, `QYlBig` | `Mon` | `MonthFromDate(Month) > 5`, `[A] > 5` | an `MM` Date, which Q2 admits under these Base Years alone |
| `QStarYl` | `Mx`, `Ff`, `Nd` | `MaxValue`, `MinValue` and `FirstFilledValue` of an `MM` star into an `MM` target; `NumberOfDifferentValues` of it, `MaxValue(G*/M) > [Month]` | a row-ranging star over a yearless Date |
| `QTwoLevel` | `Sot`, `Nf` | `SumOfTerms(L*/S*, [L/S/X])`, `Sum(L*/S*/X)`; `NumberOfFilledFields(L*/S*/X) > 1`, `AtLeastOneFieldFilled(L*/S*/X)` | a star spanning two repeatable levels |
| `QOtherRoot` | `Tdg/Grp`, `Tdg/Any` | `GroupFilled(/Probe)`, `AtLeastOneGroupFilled(/Probe)`, then `[/Probe/A] > 5` | another root's read of a root holding a repeatable group |
| `QGrSplitX`, `QGrPassA`, `QGrKahnA`, `QGrCyC`, `QGrBcyC`, `QGrFlatC` | `Tdg/X`, `Tdg/A`, `Tdg/C` | the original table, copied into the new root `Tdg` | a group read's replay, dropping the target and every omitted field the Kernel's order runs after it |
| `QGrCyE`, `QGrBcyE` | `Dst/E`, `Dst/E5` | the original tables, probed in place | a table reading the self-group reader by name or through its group |

The `QGr` models are `QSplit`, `QOrderPass`, `QOrderKahn`, `QSelfCY`, `QSelfBCY` and `QSelfFlat` of the
[containing](../../../evidence/kernel-31.3.1/captures/fc1b-table-containing-2026-11-17) and
[self-group](../../../evidence/kernel-31.3.1/captures/fc1b-table-self-group-2026-11-17) captures over the same
documents, each copy holding its original target's value on every document. Under 10000, −1 and 1000000000 every
filled day-and-month Date and range draws a format finding, so no searched document holds one. The documents Q3
searches are those full validation leaves without a finding; every row agrees with the Kernel's computed outcomes
and formal-error channel on both strategies, and with its validation codes, and each answer is then judged by Lean
alone over the same run. -/

namespace A12Kernel.Dm.ComputationTableRemainingClassesLocks

open Lean SampleAcceptanceCapture ComputeCapture ComputationTableControlLocks

private def capture (name : String) (model request artifact : String) : String × CaptureCodes.Capture :=
  (name, ({ model, request, artifact } : CaptureCodes.Capture))

private def captures : List (String × CaptureCodes.Capture) := [
  capture "QYlCtl"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/QYlCtl.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/request-QYlCtl.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/artifact-QYlCtl.json"),
  capture "QYlBig"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/QYlBig.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/request-QYlBig.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/artifact-QYlBig.json"),
  capture "QYlM1"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/QYlM1.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/request-QYlM1.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/artifact-QYlM1.json"),
  capture "QYlFar"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/QYlFar.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/request-QYlFar.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/artifact-QYlFar.json"),
  capture "QStarYl"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/QStarYl.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/request-QStarYl.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/artifact-QStarYl.json"),
  capture "QTwoLevel"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/QTwoLevel.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/request-QTwoLevel.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/artifact-QTwoLevel.json"),
  capture "QOtherRoot"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/QOtherRoot.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/request-QOtherRoot.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/artifact-QOtherRoot.json"),
  capture "QGrSplitX"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/QGrSplitX.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/request-QGrSplitX.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/artifact-QGrSplitX.json"),
  capture "QGrPassA"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/QGrPassA.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/request-QGrPassA.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/artifact-QGrPassA.json"),
  capture "QGrKahnA"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/QGrKahnA.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/request-QGrKahnA.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/artifact-QGrKahnA.json"),
  capture "QGrCyC"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/QGrCyC.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/request-QGrCyC.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/artifact-QGrCyC.json"),
  capture "QGrBcyC"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/QGrBcyC.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/request-QGrBcyC.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/artifact-QGrBcyC.json"),
  capture "QGrFlatC"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/QGrFlatC.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/request-QGrFlatC.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/artifact-QGrFlatC.json"),
  capture "QGrCyE"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/QGrCyE.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/request-QGrCyE.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/artifact-QGrCyE.json"),
  capture "QGrBcyE"
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/QGrBcyE.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/request-QGrBcyE.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/q3-m2b-2026-12-08/artifact-QGrBcyE.json")]

private def runs : Option (List (String × CaptureCodes.Run)) :=
  captures.mapM fun (name, c) => do pure (name, ← CaptureCodes.run c)

/-- The outcomes with the root group `root` read as `Probe`, where the judged probes live. -/
private def underRoot (root : String) (all : List (List ComputedOutcome)) : List (List ComputedOutcome) :=
  all.map (·.map fun o =>
    if o.pointer.startsWith s!"{root}/" then { o with pointer := "Probe/" ++ (o.pointer.drop (root.length + 1)).toString }
    else o)

private def answers (r : CaptureCodes.Run) (root : String) (tables : List (String × Nat)) : Option (List Answers) :=
  tables.mapM fun (t, n) => answersOver (underRoot root r.searched) t n

/-- Every row's validation codes agree with the Kernel's, and no compute call fails as a whole. -/
example : runs.map (·.map fun (name, r) => (name, r.codesAgree, r.raised)) == some [
    ("QYlCtl", true, []), ("QYlBig", true, []), ("QYlM1", true, []), ("QYlFar", true, []), ("QStarYl", true, []),
    ("QTwoLevel", true, []), ("QOtherRoot", true, []), ("QGrSplitX", true, []), ("QGrPassA", true, []),
    ("QGrKahnA", true, []), ("QGrCyC", true, []), ("QGrBcyC", true, []), ("QGrFlatC", true, []),
    ("QGrCyE", true, []), ("QGrBcyE", true, [])] := by
  native_decide

private def shape (guarded : Bool) (selected : List Bool) (overlap gap aborts : Bool) : Answers :=
  { guarded, selected, overlap, gap, aborts }

/-- Each group-read copy holds its original target's value on every document, read from the original capture's
outcomes: the replay reads the group as the target read it. -/
private def copyHolds (r : CaptureCodes.Run) (original : List (Option String)) (copy : String) : Bool :=
  r.searched.map (fun os => (os.find? (·.pointer == copy)).map (·.outcome)) == original

example : (do
    let rs ← runs
    let r (name : String) := rs.lookup name
    pure [copyHolds (← r "QGrSplitX") [some "value 2", some "value 2", some "value 1"] "Tdg/XCopy",
      copyHolds (← r "QGrPassA") [none, none, some "value 1"] "Tdg/ACopy",
      copyHolds (← r "QGrKahnA") [some "value 2", some "value 2", some "value 2"] "Tdg/ACopy",
      copyHolds (← r "QGrCyC") [none, none, none, some "value 1", none] "Tdg/CCopy",
      copyHolds (← r "QGrBcyC") (List.replicate 5 (some "value 1")) "Tdg/CCopy",
      copyHolds (← r "QGrFlatC") [none, none, none, some "value 1", none] "Tdg/CCopy"]) == some (List.replicate 6 true) := by
  native_decide

/-- The answers over the searched documents. Beside a Base Year outside 1 to 9999 an `MM-dd` Date is empty in
every searched document, so `FieldNotFilled(DM)` selects whenever guarded and the `dd.MM.` and range reads never
hold, while an `MM` Date under 10000 reads its month. A star over an `MM` Date, a star spanning two levels and
another root's read answer as their year-bearing, one-level and same-root neighbours do. These expected answers
are derived by hand over each table's whole searched domain, which is **unverified**: Lean judges only the
captured rows, which hold a witness of each answer's class; `QYlCtl` couples `Dot` with `Rg` and holds no day
of 5 or less, so its `Dmf` and `Dot` answers are the captured rows' alone. -/
example : (do
    let rs ← runs
    rs.mapM fun (name, r) => do pure (name, ← match name with
      | "QYlCtl" | "QYlBig" => answers r "Probe" [("Dmf", 2), ("Dmt", 2), ("Dot", 2), ("Mon", 2)]
      | "QYlM1" | "QYlFar" => answers r "Probe" [("Dmf", 2), ("Dmt", 2), ("Dot", 2)]
      | "QStarYl" => answers r "Probe" [("Mx", 2), ("Ff", 1), ("Nd", 2)]
      | "QTwoLevel" => answers r "Probe" [("Sot", 2), ("Nf", 2)]
      | "QOtherRoot" => answers r "Tdg" [("Grp", 2), ("Any", 2)]
      | "QGrSplitX" => answers r "Tdg" [("X", 2)]
      | "QGrPassA" | "QGrKahnA" => answers r "Tdg" [("A", 1)]
      | "QGrCyE" | "QGrBcyE" => answers r "Dst" [("E", 2), ("E5", 2)]
      | _ => answers r "Tdg" [("C", 1)])) == some [
    ("QYlCtl", [shape true [true, true] false false false, shape true [true, true] true true false,
      shape true [true, false] true true false, shape true [true, true] true true false]),
    ("QYlBig", [shape true [true, false] false false false, shape true [true, true] true true false,
      shape true [false, false] false true false, shape true [true, true] true true false]),
    ("QYlM1", [shape true [true, false] false false false, shape true [true, true] true true false,
      shape true [false, false] false true false]),
    ("QYlFar", [shape true [true, false] false false false, shape true [true, true] true true false,
      shape true [false, false] false true false]),
    ("QStarYl", [shape true [true, true] true true false, shape true [true] false true false,
      shape true [true, true] true true false]),
    ("QTwoLevel", [shape true [true, true] true true false, shape true [true, true] true true false]),
    ("QOtherRoot", [shape true [true, false] true true false, shape true [true, false] true true false]),
    ("QGrSplitX", [shape true [true, true] true false false]),
    ("QGrPassA", [shape true [true] false true false]),
    ("QGrKahnA", [shape true [true] false false false]),
    ("QGrCyC", [shape true [true] false true false]),
    ("QGrBcyC", [shape true [true] false false false]),
    ("QGrFlatC", [shape true [true] false true false]),
    ("QGrCyE", [shape true [true, true] true false false, shape true [true, true] true false false]),
    ("QGrBcyE", [shape true [true, false] true false false, shape true [true, false] true false false])] := by
  native_decide

end A12Kernel.Dm.ComputationTableRemainingClassesLocks
