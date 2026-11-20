module

public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # Separating controls for samples of nested models beyond two plain levels (FC4b `topology`)

The [topology capture](../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/MANIFEST.sha256) holds thirty-four models that widen
[FC4's controls](NestedSampleControlLocks.lean) by the shapes FC4b's `topology` admits: a further repeatable group,
fixed groups, three repetition levels and a repeatable root. Each accepted document turns on one mechanism of
[spec/07 §1.3](../../../spec/07-repetition-and-iteration.md#13-evaluation-domains) or §6.2, every rule an ERROR rule:

| Model | Mechanism | Accepted |
|---|---|---|
| `TOcc` | a sibling inner group `J`'s second row opens the second slot of `[/P/O/I/N] < 1`, iterated over `2 × 3` by occupied prefixes | none: two `J` rows need a second `I` row, which `Most` forbids; an account reading occupancy per group accepts `jTwo` |
| `TOuter` | a sibling outer group `Q`'s second row opens the second outer slot, and its first inner slot | none: two `Q` rows need a second `O` row, which `Most` forbids |
| `TFixDense`, `TFixSparse` | a fixed group between `O` and `I` and one inside `I` add no axis: `2 × 2` is dense, `2 × 3` sparse | none when dense, since every slot, an absent outer row's included, needs a row; `one` and `oneFull` when sparse |
| `TSibDense` | a sibling inner group `J`'s capacity of 3 stays out of the product, so `I` of 2 under `O` of 2 iterates densely | none, as for `TFixDense`: an account taking each depth's largest capacity iterates `2 × 3` sparsely and accepts `one` |
| `T3Bind` | an innermost read of `[/P/A/K]` binds its own outermost row, two levels up, under any middle row | only innermost values equal to their own `A` row's distinct `K` |
| `U3Root`, `U3Outer1`, `U3Outer2`, `U3Middle` | `RepetitionNotUnique(/P/A/B/C/K)` compares the rows below the group that declares it; `K` has one value, two `A` rows are needed, each holding one key, or two in `U3Outer2` and `U3Middle` | none at the root; in `A` one key per `A` row, two being duplicates there; in `B` two keys per `A` row in distinct `B` rows |
| `T3Occ` | over `1 × 2 × 2 × 2`, coordinate 1 at every reset and a further slot only under its own occupied prefix: two `A` rows and exactly three `B` and three `C` rows | the two splits of `B` rows two and one, one `C` row each: an account opening a `B` slot under every `A` row, or iterating densely, needs a fourth |
| `TRootDense`, `TRootSparse` | a repeatable root's capacity joins the product, `2 × 2` dense, `3 × 2` sparse; a second, non-repeatable root `S` needs an `R` instance holding `Q`, and `Cap` allows one `O` row per instance | none when dense, since an instance's second `O` slot needs a row; `one` and `twoInst` when sparse |

Each single-removal model of the seven contradictory ones accepts a listed document, so their rules form
irreducible explanations. Every row agrees with the Kernel on its codes through the Lean document route, both
strategies agreeing. -/

namespace A12Kernel.Dm.TopologySampleControlLocks

open Lean CaptureCodes

private def controls : List (String × Capture) := [
  ("TOcc",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/TOcc.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/request-TOcc.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/artifact-TOcc.json" }),
  ("TOcc-noLow",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/TOcc-noLow.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/request-TOcc-noLow.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/artifact-TOcc-noLow.json" }),
  ("TOcc-noTwo",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/TOcc-noTwo.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/request-TOcc-noTwo.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/artifact-TOcc-noTwo.json" }),
  ("TOcc-noMost",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/TOcc-noMost.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/request-TOcc-noMost.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/artifact-TOcc-noMost.json" }),
  ("TOuter",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/TOuter.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/request-TOuter.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/artifact-TOuter.json" }),
  ("TOuter-noLow",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/TOuter-noLow.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/request-TOuter-noLow.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/artifact-TOuter-noLow.json" }),
  ("TOuter-noTwo",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/TOuter-noTwo.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/request-TOuter-noTwo.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/artifact-TOuter-noTwo.json" }),
  ("TOuter-noMost",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/TOuter-noMost.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/request-TOuter-noMost.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/artifact-TOuter-noMost.json" }),
  ("TFixDense",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/TFixDense.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/request-TFixDense.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/artifact-TFixDense.json" }),
  ("TFixDense-noLow",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/TFixDense-noLow.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/request-TFixDense-noLow.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/artifact-TFixDense-noLow.json" }),
  ("TFixDense-noCap",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/TFixDense-noCap.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/request-TFixDense-noCap.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/artifact-TFixDense-noCap.json" }),
  ("TFixDense-noQFill",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/TFixDense-noQFill.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/request-TFixDense-noQFill.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/artifact-TFixDense-noQFill.json" }),
  ("TFixSparse",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/TFixSparse.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/request-TFixSparse.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/artifact-TFixSparse.json" }),
  ("TSibDense",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/TSibDense.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/request-TSibDense.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/artifact-TSibDense.json" }),
  ("TSibDense-noLow",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/TSibDense-noLow.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/request-TSibDense-noLow.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/artifact-TSibDense-noLow.json" }),
  ("TSibDense-noCap",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/TSibDense-noCap.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/request-TSibDense-noCap.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/artifact-TSibDense-noCap.json" }),
  ("TSibDense-noQFill",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/TSibDense-noQFill.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/request-TSibDense-noQFill.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/artifact-TSibDense-noQFill.json" }),
  ("T3Bind",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/T3Bind.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/request-T3Bind.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/artifact-T3Bind.json" }),
  ("U3Root",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/U3Root.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/request-U3Root.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/artifact-U3Root.json" }),
  ("U3Root-noTwo",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/U3Root-noTwo.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/request-U3Root-noTwo.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/artifact-U3Root-noTwo.json" }),
  ("U3Root-noHave",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/U3Root-noHave.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/request-U3Root-noHave.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/artifact-U3Root-noHave.json" }),
  ("U3Root-noUniq",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/U3Root-noUniq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/request-U3Root-noUniq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/artifact-U3Root-noUniq.json" }),
  ("U3Outer1",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/U3Outer1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/request-U3Outer1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/artifact-U3Outer1.json" }),
  ("U3Outer2",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/U3Outer2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/request-U3Outer2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/artifact-U3Outer2.json" }),
  ("U3Outer2-noTwo",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/U3Outer2-noTwo.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/request-U3Outer2-noTwo.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/artifact-U3Outer2-noTwo.json" }),
  ("U3Outer2-noHave",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/U3Outer2-noHave.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/request-U3Outer2-noHave.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/artifact-U3Outer2-noHave.json" }),
  ("U3Outer2-noUniq",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/U3Outer2-noUniq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/request-U3Outer2-noUniq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/artifact-U3Outer2-noUniq.json" }),
  ("U3Middle",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/U3Middle.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/request-U3Middle.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/artifact-U3Middle.json" }),
  ("T3Occ",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/T3Occ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/request-T3Occ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/artifact-T3Occ.json" }),
  ("TRootDense",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/TRootDense.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/request-TRootDense.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/artifact-TRootDense.json" }),
  ("TRootDense-noNeed",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/TRootDense-noNeed.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/request-TRootDense-noNeed.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/artifact-TRootDense-noNeed.json" }),
  ("TRootDense-noLow",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/TRootDense-noLow.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/request-TRootDense-noLow.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/artifact-TRootDense-noLow.json" }),
  ("TRootDense-noCap",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/TRootDense-noCap.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/request-TRootDense-noCap.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/artifact-TRootDense-noCap.json" }),
  ("TRootSparse",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/TRootSparse.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/request-TRootSparse.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-topology-controls-2026-11-20/artifact-TRootSparse.json" })]

private def allRows : Option (List (String × List (String × List String × List String))) :=
  controls.mapM fun (name, capture) => (codeRows capture).map (name, ·)

/-- Every row of the thirty-four models has the Kernel's codes on the Lean document route. -/
example : (allRows.map fun ms => (ms.map (·.2.length) |>.sum, ms.all (·.2.all fun (_, k, l) => k == l))) =
    some (176, true) := by
  native_decide

/-- The names of each model's accepted rows, those with no message. -/
private def accepted : Option (List (String × List String)) :=
  allRows.map (·.map fun (model, rs) => (model, rs.filterMap fun (name, codes, _) =>
    if codes.isEmpty then some name else none))

/-- Each contradictory model accepts no listed document while each of its single removals accepts one,
and each satisfiable model accepts only documents of its intended shape. -/
example : accepted = some [
    ("TOcc", []),
    ("TOcc-noLow", ["jTwo", "jSplit"]),
    ("TOcc-noTwo", ["jOne"]),
    ("TOcc-noMost", ["iTwo"]),
    ("TOuter", []),
    ("TOuter-noLow", ["qTwo"]),
    ("TOuter-noTwo", ["qOne"]),
    ("TOuter-noMost", ["oTwo"]),
    ("TFixDense", []),
    ("TFixDense-noLow", ["one", "oneFull", "secondOuter", "qOnly"]),
    ("TFixDense-noCap", ["full"]),
    ("TFixDense-noQFill", ["none"]),
    ("TFixSparse", ["one", "oneFull"]),
    ("TSibDense", []),
    ("TSibDense-noLow", ["one", "oneFull", "withJ", "qOnly"]),
    ("TSibDense-noCap", ["full"]),
    ("TSibDense-noQFill", ["none"]),
    ("T3Bind", ["witness", "secondMiddle"]),
    ("U3Root", []),
    ("U3Root-noTwo", ["empty"]),
    ("U3Root-noHave", ["noK"]),
    ("U3Root-noUniq", ["acrossA", "acrossB", "within"]),
    ("U3Outer1", ["acrossA"]),
    ("U3Outer2", []),
    ("U3Outer2-noTwo", ["empty"]),
    ("U3Outer2-noHave", ["acrossA", "noK"]),
    ("U3Outer2-noUniq", ["acrossB", "within"]),
    ("U3Middle", ["acrossB"]),
    ("T3Occ", ["split21", "split12"]),
    ("TRootDense", []),
    ("TRootDense-noNeed", ["none"]),
    ("TRootDense-noLow", ["one", "twoInst", "secondBare"]),
    ("TRootDense-noCap", ["oneFull"]),
    ("TRootSparse", ["one", "twoInst"])] := by
  native_decide

end A12Kernel.Dm.TopologySampleControlLocks
