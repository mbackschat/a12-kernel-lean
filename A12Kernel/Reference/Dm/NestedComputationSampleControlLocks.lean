module

public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # Separating controls for computations in a nested model (FC4b `computations`)

Full validation runs no computation: each acts as the rule it generates
([spec/09 §6](../../../spec/09-computations.md#6-the-implicit-validation-rule-precisely)), firing when its
computed field is filled and disagrees with the operation's value. The
[computation capture](../../../evidence/kernel-31.3.1/captures/fc4b-computation-controls-2026-11-20/MANIFEST.sha256) holds eleven models over a non-repeatable root `P` holding a
repeatable `O` of two rows that holds a repeatable `I` of two, every rule an ERROR rule, the generated rule's
code the computation's name:

| Model | Mechanism | Accepted |
|---|---|---|
| `NCBind` | `CComp` computes the inner `C` as `[/P/O/K]`, reading its own `O` row's `K`; `Match` asks `C` equal the inner `X`, which only holds 1, `KUniq` distinct `K`s, `HaveC` a filled `C` under each `O` row with `T`, `Two` two such rows | none; an account reading the first `O` row's `K` accepts `firstK` |
| `NCSum` | `SComp` computes the outer `S` as `Sum(/P/O/I*/N)` over its own `O` row's inner rows; `Eq3` asks `S` 3 at each `O` row with `T`, `Two` two such rows, `Total` a document sum of at most 5 | none; an account summing the whole document accepts `split` |

Each single-removal model, the computation's included, accepts a listed document, so each model's members
form an irreducible explanation with the computation among them. Every row agrees with the Kernel on its
codes through the Lean document route, both strategies agreeing. -/

namespace A12Kernel.Dm.NestedComputationSampleControlLocks

open Lean CaptureCodes

private def controls : List (String × Capture) := [
  ("NCBind",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-computation-controls-2026-11-20/NCBind.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-computation-controls-2026-11-20/request-NCBind.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-computation-controls-2026-11-20/artifact-NCBind.json" }),
  ("NCBind-noCComp",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-computation-controls-2026-11-20/NCBind-noCComp.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-computation-controls-2026-11-20/request-NCBind-noCComp.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-computation-controls-2026-11-20/artifact-NCBind-noCComp.json" }),
  ("NCBind-noMatch",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-computation-controls-2026-11-20/NCBind-noMatch.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-computation-controls-2026-11-20/request-NCBind-noMatch.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-computation-controls-2026-11-20/artifact-NCBind-noMatch.json" }),
  ("NCBind-noHaveC",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-computation-controls-2026-11-20/NCBind-noHaveC.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-computation-controls-2026-11-20/request-NCBind-noHaveC.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-computation-controls-2026-11-20/artifact-NCBind-noHaveC.json" }),
  ("NCBind-noTwo",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-computation-controls-2026-11-20/NCBind-noTwo.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-computation-controls-2026-11-20/request-NCBind-noTwo.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-computation-controls-2026-11-20/artifact-NCBind-noTwo.json" }),
  ("NCBind-noKUniq",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-computation-controls-2026-11-20/NCBind-noKUniq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-computation-controls-2026-11-20/request-NCBind-noKUniq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-computation-controls-2026-11-20/artifact-NCBind-noKUniq.json" }),
  ("NCSum",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-computation-controls-2026-11-20/NCSum.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-computation-controls-2026-11-20/request-NCSum.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-computation-controls-2026-11-20/artifact-NCSum.json" }),
  ("NCSum-noSComp",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-computation-controls-2026-11-20/NCSum-noSComp.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-computation-controls-2026-11-20/request-NCSum-noSComp.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-computation-controls-2026-11-20/artifact-NCSum-noSComp.json" }),
  ("NCSum-noEq3",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-computation-controls-2026-11-20/NCSum-noEq3.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-computation-controls-2026-11-20/request-NCSum-noEq3.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-computation-controls-2026-11-20/artifact-NCSum-noEq3.json" }),
  ("NCSum-noTwo",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-computation-controls-2026-11-20/NCSum-noTwo.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-computation-controls-2026-11-20/request-NCSum-noTwo.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-computation-controls-2026-11-20/artifact-NCSum-noTwo.json" }),
  ("NCSum-noTotal",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-computation-controls-2026-11-20/NCSum-noTotal.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-computation-controls-2026-11-20/request-NCSum-noTotal.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-computation-controls-2026-11-20/artifact-NCSum-noTotal.json" })]

private def allRows : Option (List (String × List (String × List String × List String))) :=
  controls.mapM fun (name, capture) => (codeRows capture).map (name, ·)

/-- Every row of the eleven models has the Kernel's codes on the Lean document route. -/
example : (allRows.map fun ms => (ms.map (·.2.length) |>.sum, ms.all (·.2.all fun (_, k, l) => k == l))) =
    some (67, true) := by
  native_decide

/-- The names of each model's accepted rows, those with no message. -/
private def accepted : Option (List (String × List String)) :=
  allRows.map (·.map fun (model, rs) => (model, rs.filterMap fun (name, codes, _) =>
    if codes.isEmpty then some name else none))

/-- Each contradictory model accepts no listed document while each of its single removals accepts one. -/
example : accepted = some [
    ("NCBind", []),
    ("NCBind-noCComp", ["firstK", "noK"]),
    ("NCBind-noMatch", ["ownK"]),
    ("NCBind-noHaveC", ["noI"]),
    ("NCBind-noTwo", ["oneO"]),
    ("NCBind-noKUniq", ["sameK"]),
    ("NCSum", []),
    ("NCSum-noSComp", ["split", "sNoRows"]),
    ("NCSum-noEq3", ["sUnfilled"]),
    ("NCSum-noTwo", ["oneO"]),
    ("NCSum-noTotal", ["each3"])] := by
  native_decide

end A12Kernel.Dm.NestedComputationSampleControlLocks
