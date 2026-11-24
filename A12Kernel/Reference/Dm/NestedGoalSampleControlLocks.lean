module

public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # Separating controls for fillability goals over a nested model (FC4b `goals`)

A goal model is the model plus one ERROR goal rule in the root, firing when no accepted document holds content
in the entity, its count starred at every repeatable level as
[FC11's goals](../../../docs/MODEL-ANALYSIS-CONTRACT.md#fc11-fillability-entities) state. The
[goal capture](../../../evidence/kernel-31.3.1/captures/fc4b-goal-controls-2026-11-20/MANIFEST.sha256) holds seven models:

| Model | Mechanism | Accepted |
|---|---|---|
| `NGTwo` | below a non-repeatable `P`, a repeatable `O` of two rows holds `T` and a repeatable `I` of two holding `E` and `V`: `TSecond` and `ISecond` admit `T` and an `I` row only in `O[2]`, `ENeedT` asks `E`'s own `O` row to hold `T`, `NoV` forbids `V` | `eSecond`, `E` under `O[2]`, and `empty` |
| `NGTwo-gE` | goal `NumberOfFilledFields(/P/O*/I*/E) == 0` | `eSecond` only |
| `NGTwo-gI` | goal `NumberOfFilledGroups(/P/O*/I*) == 0` | `eSecond` only |
| `NGTwo-gV` | goal `NumberOfFilledFields(/P/O*/I*/V) == 0` | none, `NoV` the explanation's member, its removal accepting `vSecond` |
| `NGThree-gE` | three levels `O`, `I` and `J` of two rows each, `E` in `J` admitted by `EDeep` only below `O[2]/I[2]`, goal `NumberOfFilledFields(/P/O*/I*/J*/E) == 0` | `deep` only; its removal of `EDeep` accepts `firstI` and `firstO` too |

Every row agrees with the Kernel on its codes through the Lean document route, both strategies agreeing. -/

namespace A12Kernel.Dm.NestedGoalSampleControlLocks

open Lean CaptureCodes

private def controls : List (String × Capture) := [
  ("NGTwo",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-goal-controls-2026-11-20/NGTwo.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-goal-controls-2026-11-20/request-NGTwo.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-goal-controls-2026-11-20/artifact-NGTwo.json" }),
  ("NGTwo-gE",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-goal-controls-2026-11-20/NGTwo-gE.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-goal-controls-2026-11-20/request-NGTwo-gE.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-goal-controls-2026-11-20/artifact-NGTwo-gE.json" }),
  ("NGTwo-gI",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-goal-controls-2026-11-20/NGTwo-gI.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-goal-controls-2026-11-20/request-NGTwo-gI.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-goal-controls-2026-11-20/artifact-NGTwo-gI.json" }),
  ("NGTwo-gV",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-goal-controls-2026-11-20/NGTwo-gV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-goal-controls-2026-11-20/request-NGTwo-gV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-goal-controls-2026-11-20/artifact-NGTwo-gV.json" }),
  ("NGTwo-gV-noNoV",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-goal-controls-2026-11-20/NGTwo-gV-noNoV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-goal-controls-2026-11-20/request-NGTwo-gV-noNoV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-goal-controls-2026-11-20/artifact-NGTwo-gV-noNoV.json" }),
  ("NGThree-gE",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-goal-controls-2026-11-20/NGThree-gE.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-goal-controls-2026-11-20/request-NGThree-gE.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-goal-controls-2026-11-20/artifact-NGThree-gE.json" }),
  ("NGThree-gE-noEDeep",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-goal-controls-2026-11-20/NGThree-gE-noEDeep.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-goal-controls-2026-11-20/request-NGThree-gE-noEDeep.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-goal-controls-2026-11-20/artifact-NGThree-gE-noEDeep.json" })]

private def allRows : Option (List (String × List (String × List String × List String))) :=
  controls.mapM fun (name, capture) => (codeRows capture).map (name, ·)

/-- Every row of the seven models has the Kernel's codes on the Lean document route. -/
example : (allRows.map fun ms => (ms.map (·.2.length) |>.sum, ms.all (·.2.all fun (_, k, l) => k == l))) =
    some (38, true) := by
  native_decide

/-- The names of each model's accepted rows, those with no message. -/
private def accepted : Option (List (String × List String)) :=
  allRows.map (·.map fun (model, rs) => (model, rs.filterMap fun (name, codes, _) =>
    if codes.isEmpty then some name else none))

/-- Each goal model accepts only documents filling its entity where the model admits it. -/
example : accepted = some [
    ("NGTwo", ["eSecond", "empty"]),
    ("NGTwo-gE", ["eSecond"]),
    ("NGTwo-gI", ["eSecond"]),
    ("NGTwo-gV", []),
    ("NGTwo-gV-noNoV", ["vSecond"]),
    ("NGThree-gE", ["deep"]),
    ("NGThree-gE-noEDeep", ["deep", "firstI", "firstO"])] := by
  native_decide

end A12Kernel.Dm.NestedGoalSampleControlLocks
