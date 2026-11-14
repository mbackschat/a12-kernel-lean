module

public import A12Kernel.Reference.Dm.TemporalDomainLocks
public meta import A12Kernel.Reference.Dm.TemporalDomainLocks

@[expose] public section

/-! # Separating controls for samples of nested repeatable models (FC4)

The [nested-control capture](../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/MANIFEST.sha256)
holds seven models over a non-repeatable root `P` with a repeatable `O` of two rows holding a repeatable `I`,
each accepted document turning on one mechanism of two repetition levels, every rule an ERROR rule:

| Model | Mechanism | Accepted |
|---|---|---|
| `NBind` | an inner row's unstarred read of `O/K` binds its own outer row | only inner values equal to their own parent's distinct `K`: an account binding every inner row to the first outer row accepts none |
| `NUniqueRoot`, `NUniqueOuter` | `RepetitionNotUnique(/P/O/I/K)` declared at the root compares every inner row of the document, declared in `O` the rows of one outer row | none at the root, where two outer rows each need an inner `K` of a one-value Enumeration; one inner row per outer row in `O` |
| `NDense`, `NSparse` | an unguarded `[N] < 1` iterates the declared slot product `1 × 2 × 2 = 4` densely, `1 × 2 × 3 = 6` by occupied prefixes | none when dense, since every slot, an absent outer row's included, needs a row while at most two inner rows are allowed; the first outer row's one inner row when sparse |
| `NOcc` | the occupied prefix includes the outer coordinate | three inner rows split two and one over two outer rows: an account opening an inner slot under every outer row once any outer row holds that many rows accepts none |
| `NCount` | `NumberOfFilledGroups(/P/O*/I*)` counts inner rows across outer rows | none: two outer rows of two inner rows each exceed three |

A rule iterating an outer level carries a positive read of that level, `FieldFilled(T)`, since an unguarded
negative condition there is refused `MVK_NEG_CONDITION_IN_ITERATION` and `FieldFilled(/P/O/T) And
FieldNotFilled(F)` is refused at the inner level too; `NDense`'s required root `Q` gives the root content,
without which no inner rule dispatches. Each single-removal model of the four contradictory ones accepts a
listed document, so their rules form irreducible explanations. Every row agrees with the Kernel on its codes
through the Lean document route, both strategies agreeing. -/

namespace A12Kernel.Dm.NestedSampleControlLocks

open Lean TemporalDomainLocks

private def controls : List (String × Capture) := [
  ("NBind",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/NBind.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/request-NBind.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/artifact-NBind.json" }),
  ("NBind-noMatch",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/NBind-noMatch.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/request-NBind-noMatch.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/artifact-NBind-noMatch.json" }),
  ("NBind-noTwo",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/NBind-noTwo.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/request-NBind-noTwo.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/artifact-NBind-noTwo.json" }),
  ("NBind-noHave",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/NBind-noHave.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/request-NBind-noHave.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/artifact-NBind-noHave.json" }),
  ("NBind-noKFill",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/NBind-noKFill.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/request-NBind-noKFill.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/artifact-NBind-noKFill.json" }),
  ("NBind-noKUniq",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/NBind-noKUniq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/request-NBind-noKUniq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/artifact-NBind-noKUniq.json" }),
  ("NUniqueRoot",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/NUniqueRoot.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/request-NUniqueRoot.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/artifact-NUniqueRoot.json" }),
  ("NUniqueOuter",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/NUniqueOuter.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/request-NUniqueOuter.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/artifact-NUniqueOuter.json" }),
  ("NUniqueRoot-noTwo",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/NUniqueRoot-noTwo.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/request-NUniqueRoot-noTwo.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/artifact-NUniqueRoot-noTwo.json" }),
  ("NUniqueRoot-noHave",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/NUniqueRoot-noHave.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/request-NUniqueRoot-noHave.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/artifact-NUniqueRoot-noHave.json" }),
  ("NUniqueRoot-noUniq",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/NUniqueRoot-noUniq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/request-NUniqueRoot-noUniq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/artifact-NUniqueRoot-noUniq.json" }),
  ("NDense",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/NDense.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/request-NDense.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/artifact-NDense.json" }),
  ("NSparse",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/NSparse.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/request-NSparse.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/artifact-NSparse.json" }),
  ("NDense-noLow",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/NDense-noLow.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/request-NDense-noLow.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/artifact-NDense-noLow.json" }),
  ("NDense-noCap",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/NDense-noCap.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/request-NDense-noCap.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/artifact-NDense-noCap.json" }),
  ("NDense-noQFill",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/NDense-noQFill.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/request-NDense-noQFill.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/artifact-NDense-noQFill.json" }),
  ("NOcc",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/NOcc.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/request-NOcc.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/artifact-NOcc.json" }),
  ("NCount",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/NCount.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/request-NCount.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/artifact-NCount.json" }),
  ("NCount-noTwo",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/NCount-noTwo.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/request-NCount-noTwo.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/artifact-NCount-noTwo.json" }),
  ("NCount-noHave2",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/NCount-noHave2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/request-NCount-noHave2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/artifact-NCount-noHave2.json" }),
  ("NCount-noMost",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/NCount-noMost.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/request-NCount-noMost.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4-nested-controls-2026-11-14/artifact-NCount-noMost.json" })]

private def allRows : Option (List (String × List (String × String × List String × List String))) :=
  controls.mapM fun (name, capture) => (rows capture).map (name, ·)

/-- Every row of the 21 models has the Kernel's codes on the Lean document route. -/
example : (allRows.map fun ms => (ms.length, ms.all (·.2.all fun (_, _, k, l) => k == l))) =
    some (21, true) := by
  native_decide

/-- The names of each model's accepted rows, those with no message. -/
private def accepted : Option (List (String × List String)) :=
  allRows.map (·.map fun (model, rs) => (model, rs.filterMap fun (name, _, codes, _) =>
    if codes.isEmpty then some name else none))

/-- Each contradictory model accepts no listed document while each of its single removals accepts one,
and each satisfiable model accepts only documents of its intended shape. -/
example : accepted = some [
    ("NBind", ["witness", "twoInner"]),
    ("NBind-noMatch", ["witness", "swapped", "firstParent", "twoInner"]),
    ("NBind-noTwo", ["witness", "twoInner"]),
    ("NBind-noHave", ["witness", "twoInner"]),
    ("NBind-noKFill", ["witness", "twoInner"]),
    ("NBind-noKUniq", ["witness", "twoInner", "sameK"]),
    ("NUniqueRoot", []),
    ("NUniqueOuter", ["across"]),
    ("NUniqueRoot-noTwo", ["oneOuter"]),
    ("NUniqueRoot-noHave", ["emptyInner", "noInner"]),
    ("NUniqueRoot-noUniq", ["across", "within"]),
    ("NDense", []),
    ("NSparse", ["one"]),
    ("NDense-noLow", ["one", "oneFull", "qOnly", "secondOuter"]),
    ("NDense-noCap", ["full"]),
    ("NDense-noQFill", ["none"]),
    ("NOcc", ["split21", "split12"]),
    ("NCount", []),
    ("NCount-noTwo", ["oneOuter"]),
    ("NCount-noHave2", ["three"]),
    ("NCount-noMost", ["four"])] := by
  native_decide

end A12Kernel.Dm.NestedSampleControlLocks
