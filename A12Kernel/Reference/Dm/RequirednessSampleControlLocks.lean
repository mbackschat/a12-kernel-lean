module

public import A12Kernel.Reference.Dm.TemporalDomainLocks
public meta import A12Kernel.Reference.Dm.TemporalDomainLocks

@[expose] public section

/-! # Separating controls for samples with parent-relative requiredness (FC5)

The [relative-requiredness capture](../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/MANIFEST.sha256)
holds six models over a non-repeatable root `P`, each with a required String `F` that a rule `Forbid`
refuses to see filled, under the mode `relativeToParent` or `absoluteOrRelativeToNextRepAncestor`:

| Model | `F`'s place and mode | Accepted |
|---|---|---|
| `RFixedRel`, `RFixedAbs` | in a fixed group `A`, relative and absolute | `A` left empty under the relative mode; none under the absolute one, whose requirement fires even on an empty document |
| `RRowRel`, `RRowAbs` | in a fixed group `K` of a repeatable row `C`, relative and absolute, `NeedRow` asking a row | a row with `K` left empty under the relative mode; none under the absolute one, which reads the row |
| `RRep` | directly in a repeatable `C`, relative, `NeedRow` asking a row | none: the row is the parent, and a created but empty row counts |
| `RRoot` | directly in the root, relative, `NeedZ` asking root content | none: the root is the parent, filled once `Z` is, and the requirement does not fire on an empty document |

Each single-removal model of the four contradictory ones, the model without one of its rules or without
`F`'s requiredness, shows which members their irreducible explanations need: `{F, Forbid}`,
`{F, NeedRow, Forbid}` twice and `{F, NeedZ, Forbid}`. Every row agrees with the Kernel on its codes, the
generated `mandatoryField` findings included, through the Lean document route, both strategies agreeing. -/

namespace A12Kernel.Dm.RequirednessSampleControlLocks

open Lean TemporalDomainLocks

private def controls : List (String × Capture) := [
  ("RFixedRel",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/RFixedRel.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/request-RFixedRel.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/artifact-RFixedRel.json" }),
  ("RFixedAbs",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/RFixedAbs.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/request-RFixedAbs.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/artifact-RFixedAbs.json" }),
  ("RRowRel",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/RRowRel.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/request-RRowRel.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/artifact-RRowRel.json" }),
  ("RRowAbs",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/RRowAbs.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/request-RRowAbs.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/artifact-RRowAbs.json" }),
  ("RRoot",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/RRoot.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/request-RRoot.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/artifact-RRoot.json" }),
  ("RFixedAbs-noReq",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/RFixedAbs-noReq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/request-RFixedAbs-noReq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/artifact-RFixedAbs-noReq.json" }),
  ("RRoot-noReq",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/RRoot-noReq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/request-RRoot-noReq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/artifact-RRoot-noReq.json" }),
  ("RFixedAbs-noNeedZ",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/RFixedAbs-noNeedZ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/request-RFixedAbs-noNeedZ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/artifact-RFixedAbs-noNeedZ.json" }),
  ("RRoot-noNeedZ",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/RRoot-noNeedZ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/request-RRoot-noNeedZ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/artifact-RRoot-noNeedZ.json" }),
  ("RFixedAbs-noForbid",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/RFixedAbs-noForbid.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/request-RFixedAbs-noForbid.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/artifact-RFixedAbs-noForbid.json" }),
  ("RRoot-noForbid",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/RRoot-noForbid.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/request-RRoot-noForbid.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/artifact-RRoot-noForbid.json" }),
  ("RRowAbs-noReq",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/RRowAbs-noReq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/request-RRowAbs-noReq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/artifact-RRowAbs-noReq.json" }),
  ("RRowAbs-noNeedZ",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/RRowAbs-noNeedZ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/request-RRowAbs-noNeedZ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/artifact-RRowAbs-noNeedZ.json" }),
  ("RRowAbs-noNeedRow",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/RRowAbs-noNeedRow.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/request-RRowAbs-noNeedRow.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/artifact-RRowAbs-noNeedRow.json" }),
  ("RRowAbs-noForbid",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/RRowAbs-noForbid.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/request-RRowAbs-noForbid.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/artifact-RRowAbs-noForbid.json" }),
  ("RRep",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/RRep.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/request-RRep.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/artifact-RRep.json" }),
  ("RRep-noReq",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/RRep-noReq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/request-RRep-noReq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/artifact-RRep-noReq.json" }),
  ("RRep-noNeedRow",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/RRep-noNeedRow.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/request-RRep-noNeedRow.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/artifact-RRep-noNeedRow.json" }),
  ("RRep-noForbid",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/RRep-noForbid.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/request-RRep-noForbid.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc5-relative-requiredness-2026-11-14/artifact-RRep-noForbid.json" })]

private def allRows : Option (List (String × List (String × String × List String × List String))) :=
  controls.mapM fun (name, capture) => (rows capture).map (name, ·)

/-- Every row of the 19 models has the Kernel's codes on the Lean document route. -/
example : (allRows.map fun ms => (ms.length, ms.all (·.2.all fun (_, _, k, l) => k == l))) =
    some (19, true) := by
  native_decide

/-- The names of each model's accepted rows, those with no message. -/
private def accepted : Option (List (String × List String)) :=
  allRows.map (·.map fun (model, rs) => (model, rs.filterMap fun (name, _, codes, _) =>
    if codes.isEmpty then some name else none))

/-- Each contradictory model accepts no listed document, each removal of an explanation member accepts
one, and each satisfiable model accepts only its intended document. -/
example : accepted = some [
    ("RFixedRel", ["zOnly"]),
    ("RFixedAbs", []),
    ("RRowRel", ["rowH"]),
    ("RRowAbs", []),
    ("RRoot", []),
    ("RFixedAbs-noReq", ["zOnly", "zG"]),
    ("RRoot-noReq", ["z"]),
    ("RFixedAbs-noNeedZ", []),
    ("RRoot-noNeedZ", ["none"]),
    ("RFixedAbs-noForbid", ["zF"]),
    ("RRoot-noForbid", ["zF"]),
    ("RRowAbs-noReq", ["rowH", "rowG"]),
    ("RRowAbs-noNeedZ", []),
    ("RRowAbs-noNeedRow", ["zOnly"]),
    ("RRowAbs-noForbid", ["rowF"]),
    ("RRep", []),
    ("RRep-noReq", ["rowH", "rowEmpty"]),
    ("RRep-noNeedRow", ["none"]),
    ("RRep-noForbid", ["rowF"])] := by
  native_decide

end A12Kernel.Dm.RequirednessSampleControlLocks
