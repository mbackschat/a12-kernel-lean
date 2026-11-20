module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # FC3c's second index nominations

The [second-nomination capture](../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/MANIFEST.sha256) asks, of a model nominating twice, documents
only a nomination's own scope accepts: `CTwoNestS` two rows of an indexed repeatable group whose nested fixed
nominations share a key, `CTwoSibS` two rows of an unindexed repeatable group whose fixed nominations share
a key, and `CTwoRS` a row in each of two repeatable siblings nominating fields of one name, keyed alike.
`PJoin0` reads one sibling's field from a rule of the other, which the shared key name joins. The
[placement locks](IndexSampleControlLocks.lean) hold the contradictory controls whose explanation needs the
pair's second nomination; `CTwoU1`, `CTwoNestU` and `CTwoSibM1` here are those whose explanation needs its first.

Each row's Kernel codes are compared with Lean's formal findings, the index preliminary's generated
findings and the authored rules' messages, and its acceptance under both relations with
`sampleAcceptance`'s. -/

namespace A12Kernel.Dm.IndexSecondLocks

open Lean CaptureCodes

private def second : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/CTwoNestS.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/request-CTwoNestS.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/artifact-CTwoNestS.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/CTwoSibS.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/request-CTwoSibS.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/artifact-CTwoSibS.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/CTwoRS.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/request-CTwoRS.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/artifact-CTwoRS.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/PJoin0.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/request-PJoin0.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/artifact-PJoin0.json" } ]

/-- A fixed nomination's uniqueness check stays inside one instance of its parent, and two repeatable
siblings' checks stay apart although their keys share a name, so each control accepts its document holding
equal keys across those scopes. A rule reading one sibling from the other fires only where their keys
match. Codes and acceptance agree. -/
example : second.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("ok", [], true), ("one", ["NeedTwo"], true)],
      [("ok", [], true), ("one", ["NeedTwo"], true)],
      [("ok", [], true), ("onlyR1", ["NeedBoth"], true)],
      [("match", ["J"], true), ("noMatch", [], true)]] := by
  native_decide

example : second.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

private def firstControls : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/CTwoU1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/request-CTwoU1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/artifact-CTwoU1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/CTwoU1-without-R1Idx.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/request-CTwoU1-without-R1Idx.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/artifact-CTwoU1-without-R1Idx.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/CTwoU1-without-Two.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/request-CTwoU1-without-Two.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/artifact-CTwoU1-without-Two.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/CTwoNestU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/request-CTwoNestU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/artifact-CTwoNestU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/CTwoNestU-without-RIdx.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/request-CTwoNestU-without-RIdx.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/artifact-CTwoNestU-without-RIdx.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/CTwoNestU-without-Two.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/request-CTwoNestU-without-Two.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/artifact-CTwoNestU-without-Two.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/CTwoSibM1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/request-CTwoSibM1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/artifact-CTwoSibM1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/CTwoSibM1-without-N1Idx.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/request-CTwoSibM1-without-N1Idx.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/artifact-CTwoSibM1-without-N1Idx.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/CTwoSibM1-without-KFill.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/request-CTwoSibM1-without-KFill.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/artifact-CTwoSibM1-without-KFill.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/CTwoSibM1-without-NeedW.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/request-CTwoSibM1-without-NeedW.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-second-2026-11-20/artifact-CTwoSibM1-without-NeedW.json" } ]

/-- Each control's contradiction needs the pair's first nomination in element pre-order: `CTwoU1` asks two rows
of `R1`, keyed by a one-value Enumeration, `CTwoNestU` two rows of the outer `R`, and `CTwoSibM1` a filled `W`
of `N1` while `KFill` forbids its key. Every base row draws a finding, and each member's removal accepts a row:
`twoA` or `twoV` without the index, `empty` or `oneA` without the counting rule, `w`, `wk` or `empty` without
`N1`'s index, `KFill` or `NeedW`. -/
example : firstControls.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("empty", ["Two"], true), ("oneA", ["Two"], true), ("twoA", ["uniqueIndex", "uniqueIndex"], true), ("twoV", ["mandatoryField", "mandatoryField"], true)],
      [("empty", ["Two"], true), ("oneA", ["Two"], true), ("twoA", [], true), ("twoV", [], true)],
      [("empty", [], true), ("oneA", [], true), ("twoA", ["uniqueIndex", "uniqueIndex"], true), ("twoV", ["mandatoryField", "mandatoryField"], true)],
      [("empty", ["Two"], true), ("oneA", ["Two"], true), ("twoA", ["uniqueIndex", "uniqueIndex"], true), ("twoV", ["mandatoryField", "mandatoryField"], true)],
      [("empty", ["Two"], true), ("oneA", ["Two"], true), ("twoA", [], true), ("twoV", [], true)],
      [("empty", [], true), ("oneA", [], true), ("twoA", ["uniqueIndex", "uniqueIndex"], true), ("twoV", ["mandatoryField", "mandatoryField"], true)],
      [("empty", ["NeedW"], true), ("w", ["mandatoryField"], true), ("k", ["KFill", "NeedW"], true), ("wk", ["KFill"], true)],
      [("empty", ["NeedW"], true), ("w", [], true), ("k", ["KFill", "NeedW"], true), ("wk", ["KFill"], true)],
      [("empty", ["NeedW"], true), ("w", ["mandatoryField"], true), ("k", ["NeedW"], true), ("wk", [], true)],
      [("empty", [], true), ("w", ["mandatoryField"], true), ("k", ["KFill"], true), ("wk", ["KFill"], true)]] := by
  native_decide

example : firstControls.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

end A12Kernel.Dm.IndexSecondLocks
