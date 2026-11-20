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
[placement locks](IndexSampleControlLocks.lean) hold the contradictory second-nomination controls.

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

end A12Kernel.Dm.IndexSecondLocks
