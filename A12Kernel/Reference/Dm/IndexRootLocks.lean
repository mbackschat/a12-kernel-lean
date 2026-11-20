module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # FC3c's index on a repeatable root

The [root capture](../../../evidence/kernel-31.3.1/captures/fc3c-root-2026-11-20/MANIFEST.sha256) nominates `K` on a repeatable root `P` of two instances,
holding a String `V`, beside a non-repeatable root `Q` whose rules count `P`'s instances starred and report on
`Q`'s `Z`. `CRootU` keys `P` by a one-value Enumeration while `Two` asks two instances, `CRootM` keys it by a
String while `NeedV` asks a filled `V` and `KFill` in `P` forbids the key, and `CRootS` keys it by a two-value
Enumeration while `Two` asks two instances. The [placement locks](IndexSampleControlLocks.lean) hold
`PRoot`'s rows, which measure the root's checks themselves.

Each row's Kernel codes are compared with Lean's formal findings, the index preliminary's generated
findings and the authored rules' messages, and its acceptance under both relations with
`sampleAcceptance`'s. -/

namespace A12Kernel.Dm.IndexRootLocks

open Lean CaptureCodes

private def root : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-root-2026-11-20/CRootU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-root-2026-11-20/request-CRootU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-root-2026-11-20/artifact-CRootU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-root-2026-11-20/CRootU-without-Two.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-root-2026-11-20/request-CRootU-without-Two.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-root-2026-11-20/artifact-CRootU-without-Two.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-root-2026-11-20/CRootU-without-Idx.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-root-2026-11-20/request-CRootU-without-Idx.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-root-2026-11-20/artifact-CRootU-without-Idx.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-root-2026-11-20/CRootM.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-root-2026-11-20/request-CRootM.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-root-2026-11-20/artifact-CRootM.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-root-2026-11-20/CRootM-without-KFill.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-root-2026-11-20/request-CRootM-without-KFill.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-root-2026-11-20/artifact-CRootM-without-KFill.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-root-2026-11-20/CRootM-without-NeedV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-root-2026-11-20/request-CRootM-without-NeedV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-root-2026-11-20/artifact-CRootM-without-NeedV.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-root-2026-11-20/CRootM-without-Idx.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-root-2026-11-20/request-CRootM-without-Idx.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-root-2026-11-20/artifact-CRootM-without-Idx.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-root-2026-11-20/CRootS.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-root-2026-11-20/request-CRootS.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-root-2026-11-20/artifact-CRootS.json" } ]

/-- A repeatable root's index checks every instance for a filled, unique key, so `CRootU` and `CRootM`
reject every row while each removal of a member accepts one, and `CRootS` accepts two instances keyed
apart. Codes and acceptance agree. -/
example : root.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("empty", ["Two"], true), ("oneA", ["Two"], true), ("twoA", ["uniqueIndex", "uniqueIndex"], true), ("twoV", ["mandatoryField", "mandatoryField"], true)],
      [("empty", [], true), ("oneA", [], true), ("twoA", ["uniqueIndex", "uniqueIndex"], true), ("twoV", ["mandatoryField", "mandatoryField"], true)],
      [("empty", ["Two"], true), ("oneA", ["Two"], true), ("twoA", [], true), ("twoV", [], true)],
      [("empty", ["NeedV"], true), ("w", ["mandatoryField"], true), ("k", ["KFill", "NeedV"], true), ("wk", ["KFill"], true)],
      [("empty", ["NeedV"], true), ("w", ["mandatoryField"], true), ("k", ["NeedV"], true), ("wk", [], true)],
      [("empty", [], true), ("w", ["mandatoryField"], true), ("k", ["KFill"], true), ("wk", ["KFill"], true)],
      [("empty", ["NeedV"], true), ("w", [], true), ("k", ["KFill", "NeedV"], true), ("wk", ["KFill"], true)],
      [("ok", [], true), ("twoA", ["uniqueIndex", "uniqueIndex"], true), ("oneA", ["Two"], true)]] := by
  native_decide

example : root.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

end A12Kernel.Dm.IndexRootLocks
