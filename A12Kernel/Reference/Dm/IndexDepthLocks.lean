module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # FC3c's nominations at any depth and in any number

The [depth capture](../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/MANIFEST.sha256) places index nominations where no earlier FC3c request
admits them, below a non-repeatable root `P` whose rules report on its `Z`: `CD3M` on a fixed `N` three
groups deep, its key forbidden by `KFill` while `NeedW` asks its `W`; `CDUS` on a fixed `N` inside a fixed
`F` within an unindexed repeatable `U`, two rows of which hold one key; `CDRU` on a repeatable `R` below two
fixed groups, keyed by a one-value Enumeration while `Two` asks two rows; `CThreeU` on the root itself, a
fixed `N` and a repeatable `R` at once, `Two` asking two rows of `R`; and `CSpellPairU` on two repeatable
siblings, `R1`'s spelled `./K`, `Two` asking two rows of `R1`. `PJoinDeep` joins a repeatable `R1` inside a
fixed `F` with a repeatable sibling `R2` of `F`, a touching rule the depth request refuses.

Each row's Kernel codes are compared with Lean's formal findings, the index preliminary's generated
findings and the authored rules' messages, and its acceptance under both relations with
`sampleAcceptance`'s. -/

namespace A12Kernel.Dm.IndexDepthLocks

open Lean CaptureCodes

private def depth : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/CD3M.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/request-CD3M.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/artifact-CD3M.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/CD3M-without-KFill.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/request-CD3M-without-KFill.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/artifact-CD3M-without-KFill.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/CD3M-without-NeedW.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/request-CD3M-without-NeedW.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/artifact-CD3M-without-NeedW.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/CD3M-without-Idx.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/request-CD3M-without-Idx.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/artifact-CD3M-without-Idx.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/CDUS.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/request-CDUS.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/artifact-CDUS.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/CDRU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/request-CDRU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/artifact-CDRU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/CDRU-without-Two.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/request-CDRU-without-Two.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/artifact-CDRU-without-Two.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/CDRU-without-Idx.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/request-CDRU-without-Idx.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/artifact-CDRU-without-Idx.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/CThreeU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/request-CThreeU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/artifact-CThreeU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/CThreeU-without-Two.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/request-CThreeU-without-Two.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/artifact-CThreeU-without-Two.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/CThreeU-without-RIdx.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/request-CThreeU-without-RIdx.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/artifact-CThreeU-without-RIdx.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/CSpellPairU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/request-CSpellPairU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/artifact-CSpellPairU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/CSpellPairU-without-Two.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/request-CSpellPairU-without-Two.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/artifact-CSpellPairU-without-Two.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/CSpellPairU-without-R1Idx.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/request-CSpellPairU-without-R1Idx.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/artifact-CSpellPairU-without-R1Idx.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/PJoinDeep.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/request-PJoinDeep.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/artifact-PJoinDeep.json" } ]

/-- Each nomination arms its own group kind's checks wherever it lies and beside any others: a fixed key
is required where its group holds content and never compared across an enclosing repeatable group's rows, and a repeatable key
is required and unique across its group's rows. So the contradiction controls reject every row, each
removal of a member accepts one, and `CDUS` accepts two rows holding one key. Codes and acceptance agree. -/
example : depth.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("empty", ["NeedW"], true), ("w", ["mandatoryField"], true), ("k", ["KFill", "NeedW"], true), ("wk", ["KFill"], true)],
      [("empty", ["NeedW"], true), ("w", ["mandatoryField"], true), ("k", ["NeedW"], true), ("wk", [], true)],
      [("empty", [], true), ("w", ["mandatoryField"], true), ("k", ["KFill"], true), ("wk", ["KFill"], true)],
      [("empty", ["NeedW"], true), ("w", [], true), ("k", ["KFill", "NeedW"], true), ("wk", ["KFill"], true)],
      [("ok", [], true), ("one", ["NeedTwo"], true)],
      [("empty", ["Two"], true), ("oneA", ["Two"], true), ("twoA", ["uniqueIndex", "uniqueIndex"], true), ("twoV", ["mandatoryField", "mandatoryField"], true)],
      [("empty", [], true), ("oneA", [], true), ("twoA", ["uniqueIndex", "uniqueIndex"], true), ("twoV", ["mandatoryField", "mandatoryField"], true)],
      [("empty", ["Two"], true), ("oneA", ["Two"], true), ("twoA", [], true), ("twoV", [], true)],
      [("empty", ["Two"], true), ("oneA", ["Two"], true), ("twoA", ["uniqueIndex", "uniqueIndex"], true), ("twoV", ["mandatoryField", "mandatoryField"], true)],
      [("empty", [], true), ("oneA", [], true), ("twoA", ["uniqueIndex", "uniqueIndex"], true), ("twoV", ["mandatoryField", "mandatoryField"], true)],
      [("empty", ["Two"], true), ("oneA", ["Two"], true), ("twoA", [], true), ("twoV", [], true)],
      [("empty", ["Two"], true), ("oneA", ["Two"], true), ("twoA", ["uniqueIndex", "uniqueIndex"], true), ("twoV", ["mandatoryField", "mandatoryField"], true)],
      [("empty", [], true), ("oneA", [], true), ("twoA", ["uniqueIndex", "uniqueIndex"], true), ("twoV", ["mandatoryField", "mandatoryField"], true)],
      [("empty", ["Two"], true), ("oneA", ["Two"], true), ("twoA", [], true), ("twoV", [], true)],
      [("match", ["J"], true), ("noMatch", [], true)]] := by
  native_decide

example : depth.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

end A12Kernel.Dm.IndexDepthLocks
