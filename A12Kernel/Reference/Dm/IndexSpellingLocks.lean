module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # FC3c's spelled index nominations

The [spelling capture](../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/MANIFEST.sha256) nominates an index by a path rather than a field name:
`../N/K` on a fixed group below the root (`PPathN`), `./K` on a fixed group inside an unindexed repeatable
one (`PPathUN`), `../K` on a repeatable group whose parent holds a field of that name too (`PSpellOut`),
`R/K` written in `R` itself (`PSpellDown`), and `./K` on a repeatable group inside a fixed one
(`PSpellInner`). `CPathUpU` asks two rows of a group indexed as `../R/K` by a one-value Enumeration, and
`CPathM` asks content of a fixed group nominated as `./K` while forbidding its key, and `CSpellOutU` asks
`CPathUpU`'s two rows of a group indexed as `../K` beside a parent field `K`, and `CSpellOutM` asks a
filled row of that group while forbidding its key, so a filled parent `K` cannot stand in for it, each with
its single removals. The [placement locks](IndexSampleControlLocks.lean) hold the `./K` and `../R/K` spellings of a
repeatable group below the root.

Each row's Kernel codes are compared with Lean's formal findings, the index preliminary's generated
findings and the authored rules' messages, and its acceptance under both relations with
`sampleAcceptance`'s. -/

namespace A12Kernel.Dm.IndexSpellingLocks

open Lean CaptureCodes

private def spellings : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/PPathN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/request-PPathN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/artifact-PPathN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/PPathUN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/request-PPathUN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/artifact-PPathUN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/PSpellOut.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/request-PSpellOut.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/artifact-PSpellOut.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/PSpellDown.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/request-PSpellDown.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/artifact-PSpellDown.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/PSpellInner.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/request-PSpellInner.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/artifact-PSpellInner.json" } ]

/-- A spelled nomination arms the checks of the field its last segment names among its group's own direct
children, wherever the path lands: `../K` beside a parent field `K` and `R/K` written in `R` arm `R`'s own
`K`. Each placement's checks are its group kind's. Codes and acceptance agree. -/
example : spellings.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("none", [], true), ("nV", ["mandatoryField"], true), ("nK", [], true), ("nEmpty", [], true)],
      [("uOnly", [], true), ("nV", ["mandatoryField"], true), ("nK", [], true), ("mixed", ["mandatoryField"], true)],
      [("ok", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("rowNoKey", ["mandatoryField"], true), ("parentKey", ["mandatoryField"], true)],
      [("ok", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("rowNoKey", ["mandatoryField"], true)],
      [("ok", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("rowNoKey", ["mandatoryField"], true)]] := by
  native_decide

example : spellings.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

private def spellingControls : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/CPathUpU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/request-CPathUpU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/artifact-CPathUpU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/CPathUpU-without-Idx.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/request-CPathUpU-without-Idx.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/artifact-CPathUpU-without-Idx.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/CPathUpU-without-Two.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/request-CPathUpU-without-Two.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/artifact-CPathUpU-without-Two.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/CPathM.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/request-CPathM.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/artifact-CPathM.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/CPathM-without-Idx.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/request-CPathM-without-Idx.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/artifact-CPathM-without-Idx.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/CPathM-without-KFill.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/request-CPathM-without-KFill.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/artifact-CPathM-without-KFill.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/CPathM-without-NeedN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/request-CPathM-without-NeedN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/artifact-CPathM-without-NeedN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/CSpellOutU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/request-CSpellOutU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/artifact-CSpellOutU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/CSpellOutU-without-Idx.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/request-CSpellOutU-without-Idx.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/artifact-CSpellOutU-without-Idx.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/CSpellOutU-without-Two.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/request-CSpellOutU-without-Two.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/artifact-CSpellOutU-without-Two.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/CSpellOutM.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/request-CSpellOutM.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/artifact-CSpellOutM.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/CSpellOutM-without-Idx.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/request-CSpellOutM-without-Idx.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/artifact-CSpellOutM-without-Idx.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/CSpellOutM-without-NeedR.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/request-CSpellOutM-without-NeedR.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/artifact-CSpellOutM-without-NeedR.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/CSpellOutM-without-KFill.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/request-CSpellOutM-without-KFill.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/artifact-CSpellOutM-without-KFill.json" } ]

/-- Every base model rejects each row, and each single removal of a rule or of the index declaration accepts
one, so every rule and the spelled index are necessary. Codes and acceptance agree. -/
example : spellingControls.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("empty", ["Two"], true), ("oneA", ["Two"], true), ("twoA", ["uniqueIndex", "uniqueIndex"], true), ("twoV", ["mandatoryField", "mandatoryField"], true)],
      [("empty", ["Two"], true), ("oneA", ["Two"], true), ("twoA", [], true), ("twoV", [], true)],
      [("empty", [], true), ("oneA", [], true), ("twoA", ["uniqueIndex", "uniqueIndex"], true), ("twoV", ["mandatoryField", "mandatoryField"], true)],
      [("empty", ["NeedN"], true), ("nV", ["mandatoryField"], true), ("nK", ["KFill"], true), ("nKV", ["KFill"], true)],
      [("empty", ["NeedN"], true), ("nV", [], true), ("nK", ["KFill"], true), ("nKV", ["KFill"], true)],
      [("empty", ["NeedN"], true), ("nV", ["mandatoryField"], true), ("nK", [], true), ("nKV", [], true)],
      [("empty", [], true), ("nV", ["mandatoryField"], true), ("nK", ["KFill"], true), ("nKV", ["KFill"], true)],
      [("empty", ["Two"], true), ("oneA", ["Two"], true), ("twoA", ["uniqueIndex", "uniqueIndex"], true), ("twoV", ["mandatoryField", "mandatoryField"], true), ("twoVParent", ["mandatoryField", "mandatoryField"], true)],
      [("empty", ["Two"], true), ("oneA", ["Two"], true), ("twoA", [], true), ("twoV", [], true), ("twoVParent", [], true)],
      [("empty", [], true), ("oneA", [], true), ("twoA", ["uniqueIndex", "uniqueIndex"], true), ("twoV", ["mandatoryField", "mandatoryField"], true), ("twoVParent", ["mandatoryField", "mandatoryField"], true)],
      [("empty", ["NeedR"], true), ("rowV", ["mandatoryField"], true), ("rowVParent", ["mandatoryField"], true), ("rowK", ["KFill"], true)],
      [("empty", ["NeedR"], true), ("rowV", [], true), ("rowVParent", [], true), ("rowK", ["KFill"], true)],
      [("empty", [], true), ("rowV", ["mandatoryField"], true), ("rowVParent", ["mandatoryField"], true), ("rowK", ["KFill"], true)],
      [("empty", ["NeedR"], true), ("rowV", ["mandatoryField"], true), ("rowVParent", ["mandatoryField"], true), ("rowK", [], true)]] := by
  native_decide

example : spellingControls.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

end A12Kernel.Dm.IndexSpellingLocks
