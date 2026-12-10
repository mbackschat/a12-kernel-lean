module

public import A12Kernel.Reference.Dm.PartialMessageCapture
public meta import A12Kernel.Reference.Dm.PartialMessageCapture

@[expose] public section

/-! # Starred leaves over the joined rows under a partial call against kernel 31.3.1

The [join-star forcing controls](../../../evidence/kernel-31.3.1/captures/fc10b-join-stars-forcing-2026-12-10/MANIFEST.sha256) are the [join-group forcing](PartialJoinGroupLocks.lean)'s six `star` models under two further sets: `noSH`, covering the error side and the partner's key and `W` but not its `Head`, and `rows12`, naming both declared rows of each side concretely, so full validation rejects every document and a partial call accepts exactly the documents whose leaf the call leaves UNKNOWN ([checkpoint](../../../docs/sources/fc10b-partial-probes.md#src-fc10b-join-stars-forcing)).

| Controls | Leaf | What the accepted rows show |
|---|---|---|
| SGrpAny | `AtLeastOneGroupFilled` of the starred partner | a covered row with a filled key decides it under `noSH`, without the row's `Head` |
| SFldAny | `AtLeastOneFieldFilled` of the starred partner's `Head` | UNKNOWN under `noSH`, which leaves every `Head` uncovered |
| SGrpCnt, SGrpOwn | `NumberOfFilledGroups` of a starred side | the group-count walk: UNKNOWN under `noSH` for the partner, decided under `rows12`, which names every declared row, the error side's included |
| SFldCnt | `NumberOfFilledFields` of the starred partner's `Head` | `all-rows`: UNKNOWN under `rows12` |
| SFldOwn | `AtLeastOneFieldFilled` of the starred error side's `Head` | decided by the error side's covered filled `Head` |
-/

namespace A12Kernel.Dm.PartialJoinStarLocks

open CaptureCodes PartialMessageCapture

private def controls : List (String × Capture) := [
  ("SFldAny",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-stars-forcing-2026-12-10/SFldAny.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-stars-forcing-2026-12-10/request-SFldAny.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-stars-forcing-2026-12-10/artifact-SFldAny.json" }),
  ("SFldCnt",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-stars-forcing-2026-12-10/SFldCnt.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-stars-forcing-2026-12-10/request-SFldCnt.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-stars-forcing-2026-12-10/artifact-SFldCnt.json" }),
  ("SFldOwn",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-stars-forcing-2026-12-10/SFldOwn.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-stars-forcing-2026-12-10/request-SFldOwn.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-stars-forcing-2026-12-10/artifact-SFldOwn.json" }),
  ("SGrpAny",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-stars-forcing-2026-12-10/SGrpAny.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-stars-forcing-2026-12-10/request-SGrpAny.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-stars-forcing-2026-12-10/artifact-SGrpAny.json" }),
  ("SGrpCnt",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-stars-forcing-2026-12-10/SGrpCnt.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-stars-forcing-2026-12-10/request-SGrpCnt.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-stars-forcing-2026-12-10/artifact-SGrpCnt.json" }),
  ("SGrpOwn",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-stars-forcing-2026-12-10/SGrpOwn.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-stars-forcing-2026-12-10/request-SGrpOwn.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-stars-forcing-2026-12-10/artifact-SGrpOwn.json" })]

/-- Lean's partial acceptance agrees with the Kernel's on every row, and exactly these rows pass. -/
example : controls.map (fun (name, c) => (name, acceptedPartial c.model c.request c.artifact)) = [
    ("SFldAny", ["d-noSH", "d-rows12", "ds-noSH", "dsE-noSH", "dsE-rows12", "dsb-noSH", "dsb-rows12", "dss-noSH", "dds-noSH"]),
    ("SFldCnt", ["d-noSH", "d-rows12", "ds-noSH", "ds-rows12", "dsE-noSH", "dsE-rows12", "dsb-noSH", "dsb-rows12", "dss-noSH", "dss-rows12", "dds-noSH", "dds-rows12"]),
    ("SFldOwn", ["d-rows12", "dsb-rows12"]),
    ("SGrpAny", ["d-noSH", "d-rows12", "dsb-rows12"]),
    ("SGrpCnt", ["d-noSH", "d-rows12", "ds-noSH", "dsE-noSH", "dsb-noSH", "dsb-rows12", "dss-noSH", "dds-noSH"]),
    ("SGrpOwn", ["d-rows12", "dsb-rows12"])].map
    (fun (name, rows) => (name, some rows)) := by
  native_decide

/-- Full validation agrees with `sampleAcceptance` on every row and rejects every document. -/
example : controls.all fun (_, c) =>
    (SampleAcceptanceCapture.agreed c.model c.request c.artifact).any (·.all fun (messageFree, _) => !messageFree) := by
  native_decide

/-- Every row's partial messages agree with the Kernel's by code, error pointer and type. -/
example : controls.all fun (_, c) => (partialMessages c.model c.request c.artifact).any fun rows =>
    rows.all fun (_, lean, kernel) => lean == kernel := by
  native_decide

end A12Kernel.Dm.PartialJoinStarLocks
