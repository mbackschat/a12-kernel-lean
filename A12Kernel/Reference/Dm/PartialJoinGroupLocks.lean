module

public import A12Kernel.Reference.Dm.PartialMessageCapture
public meta import A12Kernel.Reference.Dm.PartialMessageCapture

@[expose] public section

/-! # Group lists, side lists, counts and stars over the joined rows under a partial call against kernel 31.3.1

The [join-group forcing controls](../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/MANIFEST.sha256) are the [join-leaf forcing pair](PartialJoinLeafLocks.lean) with `L` built from a group list over the sides, a field list or count over a side, a count over the two `Head`s, or a starred leaf beside a tautology over the partner's `W`, so full validation rejects every document and a partial call accepts exactly the documents whose leaf the call leaves UNKNOWN ([checkpoint](../../../docs/sources/fc10b-partial-probes.md#src-fc10b-join-groups-forcing)). Rows are named `<document>-<set>`; `dss` adds a second, unmatched `Supply` row and `dds` a second, unmatched `Demand` row.

| Controls | Leaf | What the accepted rows show |
|---|---|---|
| GAll, GAnyS, GNcf | group lists over the sides, or over the partner alone | decided as the partner's group presence: `noST` decides a match |
| GAny | `AtLeastOneGroupFilled` or `NoGroupFilled` of both sides | the error side's presence decides `AtLeastOneGroupFilled` while the partner is UNKNOWN |
| GCntEq, GCntGe | `NumberOfFilledGroups` of both sides | decided only where both sides are wholly covered: `noST` leaves a match UNKNOWN, even for `>= 1` |
| FCntGe | `NumberOfFilledFields` of the two `Head`s compared with `>= 1` | UNKNOWN while the partner's `Head` is, though the error side's filled `Head` bounds the count |
| FSideAll, FSideAnyS | a field list over the partner, its key included | read per slot: `noST` decides a match by its filled key for `AtLeastOneFieldFilled` and an unmatched row by its empty key for `AllFieldsFilled` |
| FSideAny | a field list over both sides | the error side's filled `Head` decides it while the partner is UNKNOWN |
| FSideCnt | `NumberOfFilledFields` over the partner | as `FCntGe` |
| SGrpCnt, SGrpOwn, SFldCnt | `NumberOfFilledGroups` of a starred side, `NumberOfFilledFields` of its `Head` | decided only under a wildcard of the side: `rows1` leaves them UNKNOWN |
| SGrpAny, SFldAny, SFldOwn | `AtLeastOneGroupFilled` of a starred side, `AtLeastOneFieldFilled` of its `Head` | a covered filled row decides them under `rows1`, where the partner is decided |
-/

namespace A12Kernel.Dm.PartialJoinGroupLocks

open CaptureCodes PartialMessageCapture

private def controls : List (String × Capture) := [
  ("FCntGe",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/FCntGe.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/request-FCntGe.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/artifact-FCntGe.json" }),
  ("FSideAll",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/FSideAll.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/request-FSideAll.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/artifact-FSideAll.json" }),
  ("FSideAny",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/FSideAny.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/request-FSideAny.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/artifact-FSideAny.json" }),
  ("FSideAnyS",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/FSideAnyS.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/request-FSideAnyS.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/artifact-FSideAnyS.json" }),
  ("FSideCnt",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/FSideCnt.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/request-FSideCnt.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/artifact-FSideCnt.json" }),
  ("GAll",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/GAll.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/request-GAll.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/artifact-GAll.json" }),
  ("GAny",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/GAny.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/request-GAny.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/artifact-GAny.json" }),
  ("GAnyS",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/GAnyS.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/request-GAnyS.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/artifact-GAnyS.json" }),
  ("GCntEq",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/GCntEq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/request-GCntEq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/artifact-GCntEq.json" }),
  ("GCntGe",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/GCntGe.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/request-GCntGe.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/artifact-GCntGe.json" }),
  ("GNcf",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/GNcf.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/request-GNcf.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/artifact-GNcf.json" }),
  ("SFldAny",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/SFldAny.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/request-SFldAny.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/artifact-SFldAny.json" }),
  ("SFldCnt",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/SFldCnt.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/request-SFldCnt.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/artifact-SFldCnt.json" }),
  ("SFldOwn",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/SFldOwn.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/request-SFldOwn.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/artifact-SFldOwn.json" }),
  ("SGrpAny",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/SGrpAny.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/request-SGrpAny.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/artifact-SGrpAny.json" }),
  ("SGrpCnt",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/SGrpCnt.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/request-SGrpCnt.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/artifact-SGrpCnt.json" }),
  ("SGrpOwn",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/SGrpOwn.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/request-SGrpOwn.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-groups-forcing-2026-12-10/artifact-SGrpOwn.json" })]

/-- Lean's partial acceptance agrees with the Kernel's on every row, and exactly these rows pass. -/
example : controls.map (fun (name, c) => (name, acceptedPartial c.model c.request c.artifact)) = [
    ("FCntGe", ["none-noDD", "none-noDT", "none-rows1", "d-noSD", "d-noST", "d-noDD", "d-noDT", "d-rows1", "ds-noSD", "ds-noST", "ds-noDD", "ds-noDT", "dsE-noSD", "dsE-noST", "dsE-noDD", "dsE-noDT", "dsb-noSD", "dsb-noST", "dsb-noDD", "dsb-noDT", "dsb-rows1", "s-noDD", "s-noDT", "s-rows1", "empty-noDD", "empty-noDT", "dss-noSD", "dss-noST", "dss-noDD", "dss-noDT", "dds-noSD", "dds-noST", "dds-noDD", "dds-noDT"]),
    ("FSideAll", ["none-noDD", "none-noDT", "none-rows1", "d-noSD", "d-noDD", "d-noDT", "d-rows1", "ds-noSD", "ds-noST", "ds-noDD", "ds-noDT", "dsE-noSD", "dsE-noST", "dsE-noDD", "dsE-noDT", "dsb-noSD", "dsb-noDD", "dsb-noDT", "dsb-rows1", "s-noDD", "s-noDT", "s-rows1", "empty-noDD", "empty-noDT", "dss-noSD", "dss-noST", "dss-noDD", "dss-noDT", "dds-noSD", "dds-noDD", "dds-noDT"]),
    ("FSideAny", ["none-noDD", "none-noDT", "none-rows1", "d-noDD", "d-noDT", "ds-noDD", "ds-noDT", "dsE-noDD", "dsE-noDT", "dsb-noDD", "dsb-noDT", "s-noDD", "s-noDT", "s-rows1", "empty-noDD", "empty-noDT", "dss-noDD", "dss-noDT", "dds-noDD", "dds-noDT"]),
    ("FSideAnyS", ["none-noDD", "none-noDT", "none-rows1", "d-noSD", "d-noST", "d-noDD", "d-noDT", "d-rows1", "ds-noSD", "ds-noDD", "ds-noDT", "dsE-noSD", "dsE-noDD", "dsE-noDT", "dsb-noSD", "dsb-noST", "dsb-noDD", "dsb-noDT", "dsb-rows1", "s-noDD", "s-noDT", "s-rows1", "empty-noDD", "empty-noDT", "dss-noSD", "dss-noDD", "dss-noDT", "dds-noSD", "dds-noDD", "dds-noDT"]),
    ("FSideCnt", ["none-noDD", "none-noDT", "none-rows1", "d-noSD", "d-noST", "d-noDD", "d-noDT", "d-rows1", "ds-noSD", "ds-noST", "ds-noDD", "ds-noDT", "dsE-noSD", "dsE-noST", "dsE-noDD", "dsE-noDT", "dsb-noSD", "dsb-noST", "dsb-noDD", "dsb-noDT", "dsb-rows1", "s-noDD", "s-noDT", "s-rows1", "empty-noDD", "empty-noDT", "dss-noSD", "dss-noST", "dss-noDD", "dss-noDT", "dds-noSD", "dds-noST", "dds-noDD", "dds-noDT"]),
    ("GAll", ["none-noDD", "none-noDT", "none-rows1", "d-noSD", "d-noST", "d-noDD", "d-noDT", "d-rows1", "ds-noSD", "ds-noDD", "ds-noDT", "dsE-noSD", "dsE-noDD", "dsE-noDT", "dsb-noSD", "dsb-noST", "dsb-noDD", "dsb-noDT", "dsb-rows1", "s-noDD", "s-noDT", "s-rows1", "empty-noDD", "empty-noDT", "dss-noSD", "dss-noDD", "dss-noDT", "dds-noSD", "dds-noDD", "dds-noDT"]),
    ("GAny", ["none-noDD", "none-noDT", "none-rows1", "d-noDD", "d-noDT", "ds-noDD", "ds-noDT", "dsE-noDD", "dsE-noDT", "dsb-noDD", "dsb-noDT", "s-noDD", "s-noDT", "s-rows1", "empty-noDD", "empty-noDT", "dss-noDD", "dss-noDT", "dds-noDD", "dds-noDT"]),
    ("GAnyS", ["none-noDD", "none-noDT", "none-rows1", "d-noSD", "d-noST", "d-noDD", "d-noDT", "d-rows1", "ds-noSD", "ds-noDD", "ds-noDT", "dsE-noSD", "dsE-noDD", "dsE-noDT", "dsb-noSD", "dsb-noST", "dsb-noDD", "dsb-noDT", "dsb-rows1", "s-noDD", "s-noDT", "s-rows1", "empty-noDD", "empty-noDT", "dss-noSD", "dss-noDD", "dss-noDT", "dds-noSD", "dds-noDD", "dds-noDT"]),
    ("GCntEq", ["none-noDD", "none-noDT", "none-rows1", "d-noSD", "d-noST", "d-noDD", "d-noDT", "d-rows1", "ds-noSD", "ds-noST", "ds-noDD", "ds-noDT", "dsE-noSD", "dsE-noST", "dsE-noDD", "dsE-noDT", "dsb-noSD", "dsb-noST", "dsb-noDD", "dsb-noDT", "dsb-rows1", "s-noDD", "s-noDT", "s-rows1", "empty-noDD", "empty-noDT", "dss-noSD", "dss-noST", "dss-noDD", "dss-noDT", "dds-noSD", "dds-noST", "dds-noDD", "dds-noDT"]),
    ("GCntGe", ["none-noDD", "none-noDT", "none-rows1", "d-noSD", "d-noST", "d-noDD", "d-noDT", "d-rows1", "ds-noSD", "ds-noST", "ds-noDD", "ds-noDT", "dsE-noSD", "dsE-noST", "dsE-noDD", "dsE-noDT", "dsb-noSD", "dsb-noST", "dsb-noDD", "dsb-noDT", "dsb-rows1", "s-noDD", "s-noDT", "s-rows1", "empty-noDD", "empty-noDT", "dss-noSD", "dss-noST", "dss-noDD", "dss-noDT", "dds-noSD", "dds-noST", "dds-noDD", "dds-noDT"]),
    ("GNcf", ["none-noDD", "none-noDT", "none-rows1", "d-noSD", "d-noST", "d-noDD", "d-noDT", "d-rows1", "ds-noSD", "ds-noDD", "ds-noDT", "dsE-noSD", "dsE-noDD", "dsE-noDT", "dsb-noSD", "dsb-noST", "dsb-noDD", "dsb-noDT", "dsb-rows1", "s-noDD", "s-noDT", "s-rows1", "empty-noDD", "empty-noDT", "dss-noSD", "dss-noDD", "dss-noDT", "dds-noSD", "dds-noDD", "dds-noDT"]),
    ("SFldAny", ["none-noDD", "none-noDT", "none-rows1", "d-noSD", "d-noST", "d-noDD", "d-noDT", "d-rows1", "ds-noSD", "ds-noST", "ds-noDD", "ds-noDT", "dsE-noSD", "dsE-noST", "dsE-noDD", "dsE-noDT", "dsE-rows1", "dsb-noSD", "dsb-noST", "dsb-noDD", "dsb-noDT", "dsb-rows1", "s-noDD", "s-noDT", "s-rows1", "empty-noDD", "empty-noDT", "dss-noSD", "dss-noST", "dss-noDD", "dss-noDT", "dds-noSD", "dds-noST", "dds-noDD", "dds-noDT"]),
    ("SFldCnt", ["none-noDD", "none-noDT", "none-rows1", "d-noSD", "d-noST", "d-noDD", "d-noDT", "d-rows1", "ds-noSD", "ds-noST", "ds-noDD", "ds-noDT", "ds-rows1", "dsE-noSD", "dsE-noST", "dsE-noDD", "dsE-noDT", "dsE-rows1", "dsb-noSD", "dsb-noST", "dsb-noDD", "dsb-noDT", "dsb-rows1", "s-noDD", "s-noDT", "s-rows1", "empty-noDD", "empty-noDT", "dss-noSD", "dss-noST", "dss-noDD", "dss-noDT", "dss-rows1", "dds-noSD", "dds-noST", "dds-noDD", "dds-noDT", "dds-rows1"]),
    ("SFldOwn", ["none-noDD", "none-noDT", "none-rows1", "d-noSD", "d-noST", "d-noDD", "d-noDT", "d-rows1", "ds-noSD", "ds-noST", "ds-noDD", "ds-noDT", "dsE-noSD", "dsE-noST", "dsE-noDD", "dsE-noDT", "dsb-noSD", "dsb-noST", "dsb-noDD", "dsb-noDT", "dsb-rows1", "s-noDD", "s-noDT", "s-rows1", "empty-noDD", "empty-noDT", "dss-noSD", "dss-noST", "dss-noDD", "dss-noDT", "dds-noSD", "dds-noST", "dds-noDD", "dds-noDT"]),
    ("SGrpAny", ["none-noDD", "none-noDT", "none-rows1", "d-noSD", "d-noST", "d-noDD", "d-noDT", "d-rows1", "ds-noSD", "ds-noST", "ds-noDD", "ds-noDT", "dsE-noSD", "dsE-noST", "dsE-noDD", "dsE-noDT", "dsb-noSD", "dsb-noST", "dsb-noDD", "dsb-noDT", "dsb-rows1", "s-noDD", "s-noDT", "s-rows1", "empty-noDD", "empty-noDT", "dss-noSD", "dss-noST", "dss-noDD", "dss-noDT", "dds-noSD", "dds-noST", "dds-noDD", "dds-noDT"]),
    ("SGrpCnt", ["none-noDD", "none-noDT", "none-rows1", "d-noSD", "d-noST", "d-noDD", "d-noDT", "d-rows1", "ds-noSD", "ds-noST", "ds-noDD", "ds-noDT", "ds-rows1", "dsE-noSD", "dsE-noST", "dsE-noDD", "dsE-noDT", "dsE-rows1", "dsb-noSD", "dsb-noST", "dsb-noDD", "dsb-noDT", "dsb-rows1", "s-noDD", "s-noDT", "s-rows1", "empty-noDD", "empty-noDT", "dss-noSD", "dss-noST", "dss-noDD", "dss-noDT", "dss-rows1", "dds-noSD", "dds-noST", "dds-noDD", "dds-noDT", "dds-rows1"]),
    ("SGrpOwn", ["none-noDD", "none-noDT", "none-rows1", "d-noSD", "d-noST", "d-noDD", "d-noDT", "d-rows1", "ds-noSD", "ds-noST", "ds-noDD", "ds-noDT", "ds-rows1", "dsE-noSD", "dsE-noST", "dsE-noDD", "dsE-noDT", "dsE-rows1", "dsb-noSD", "dsb-noST", "dsb-noDD", "dsb-noDT", "dsb-rows1", "s-noDD", "s-noDT", "s-rows1", "empty-noDD", "empty-noDT", "dss-noSD", "dss-noST", "dss-noDD", "dss-noDT", "dss-rows1", "dds-noSD", "dds-noST", "dds-noDD", "dds-noDT", "dds-rows1"])].map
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

end A12Kernel.Dm.PartialJoinGroupLocks
