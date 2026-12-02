module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # A keyed join reading a field outside its pair

The [capture](../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/MANIFEST.sha256) joins two
String-keyed repeatable siblings `R1` and `R2` of a non-repeatable root `P`, which also holds a String `C` and a
fixed `N` nominating its own `K` beside a `W`, by a rule `J` in `R1` that also reads outside the pair: `JOC` asks
`FieldFilled(/P/C)` and `JONW` `FieldFilled(/P/N/W)` beside both sides' `V`, while `JONK` and `JOCEq` compare
`R1`'s `V` with `N`'s key and with `C` beside the partner's `V`. Each reads `match`, the same pair with the
outside field empty or different, and `noMatch` rows.

Each shape's control `JO…U` adds `PinK1` and `PinK2` holding each side's key at `a` and, in `P`, `NeedV1` and
`NeedV2` asking a filled `V` on each side, with `NeedC`, `NeedW`, or `PinV1` beside `NeedNK` and `PinNK` or
`NeedC` and `PinC` filling and fixing the outside field, each reporting on a String `Z` and ending `Or FieldFilled(Z)`, so the two rows pair and `J`
fires. Each control comes with one model per removal of a rule, probed over the same rows, one of which only
that rule rejects, and check-only models removing one index declaration. Each row's Kernel codes are compared
with Lean's and its acceptance under both relations with `sampleAcceptance`'s; each check-only model's classes
with the ones Lean's reader gives its rules. -/

namespace A12Kernel.Dm.IndexJoinOutsideLocks

open Lean CaptureCodes

private def controls : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JOC.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/request-JOC.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/artifact-JOC.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JOCU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/request-JOCU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/artifact-JOCU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JOCU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/request-JOCU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/artifact-JOCU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JOCU-without-PinK1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/request-JOCU-without-PinK1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/artifact-JOCU-without-PinK1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JOCU-without-PinK2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/request-JOCU-without-PinK2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/artifact-JOCU-without-PinK2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JOCU-without-NeedV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/request-JOCU-without-NeedV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/artifact-JOCU-without-NeedV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JOCU-without-NeedV2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/request-JOCU-without-NeedV2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/artifact-JOCU-without-NeedV2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JOCU-without-NeedC.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/request-JOCU-without-NeedC.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/artifact-JOCU-without-NeedC.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JONW.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/request-JONW.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/artifact-JONW.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JONWU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/request-JONWU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/artifact-JONWU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JONWU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/request-JONWU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/artifact-JONWU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JONWU-without-PinK1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/request-JONWU-without-PinK1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/artifact-JONWU-without-PinK1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JONWU-without-PinK2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/request-JONWU-without-PinK2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/artifact-JONWU-without-PinK2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JONWU-without-NeedV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/request-JONWU-without-NeedV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/artifact-JONWU-without-NeedV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JONWU-without-NeedV2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/request-JONWU-without-NeedV2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/artifact-JONWU-without-NeedV2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JONWU-without-NeedW.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/request-JONWU-without-NeedW.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/artifact-JONWU-without-NeedW.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JONK.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/request-JONK.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/artifact-JONK.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JONKU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/request-JONKU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/artifact-JONKU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JONKU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/request-JONKU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/artifact-JONKU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JONKU-without-PinK1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/request-JONKU-without-PinK1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/artifact-JONKU-without-PinK1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JONKU-without-PinK2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/request-JONKU-without-PinK2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/artifact-JONKU-without-PinK2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JONKU-without-NeedV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/request-JONKU-without-NeedV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/artifact-JONKU-without-NeedV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JONKU-without-NeedV2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/request-JONKU-without-NeedV2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/artifact-JONKU-without-NeedV2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JONKU-without-PinV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/request-JONKU-without-PinV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/artifact-JONKU-without-PinV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JONKU-without-NeedNK.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/request-JONKU-without-NeedNK.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/artifact-JONKU-without-NeedNK.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JONKU-without-PinNK.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/request-JONKU-without-PinNK.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/artifact-JONKU-without-PinNK.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JOCEq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/request-JOCEq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/artifact-JOCEq.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JOCEqU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/request-JOCEqU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/artifact-JOCEqU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JOCEqU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/request-JOCEqU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/artifact-JOCEqU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JOCEqU-without-PinK1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/request-JOCEqU-without-PinK1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/artifact-JOCEqU-without-PinK1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JOCEqU-without-PinK2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/request-JOCEqU-without-PinK2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/artifact-JOCEqU-without-PinK2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JOCEqU-without-NeedV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/request-JOCEqU-without-NeedV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/artifact-JOCEqU-without-NeedV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JOCEqU-without-NeedV2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/request-JOCEqU-without-NeedV2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/artifact-JOCEqU-without-NeedV2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JOCEqU-without-PinV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/request-JOCEqU-without-PinV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/artifact-JOCEqU-without-PinV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JOCEqU-without-NeedC.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/request-JOCEqU-without-NeedC.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/artifact-JOCEqU-without-NeedC.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JOCEqU-without-PinC.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/request-JOCEqU-without-PinC.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/artifact-JOCEqU-without-PinC.json" } ]

/-- A joined row reads a field outside the pair once, as a rule without the pair does: each runtime join
fires on `match` alone, each control rejects every row, and each removal of one rule accepts exactly the row
only that rule rejects. -/
example : controls.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("match", ["J"], true), ("matchOutEmpty", [], true), ("noMatch", [], true)],
      [("empty", ["NeedC", "NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forNeedC", ["NeedC"], true)],
      [("empty", ["NeedC", "NeedV1", "NeedV2"], true), ("forJ", [], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forNeedC", ["NeedC"], true)],
      [("empty", ["NeedC", "NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", [], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forNeedC", ["NeedC"], true)],
      [("empty", ["NeedC", "NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", [], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forNeedC", ["NeedC"], true)],
      [("empty", ["NeedC", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", [], true), ("forNeedV2", ["NeedV2"], true), ("forNeedC", ["NeedC"], true)],
      [("empty", ["NeedC", "NeedV1"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", [], true), ("forNeedC", ["NeedC"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forNeedC", [], true)],
      [("match", ["J"], true), ("matchOutEmpty", [], true), ("noMatch", [], true)],
      [("empty", ["NeedV1", "NeedV2", "NeedW"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forNeedW", ["NeedW"], true)],
      [("empty", ["NeedV1", "NeedV2", "NeedW"], true), ("forJ", [], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forNeedW", ["NeedW"], true)],
      [("empty", ["NeedV1", "NeedV2", "NeedW"], true), ("forJ", ["J"], true), ("forPinK1", [], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forNeedW", ["NeedW"], true)],
      [("empty", ["NeedV1", "NeedV2", "NeedW"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", [], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forNeedW", ["NeedW"], true)],
      [("empty", ["NeedV2", "NeedW"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", [], true), ("forNeedV2", ["NeedV2"], true), ("forNeedW", ["NeedW"], true)],
      [("empty", ["NeedV1", "NeedW"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", [], true), ("forNeedW", ["NeedW"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forNeedW", [], true)],
      [("match", ["J"], true), ("matchOutOther", [], true), ("noMatch", [], true)],
      [("empty", ["NeedNK", "NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forPinV1", ["PinV1"], true), ("forNeedNK", ["NeedNK"], true), ("forPinNK", ["PinNK"], true)],
      [("empty", ["NeedNK", "NeedV1", "NeedV2"], true), ("forJ", [], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forPinV1", ["PinV1"], true), ("forNeedNK", ["NeedNK"], true), ("forPinNK", ["PinNK"], true)],
      [("empty", ["NeedNK", "NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", [], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forPinV1", ["PinV1"], true), ("forNeedNK", ["NeedNK"], true), ("forPinNK", ["PinNK"], true)],
      [("empty", ["NeedNK", "NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", [], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forPinV1", ["PinV1"], true), ("forNeedNK", ["NeedNK"], true), ("forPinNK", ["PinNK"], true)],
      [("empty", ["NeedNK", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", [], true), ("forNeedV2", ["NeedV2"], true), ("forPinV1", ["PinV1"], true), ("forNeedNK", ["NeedNK"], true), ("forPinNK", ["PinNK"], true)],
      [("empty", ["NeedNK", "NeedV1"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", [], true), ("forPinV1", ["PinV1"], true), ("forNeedNK", ["NeedNK"], true), ("forPinNK", ["PinNK"], true)],
      [("empty", ["NeedNK", "NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forPinV1", [], true), ("forNeedNK", ["NeedNK"], true), ("forPinNK", ["PinNK"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forPinV1", ["PinV1"], true), ("forNeedNK", [], true), ("forPinNK", ["PinNK"], true)],
      [("empty", ["NeedNK", "NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forPinV1", ["PinV1"], true), ("forNeedNK", ["NeedNK"], true), ("forPinNK", [], true)],
      [("match", ["J"], true), ("matchOutOther", [], true), ("noMatch", [], true)],
      [("empty", ["NeedC", "NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forPinV1", ["PinV1"], true), ("forNeedC", ["NeedC"], true), ("forPinC", ["PinC"], true)],
      [("empty", ["NeedC", "NeedV1", "NeedV2"], true), ("forJ", [], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forPinV1", ["PinV1"], true), ("forNeedC", ["NeedC"], true), ("forPinC", ["PinC"], true)],
      [("empty", ["NeedC", "NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", [], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forPinV1", ["PinV1"], true), ("forNeedC", ["NeedC"], true), ("forPinC", ["PinC"], true)],
      [("empty", ["NeedC", "NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", [], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forPinV1", ["PinV1"], true), ("forNeedC", ["NeedC"], true), ("forPinC", ["PinC"], true)],
      [("empty", ["NeedC", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", [], true), ("forNeedV2", ["NeedV2"], true), ("forPinV1", ["PinV1"], true), ("forNeedC", ["NeedC"], true), ("forPinC", ["PinC"], true)],
      [("empty", ["NeedC", "NeedV1"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", [], true), ("forPinV1", ["PinV1"], true), ("forNeedC", ["NeedC"], true), ("forPinC", ["PinC"], true)],
      [("empty", ["NeedC", "NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forPinV1", [], true), ("forNeedC", ["NeedC"], true), ("forPinC", ["PinC"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forPinV1", ["PinV1"], true), ("forNeedC", [], true), ("forPinC", ["PinC"], true)],
      [("empty", ["NeedC", "NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forPinV1", ["PinV1"], true), ("forNeedC", ["NeedC"], true), ("forPinC", [], true)]] := by
  native_decide

example : controls.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

/-- The 31.3.1 model check's codes per check-only model. -/
private def modelCheck : String := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/model-check.json"

private def kernelClasses : Option (List (String × List String)) := do
  let checks ← ((Json.parse modelCheck).toOption >>= (·.getObjValAs? (Array Json) "checks" |>.toOption))
  let classes ← checks.toList.mapM fun check => do
    let model ← (check.getObjValAs? String "model").toOption
    let codes ← (check.getObjValAs? (Array String) "codes").toOption
    pure ((model.dropEnd 5).toString, codes.toList)
  pure (classes.filter (·.1.endsWith "Idx"))

private def checkOnly : List (String × String) := [
  ("JOCU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JOCU-without-R1Idx.json"),
  ("JOCU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JOCU-without-R2Idx.json"),
  ("JOCU-without-NIdx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JOCU-without-NIdx.json"),
  ("JONWU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JONWU-without-R1Idx.json"),
  ("JONWU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JONWU-without-R2Idx.json"),
  ("JONWU-without-NIdx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JONWU-without-NIdx.json"),
  ("JONKU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JONKU-without-R1Idx.json"),
  ("JONKU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JONKU-without-R2Idx.json"),
  ("JONKU-without-NIdx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JONKU-without-NIdx.json"),
  ("JOCEqU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JOCEqU-without-R1Idx.json"),
  ("JOCEqU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JOCEqU-without-R2Idx.json"),
  ("JOCEqU-without-NIdx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/JOCEqU-without-NIdx.json")]

/-- The classes Lean's reader gives a model's rules, each once, in first-refusal order. -/
private def leanClasses : Option (List (String × List String)) :=
  checkOnly.mapM fun (name, text) => do
    let dm ← ((parseModelJson text).bind (readModel ·)).toOption
    let language ← Language.ofCode? dm.conditionLanguage
    let classes := dm.rules.flatMap fun rule => match checkValidationRule dm language rule with
      | .ok _ => []
      | .error refusal => if refusal.kernelClasses.isEmpty then [refusal.detail] else refusal.kernelClasses
    pure (name, classes.eraseDups)

/-- Removing the error side's index draws `MVK_ERROR_FIELD_NO_INDEX`, and the partner's `MVK_NO_WILDCARD`,
under every control, and removing `N`'s draws nothing. -/
example : (do
    let kernel ← kernelClasses
    let lean ← leanClasses
    pure (kernel.length, (kernel.zip lean).all fun ((k, kc), (l, lc)) => k == l && kc == lc)) =
    some (12, true) := by
  native_decide

end A12Kernel.Dm.IndexJoinOutsideLocks
