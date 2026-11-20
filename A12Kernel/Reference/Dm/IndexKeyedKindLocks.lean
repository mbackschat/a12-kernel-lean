module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # FC3c's keyed reads over temporal, Boolean, Confirm, leading-zero Number and custom keys

The [keyed-kind capture](../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kinds-2026-11-20/MANIFEST.sha256) reads `/P/R/V` by literal keys and by a field-valued key `Q`
of a non-repeatable root `P` over a repeatable `R` indexed by each key kind `FC3c kinds` admits, and the
[control capture](../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/MANIFEST.sha256) builds one contradiction control per kind and a two-format
Date witness on them.

Each row's Kernel codes are compared with Lean's formal findings, the index preliminary's generated
findings and the authored rules' messages, and its acceptance under both relations with
`sampleAcceptance`'s. -/

namespace A12Kernel.Dm.IndexKeyedKindLocks

open Lean CaptureCodes

private def reads : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kinds-2026-11-20/KRBool.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kinds-2026-11-20/request-KRBool.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kinds-2026-11-20/artifact-KRBool.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kinds-2026-11-20/KRConfirm.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kinds-2026-11-20/request-KRConfirm.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kinds-2026-11-20/artifact-KRConfirm.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kinds-2026-11-20/KRCustom.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kinds-2026-11-20/request-KRCustom.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kinds-2026-11-20/artifact-KRCustom.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kinds-2026-11-20/KRDate.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kinds-2026-11-20/request-KRDate.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kinds-2026-11-20/artifact-KRDate.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kinds-2026-11-20/KRDateDots.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kinds-2026-11-20/request-KRDateDots.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kinds-2026-11-20/artifact-KRDateDots.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kinds-2026-11-20/KRDateTime.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kinds-2026-11-20/request-KRDateTime.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kinds-2026-11-20/artifact-KRDateTime.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kinds-2026-11-20/KRFrag.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kinds-2026-11-20/request-KRFrag.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kinds-2026-11-20/artifact-KRFrag.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kinds-2026-11-20/KRNumLZ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kinds-2026-11-20/request-KRNumLZ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kinds-2026-11-20/artifact-KRNumLZ.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kinds-2026-11-20/KRRange.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kinds-2026-11-20/request-KRRange.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kinds-2026-11-20/artifact-KRRange.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kinds-2026-11-20/KRTime.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kinds-2026-11-20/request-KRTime.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kinds-2026-11-20/artifact-KRTime.json" } ]

/-- A temporal key selects by stored text, so a Date field key in the other format (`FQD`) selects nothing;
a Number key allowing leading zeros by value, so each literal `7`, `007` and `7.00` selects each stored
spelling and the field keys `007`, `7` and `07` the rows `7`, `007` and `7.00` respectively; a Boolean or
Confirm key by stored text; and a custom key its registered validator rejects is never selected. -/
example : reads.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("true", ["FQ", "L1"], true), ("false", ["FQ", "L2"], true), ("both", ["FQ", "L1", "L2"], true)],
      [("true", ["FQ", "L1"], true), ("none", [], true)],
      [("ok", ["FQ", "L1"], true), ("rejected", ["customFieldType.pattern", "customFieldType.pattern"], true)],
      [("hit", ["FQ", "L1"], true), ("miss", [], true)],
      [("hit", ["FQ", "L1"], true), ("miss", [], true)],
      [("hit", ["FQ", "L1"], true), ("miss", [], true)],
      [("hit", ["FQ", "L1"], true), ("miss", [], true)],
      [("plain", ["FQ", "L1", "L2", "L3"], true), ("lz", ["FQ", "L1", "L2", "L3"], true), ("scale", ["FQ", "L1", "L2", "L3"], true)],
      [("hit", ["FQ", "L1"], true), ("miss", [], true)],
      [("hit", ["FQ", "L1"], true), ("miss", [], true)]] := by
  native_decide

example : reads.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

private def controls : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRBoolU-without-L.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/request-KRBoolU-without-L.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/artifact-KRBoolU-without-L.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRBoolU-without-NeedV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/request-KRBoolU-without-NeedV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/artifact-KRBoolU-without-NeedV.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRBoolU-without-Pin.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/request-KRBoolU-without-Pin.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/artifact-KRBoolU-without-Pin.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRBoolU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/request-KRBoolU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/artifact-KRBoolU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRConfirmU-without-L.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/request-KRConfirmU-without-L.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/artifact-KRConfirmU-without-L.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRConfirmU-without-NeedV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/request-KRConfirmU-without-NeedV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/artifact-KRConfirmU-without-NeedV.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRConfirmU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/request-KRConfirmU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/artifact-KRConfirmU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRCustomU-without-L.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/request-KRCustomU-without-L.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/artifact-KRCustomU-without-L.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRCustomU-without-NeedV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/request-KRCustomU-without-NeedV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/artifact-KRCustomU-without-NeedV.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRCustomU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/request-KRCustomU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/artifact-KRCustomU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRDateFmtS.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/request-KRDateFmtS.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/artifact-KRDateFmtS.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRDateTimeU-without-L.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/request-KRDateTimeU-without-L.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/artifact-KRDateTimeU-without-L.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRDateTimeU-without-NeedV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/request-KRDateTimeU-without-NeedV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/artifact-KRDateTimeU-without-NeedV.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRDateTimeU-without-Pin.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/request-KRDateTimeU-without-Pin.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/artifact-KRDateTimeU-without-Pin.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRDateTimeU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/request-KRDateTimeU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/artifact-KRDateTimeU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRDateU-without-L.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/request-KRDateU-without-L.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/artifact-KRDateU-without-L.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRDateU-without-NeedV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/request-KRDateU-without-NeedV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/artifact-KRDateU-without-NeedV.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRDateU-without-Pin.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/request-KRDateU-without-Pin.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/artifact-KRDateU-without-Pin.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRDateU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/request-KRDateU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/artifact-KRDateU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRFragU-without-L.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/request-KRFragU-without-L.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/artifact-KRFragU-without-L.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRFragU-without-NeedV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/request-KRFragU-without-NeedV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/artifact-KRFragU-without-NeedV.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRFragU-without-Pin.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/request-KRFragU-without-Pin.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/artifact-KRFragU-without-Pin.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRFragU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/request-KRFragU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/artifact-KRFragU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRLzU-without-L.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/request-KRLzU-without-L.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/artifact-KRLzU-without-L.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRLzU-without-NeedV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/request-KRLzU-without-NeedV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/artifact-KRLzU-without-NeedV.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRLzU-without-Pin.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/request-KRLzU-without-Pin.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/artifact-KRLzU-without-Pin.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRLzU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/request-KRLzU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/artifact-KRLzU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRRangeU-without-L.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/request-KRRangeU-without-L.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/artifact-KRRangeU-without-L.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRRangeU-without-NeedV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/request-KRRangeU-without-NeedV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/artifact-KRRangeU-without-NeedV.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRRangeU-without-Pin.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/request-KRRangeU-without-Pin.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/artifact-KRRangeU-without-Pin.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRRangeU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/request-KRRangeU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/artifact-KRRangeU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRTimeU-without-L.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/request-KRTimeU-without-L.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/artifact-KRTimeU-without-L.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRTimeU-without-NeedV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/request-KRTimeU-without-NeedV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/artifact-KRTimeU-without-NeedV.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRTimeU-without-Pin.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/request-KRTimeU-without-Pin.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/artifact-KRTimeU-without-Pin.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRTimeU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/request-KRTimeU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/artifact-KRTimeU.json" } ]

/-- Each `U` control holds every filled key at its literal's value, by a pin, by the Confirm domain for
`KRConfirmU` or by the registered pattern for `KRCustomU`, and asks a filled `V`, so the keyed read
selects that row and rejects every document, `KRLzU`'s `007` included; `KRDateFmtS` accepts one day stored in
two formats, which never select each other. Each single removal accepts a row. -/
example : controls.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("empty", ["NeedV"], true), ("hit", [], true), ("other", ["Pin"], true)],
      [("empty", [], true), ("hit", ["L"], true), ("other", ["Pin"], true)],
      [("empty", ["NeedV"], true), ("hit", ["L"], true), ("other", [], true)],
      [("empty", ["NeedV"], true), ("hit", ["L"], true), ("other", ["Pin"], true)],
      [("empty", ["NeedV"], true), ("hit", [], true), ("other", ["mandatoryField"], true)],
      [("empty", [], true), ("hit", ["L"], true), ("other", ["mandatoryField"], true)],
      [("empty", ["NeedV"], true), ("hit", ["L"], true), ("other", ["mandatoryField"], true)],
      [("empty", ["NeedV"], true), ("hit", [], true), ("other", ["customFieldType.pattern"], true)],
      [("empty", [], true), ("hit", ["L"], true), ("other", ["customFieldType.pattern"], true)],
      [("empty", ["NeedV"], true), ("hit", ["L"], true), ("other", ["customFieldType.pattern"], true)],
      [("sameDay", [], true)],
      [("empty", ["NeedV"], true), ("hit", [], true), ("other", ["Pin"], true)],
      [("empty", [], true), ("hit", ["L"], true), ("other", ["Pin"], true)],
      [("empty", ["NeedV"], true), ("hit", ["L"], true), ("other", [], true)],
      [("empty", ["NeedV"], true), ("hit", ["L"], true), ("other", ["Pin"], true)],
      [("empty", ["NeedV"], true), ("hit", [], true), ("other", ["Pin"], true)],
      [("empty", [], true), ("hit", ["L"], true), ("other", ["Pin"], true)],
      [("empty", ["NeedV"], true), ("hit", ["L"], true), ("other", [], true)],
      [("empty", ["NeedV"], true), ("hit", ["L"], true), ("other", ["Pin"], true)],
      [("empty", ["NeedV"], true), ("hit", [], true), ("other", ["Pin"], true)],
      [("empty", [], true), ("hit", ["L"], true), ("other", ["Pin"], true)],
      [("empty", ["NeedV"], true), ("hit", ["L"], true), ("other", [], true)],
      [("empty", ["NeedV"], true), ("hit", ["L"], true), ("other", ["Pin"], true)],
      [("empty", ["NeedV"], true), ("hit", [], true), ("lz", [], true), ("other", ["Pin"], true)],
      [("empty", [], true), ("hit", ["L"], true), ("lz", ["L"], true), ("other", ["Pin"], true)],
      [("empty", ["NeedV"], true), ("hit", ["L"], true), ("lz", ["L"], true), ("other", [], true)],
      [("empty", ["NeedV"], true), ("hit", ["L"], true), ("lz", ["L"], true), ("other", ["Pin"], true)],
      [("empty", ["NeedV"], true), ("hit", [], true), ("other", ["Pin"], true)],
      [("empty", [], true), ("hit", ["L"], true), ("other", ["Pin"], true)],
      [("empty", ["NeedV"], true), ("hit", ["L"], true), ("other", [], true)],
      [("empty", ["NeedV"], true), ("hit", ["L"], true), ("other", ["Pin"], true)],
      [("empty", ["NeedV"], true), ("hit", [], true), ("other", ["Pin"], true)],
      [("empty", [], true), ("hit", ["L"], true), ("other", ["Pin"], true)],
      [("empty", ["NeedV"], true), ("hit", ["L"], true), ("other", [], true)],
      [("empty", ["NeedV"], true), ("hit", ["L"], true), ("other", ["Pin"], true)]] := by
  native_decide

example : controls.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

end A12Kernel.Dm.IndexKeyedKindLocks
