module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes
public import A12Kernel.Reference.Dm.CheckOnlyClasses
public meta import A12Kernel.Reference.Dm.CheckOnlyClasses

@[expose] public section

/-! # FC3c's keyed Time, Date Range, temporal-function and scalar-function reads

The [temporal capture](../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/MANIFEST.sha256) reads cells of a String-keyed repeatable `R` below a non-repeatable root `P`
by the literal key `"a"`: a Date `D` under `DayFromDate`, `YearFromDate` and `AddDays` against the root Date `W`, the
last also by the root field key `Q`; a Time `T` under `==`, `<` and `HoursFromTime`; a Date Range `DR` under
`DateRangesOverlap` with the root range `A`; a day-optional Date `PD` under `ValueAsDate`; and a bounded Number `Mo` as
the month of `Invalid(Date(…))`. Every rule in `P` reports on a String `Z`. Its controls force each leaf with a pin of
the same cell beside `C`, `FieldNotFilled` of it, and pins or presence of the root operand; `ZOff` forbids `Z`.

Each row's Kernel codes are compared with Lean's formal findings, the index preliminary's generated
findings and the authored rules' messages, and its acceptance under both relations with
`sampleAcceptance`'s. -/

namespace A12Kernel.Dm.IndexKeyedTemporalLocks

open Lean CaptureCodes CheckOnlyClasses

private def captures : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTDay.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTDay.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTDay.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTDay0.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTDay0.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTDay0.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTYear.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTYear.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTYear.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTAdd.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTAdd.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTAdd.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTTimeEq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTTimeEq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTTimeEq.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTTimeLt.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTTimeLt.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTTimeLt.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTHours.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTHours.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTHours.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTOverlap.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTOverlap.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTOverlap.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTVad.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTVad.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTVad.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTInvalid.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTInvalid.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTInvalid.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTAddQ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTAddQ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTAddQ.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTDayU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTDayU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTDayU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTDayU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTDayU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTDayU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTDayU-without-PinD.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTDayU-without-PinD.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTDayU-without-PinD.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTDayU-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTDayU-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTDayU-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTDayU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTDayU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTDayU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTYearU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTYearU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTYearU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTYearU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTYearU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTYearU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTYearU-without-PinD.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTYearU-without-PinD.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTYearU-without-PinD.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTYearU-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTYearU-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTYearU-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTYearU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTYearU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTYearU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTAddU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTAddU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTAddU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTAddU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTAddU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTAddU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTAddU-without-PinW.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTAddU-without-PinW.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTAddU-without-PinW.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTAddU-without-PinD.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTAddU-without-PinD.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTAddU-without-PinD.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTAddU-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTAddU-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTAddU-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTAddU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTAddU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTAddU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTTimeEqU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTTimeEqU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTTimeEqU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTTimeEqU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTTimeEqU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTTimeEqU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTTimeEqU-without-PinT.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTTimeEqU-without-PinT.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTTimeEqU-without-PinT.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTTimeEqU-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTTimeEqU-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTTimeEqU-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTTimeEqU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTTimeEqU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTTimeEqU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTTimeLtU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTTimeLtU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTTimeLtU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTTimeLtU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTTimeLtU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTTimeLtU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTTimeLtU-without-PinT.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTTimeLtU-without-PinT.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTTimeLtU-without-PinT.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTTimeLtU-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTTimeLtU-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTTimeLtU-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTTimeLtU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTTimeLtU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTTimeLtU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTHoursU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTHoursU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTHoursU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTHoursU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTHoursU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTHoursU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTHoursU-without-PinT.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTHoursU-without-PinT.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTHoursU-without-PinT.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTHoursU-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTHoursU-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTHoursU-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTHoursU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTHoursU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTHoursU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTOverlapU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTOverlapU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTOverlapU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTOverlapU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTOverlapU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTOverlapU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTOverlapU-without-PinDR.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTOverlapU-without-PinDR.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTOverlapU-without-PinDR.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTOverlapU-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTOverlapU-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTOverlapU-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTOverlapU-without-NeedA.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTOverlapU-without-NeedA.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTOverlapU-without-NeedA.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTOverlapU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTOverlapU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTOverlapU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTVadU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTVadU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTVadU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTVadU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTVadU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTVadU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTVadU-without-PinL.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTVadU-without-PinL.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTVadU-without-PinL.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTVadU-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTVadU-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTVadU-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTVadU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTVadU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTVadU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTInvalidU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTInvalidU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTInvalidU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTInvalidU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTInvalidU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTInvalidU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTInvalidU-without-PinMo.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTInvalidU-without-PinMo.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTInvalidU-without-PinMo.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTInvalidU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/request-KTInvalidU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/artifact-KTInvalidU-without-ZOff.json" } ]

/-- An empty cell, a key no row carries, an unmatched `Q` and an absent `R` are not given: no temporal comparison or
function over them fires, but `DayFromDate` reads them as `0`, and `Invalid(Date(…))` over an absent month fires,
even in a `P` holding nothing; each control rejects every row, and each removal accepts the rows only that rule
rejects. -/
example : captures.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("empty", [], true), ("full", ["J"], true), ("other", [], true), ("aEmpty", [], true), ("noMatch", [], true), ("noGroup", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("qOther", ["J"], true), ("rootEmpty", ["J"], true)],
      [("empty", [], true), ("full", [], true), ("other", [], true), ("aEmpty", ["J"], true), ("noMatch", ["J"], true), ("noGroup", ["J"], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("qOther", [], true), ("rootEmpty", [], true)],
      [("empty", [], true), ("full", ["J"], true), ("other", [], true), ("aEmpty", [], true), ("noMatch", [], true), ("noGroup", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("qOther", ["J"], true), ("rootEmpty", ["J"], true)],
      [("empty", [], true), ("full", ["J"], true), ("other", [], true), ("aEmpty", [], true), ("noMatch", [], true), ("noGroup", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("qOther", ["J"], true), ("rootEmpty", [], true)],
      [("empty", [], true), ("full", ["J"], true), ("other", [], true), ("aEmpty", [], true), ("noMatch", [], true), ("noGroup", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("qOther", ["J"], true), ("rootEmpty", ["J"], true)],
      [("empty", [], true), ("full", ["J"], true), ("other", [], true), ("aEmpty", [], true), ("noMatch", [], true), ("noGroup", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("qOther", ["J"], true), ("rootEmpty", ["J"], true)],
      [("empty", [], true), ("full", ["J"], true), ("other", [], true), ("aEmpty", [], true), ("noMatch", [], true), ("noGroup", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("qOther", ["J"], true), ("rootEmpty", ["J"], true)],
      [("empty", [], true), ("full", ["J"], true), ("other", [], true), ("aEmpty", [], true), ("noMatch", [], true), ("noGroup", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("qOther", ["J"], true), ("rootEmpty", [], true)],
      [("empty", [], true), ("full", ["J"], true), ("other", ["J"], true), ("aEmpty", [], true), ("noMatch", [], true), ("noGroup", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("qOther", ["J"], true), ("rootEmpty", ["J"], true)],
      [("empty", ["J"], true), ("full", ["J"], true), ("other", [], true), ("aEmpty", ["J"], true), ("noMatch", ["J"], true), ("noGroup", ["J"], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("qOther", ["J"], true), ("rootEmpty", ["J"], true)],
      [("empty", [], true), ("full", ["J"], true), ("other", [], true), ("aEmpty", [], true), ("noMatch", [], true), ("noGroup", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("qOther", [], true), ("rootEmpty", [], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinD", ["PinD"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", [], true), ("forPinD", ["PinD"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinD", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forPinD", ["PinD"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinD", ["PinD"], true), ("forZOff", [], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinD", ["PinD"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", [], true), ("forPinD", ["PinD"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinD", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forPinD", ["PinD"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinD", ["PinD"], true), ("forZOff", [], true)],
      [("empty", ["C", "PinW"], true), ("forJ", ["J"], true), ("forPinW", ["PinW"], true), ("forPinD", ["PinD"], true), ("forC", ["C"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C", "PinW"], true), ("forJ", [], true), ("forPinW", ["PinW"], true), ("forPinD", ["PinD"], true), ("forC", ["C"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinW", [], true), ("forPinD", ["PinD"], true), ("forC", ["C"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C", "PinW"], true), ("forJ", ["J"], true), ("forPinW", ["PinW"], true), ("forPinD", [], true), ("forC", ["C"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["PinW"], true), ("forJ", ["J"], true), ("forPinW", ["PinW"], true), ("forPinD", ["PinD"], true), ("forC", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C", "PinW"], true), ("forJ", ["J"], true), ("forPinW", ["PinW"], true), ("forPinD", ["PinD"], true), ("forC", ["C"], true), ("forZOff", [], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinT", ["PinT"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", [], true), ("forPinT", ["PinT"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinT", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forPinT", ["PinT"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinT", ["PinT"], true), ("forZOff", [], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinT", ["PinT"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", [], true), ("forPinT", ["PinT"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinT", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forPinT", ["PinT"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinT", ["PinT"], true), ("forZOff", [], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinT", ["PinT"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", [], true), ("forPinT", ["PinT"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinT", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forPinT", ["PinT"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinT", ["PinT"], true), ("forZOff", [], true)],
      [("empty", ["C", "NeedA"], true), ("forJ", ["J"], true), ("forPinDR", ["PinDR"], true), ("forC", ["C"], true), ("forNeedA", ["NeedA"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C", "NeedA"], true), ("forJ", [], true), ("forPinDR", ["PinDR"], true), ("forC", ["C"], true), ("forNeedA", ["NeedA"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C", "NeedA"], true), ("forJ", ["J"], true), ("forPinDR", [], true), ("forC", ["C"], true), ("forNeedA", ["NeedA"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["NeedA"], true), ("forJ", ["J"], true), ("forPinDR", ["PinDR"], true), ("forC", [], true), ("forNeedA", ["NeedA"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinDR", ["PinDR"], true), ("forC", ["C"], true), ("forNeedA", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C", "NeedA"], true), ("forJ", ["J"], true), ("forPinDR", ["PinDR"], true), ("forC", ["C"], true), ("forNeedA", ["NeedA"], true), ("forZOff", [], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinL", ["PinL"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", [], true), ("forPinL", ["PinL"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinL", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forPinL", ["PinL"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinL", ["PinL"], true), ("forZOff", [], true)],
      [("empty", ["J"], true), ("forJ", ["J"], true), ("forPinMo", ["PinMo"], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", [], true), ("forPinMo", ["PinMo"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["J"], true), ("forJ", ["J"], true), ("forPinMo", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["J"], true), ("forJ", ["J"], true), ("forPinMo", ["PinMo"], true), ("forZOff", [], true)]] := by
  native_decide

example : captures.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

private def modelCheck : String := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/model-check.json"

private def checkOnly : List (String × String) := [
  ("KTDayU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTDayU-without-Idx.json"),
  ("KTYearU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTYearU-without-Idx.json"),
  ("KTAddU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTAddU-without-Idx.json"),
  ("KTTimeEqU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTTimeEqU-without-Idx.json"),
  ("KTTimeLtU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTTimeLtU-without-Idx.json"),
  ("KTHoursU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTHoursU-without-Idx.json"),
  ("KTOverlapU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTOverlapU-without-Idx.json"),
  ("KTVadU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTVadU-without-Idx.json"),
  ("KTInvalidU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-temporal-2026-12-02/KTInvalidU-without-Idx.json")]

/-- Removing the index declaration draws `MVK_NO_INDEX_FIELD` once per rule holding a keyed read. -/
example : classesAgree modelCheck checkOnly = some (9, true) := by
  native_decide

/-! ## Further scalar functions over a keyed cell

The [scalar capture](../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/MANIFEST.sha256) reads a Number `N` under `AbsValue` and beside the root Number `M` under
operand-list `Max`, a bounded Number `H` as the hour of `Time(…)`, a Date `D` under operand-list `Min` with a constant,
and a Date Range `DR` under `AtLeastOneDateRangeOverlaps` against the root ranges `A` and `B`, each keyed `"a"`. Its
controls pin the cell beside `C`, `FieldNotFilled` of it, and `KXOverlapsU` asks `A` and pins `DR` to it. -/

private def scalars : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXAbs.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/request-KXAbs.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/artifact-KXAbs.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXAbs0.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/request-KXAbs0.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/artifact-KXAbs0.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXTime.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/request-KXTime.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/artifact-KXTime.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXMin.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/request-KXMin.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/artifact-KXMin.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXMax.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/request-KXMax.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/artifact-KXMax.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXOverlaps.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/request-KXOverlaps.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/artifact-KXOverlaps.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXAbsU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/request-KXAbsU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/artifact-KXAbsU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXAbsU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/request-KXAbsU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/artifact-KXAbsU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXAbsU-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/request-KXAbsU-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/artifact-KXAbsU-without-PinN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXAbsU-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/request-KXAbsU-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/artifact-KXAbsU-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXAbsU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/request-KXAbsU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/artifact-KXAbsU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXTimeU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/request-KXTimeU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/artifact-KXTimeU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXTimeU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/request-KXTimeU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/artifact-KXTimeU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXTimeU-without-PinH.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/request-KXTimeU-without-PinH.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/artifact-KXTimeU-without-PinH.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXTimeU-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/request-KXTimeU-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/artifact-KXTimeU-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXTimeU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/request-KXTimeU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/artifact-KXTimeU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXMinU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/request-KXMinU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/artifact-KXMinU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXMinU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/request-KXMinU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/artifact-KXMinU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXMinU-without-PinD.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/request-KXMinU-without-PinD.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/artifact-KXMinU-without-PinD.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXMinU-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/request-KXMinU-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/artifact-KXMinU-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXMinU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/request-KXMinU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/artifact-KXMinU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXMaxU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/request-KXMaxU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/artifact-KXMaxU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXMaxU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/request-KXMaxU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/artifact-KXMaxU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXMaxU-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/request-KXMaxU-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/artifact-KXMaxU-without-PinN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXMaxU-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/request-KXMaxU-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/artifact-KXMaxU-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXMaxU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/request-KXMaxU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/artifact-KXMaxU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXOverlapsU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/request-KXOverlapsU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/artifact-KXOverlapsU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXOverlapsU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/request-KXOverlapsU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/artifact-KXOverlapsU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXOverlapsU-without-PinDR.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/request-KXOverlapsU-without-PinDR.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/artifact-KXOverlapsU-without-PinDR.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXOverlapsU-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/request-KXOverlapsU-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/artifact-KXOverlapsU-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXOverlapsU-without-NeedA.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/request-KXOverlapsU-without-NeedA.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/artifact-KXOverlapsU-without-NeedA.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXOverlapsU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/request-KXOverlapsU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/artifact-KXOverlapsU-without-ZOff.json" } ]

/-- `AbsValue` reads a cell selecting nothing as `0`, and operand-list `Max` reads an empty operand as `0`, so
`Max(-7, empty) > -1` fires; the other functions over such a cell do not fire; each control rejects every row, and each
removal accepts the rows only that rule rejects. -/
example : scalars.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("empty", [], true), ("full", ["J"], true), ("other", [], true), ("aEmpty", [], true), ("noMatch", [], true), ("noGroup", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("rootEmpty", ["J"], true)],
      [("empty", [], true), ("full", [], true), ("other", [], true), ("aEmpty", ["J"], true), ("noMatch", ["J"], true), ("noGroup", ["J"], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("rootEmpty", [], true)],
      [("empty", [], true), ("full", ["J"], true), ("other", [], true), ("aEmpty", [], true), ("noMatch", [], true), ("noGroup", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("rootEmpty", ["J"], true)],
      [("empty", [], true), ("full", ["J"], true), ("other", [], true), ("aEmpty", [], true), ("noMatch", [], true), ("noGroup", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("rootEmpty", ["J"], true)],
      [("empty", [], true), ("full", ["J"], true), ("other", ["J"], true), ("aEmpty", ["J"], true), ("noMatch", ["J"], true), ("noGroup", ["J"], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("rootEmpty", ["J"], true)],
      [("empty", [], true), ("full", ["J"], true), ("other", [], true), ("aEmpty", [], true), ("noMatch", [], true), ("noGroup", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("rootEmpty", [], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", [], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinN", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", [], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinH", ["PinH"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", [], true), ("forPinH", ["PinH"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinH", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forPinH", ["PinH"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinH", ["PinH"], true), ("forZOff", [], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinD", ["PinD"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", [], true), ("forPinD", ["PinD"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinD", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forPinD", ["PinD"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinD", ["PinD"], true), ("forZOff", [], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", [], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinN", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", [], true)],
      [("empty", ["C", "NeedA"], true), ("forJ", ["J"], true), ("forPinDR", ["PinDR"], true), ("forC", ["C"], true), ("forNeedA", ["NeedA"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C", "NeedA"], true), ("forJ", [], true), ("forPinDR", ["PinDR"], true), ("forC", ["C"], true), ("forNeedA", ["NeedA"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C", "NeedA"], true), ("forJ", ["J"], true), ("forPinDR", [], true), ("forC", ["C"], true), ("forNeedA", ["NeedA"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["NeedA"], true), ("forJ", ["J"], true), ("forPinDR", ["PinDR"], true), ("forC", [], true), ("forNeedA", ["NeedA"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinDR", ["PinDR"], true), ("forC", ["C"], true), ("forNeedA", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C", "NeedA"], true), ("forJ", ["J"], true), ("forPinDR", ["PinDR"], true), ("forC", ["C"], true), ("forNeedA", ["NeedA"], true), ("forZOff", [], true)]] := by
  native_decide

example : scalars.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

private def scalarModelCheck : String := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/model-check.json"

private def scalarCheckOnly : List (String × String) := [
  ("KXAbsU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXAbsU-without-Idx.json"),
  ("KXTimeU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXTimeU-without-Idx.json"),
  ("KXMinU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXMinU-without-Idx.json"),
  ("KXMaxU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXMaxU-without-Idx.json"),
  ("KXOverlapsU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-scalars-2026-12-02/KXOverlapsU-without-Idx.json")]

example : classesAgree scalarModelCheck scalarCheckOnly = some (5, true) := by
  native_decide

end A12Kernel.Dm.IndexKeyedTemporalLocks
