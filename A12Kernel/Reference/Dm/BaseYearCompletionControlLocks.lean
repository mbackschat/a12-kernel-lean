module

public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # Separating controls for Base Year reads outside 1 to 9999 (FC2c)

The [controls capture](../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/MANIFEST.sha256)
the [separators capture](../../../evidence/kernel-31.3.1/captures/fc2c-base-year-separators-2026-11-25/MANIFEST.sha256)
and the [day-month year capture](../../../evidence/kernel-31.3.1/captures/fc2c-base-year-daymonth-year-2026-11-25/MANIFEST.sha256)
hold ten models under UTC, each turning on one Base Year reader the
[completion](../../../evidence/kernel-31.3.1/captures/fc2c-base-year-completion-2026-11-25/MANIFEST.sha256),
[bound routes](../../../evidence/kernel-31.3.1/captures/fc2b-base-year-bound-routes-2026-11-18/MANIFEST.sha256)
and [date readers](../../../evidence/kernel-31.3.1/captures/fc2b-base-year-date-readers-2026-11-18/MANIFEST.sha256)
captures measure, run at the request clock `2026-11-18T12:00:00.700Z` with `Full` a Date and `N` a Number:

| Control | Base Year | Members | Accepted |
|---|---|---|---|
| CdDate | -1 | `Full` required, `FieldFilled(Full) And AddDays(BaseYear, 1) > [Full]` | `Full=2000-06-15`: the date-typed `BaseYear` is year -1's 1 January, where reading it as `StartOfDateRange(BaseYear)` faults |
| CdFar | 1000000000 | `Full` required, `FieldFilled(Full) And [Full] < BaseYear` | `Full=2000-06-15`: the date-typed `BaseYear` is no date there, so the comparison never fires |
| CdDm | -1 | `Full` required, `FieldFilled(Full) And Date("15", "6") < [Full]` | none: the two-argument Date completes to year -1's 15 June, before every stored Date |
| CdMo | -1 | `Full` required, `FieldFilled(Full) And DifferenceInMonths(StartOfDateRange(BaseYear), Full) < 0` | none: the bound faults when the difference reads it, where its date would make the difference positive |
| CdSh | -1 | `Full` required, `FieldFilled(Full) And AddDays(Full, DayFromDate(StartOfDateRange(BaseYear))) < [Full]` | none: the shift amount's bound faults, where its day 1 would leave the comparison false |
| CdNc | -1 | `N` required, `N` computed as `DifferenceInMonths(StartOfDateRange(BaseYear), Full)` | none: the generated rule faults wherever `N` is filled, `Full` empty too |
| CdYd | -1 | `Full` and `N` required, `Full` fixed to `15.06.2000`, `N` computed as `DifferenceInYears(BaseYear, Full)` | `Full=2000-06-15,N=2001`: the date-typed `BaseYear` is the signed year -1, not its year of era 2 |
| CdPre | -1 | `N` required, `N` computed as 1 under `[Full] > EndOfDateRange(BaseYear)` | none: the precondition's bound faults wherever `N` is filled, `Full` empty too |
| CdDm0 | 0 | `Full` required, `FieldFilled(Full) And Date("15", "6") < [Full]` | every filled `Full`: under Base Year 0 the two-argument Date is no date, as a constructed year 0 is |
| CdDmY | -1 | `Full` and `N` required, `Full` fixed to `15.06.2000`, `N` computed as `DifferenceInYears(Date("15", "6"), Full)` | `Full=2000-06-15,N=2001`: the two-argument Date is year -1's 15 June, not year 2's |

A removal model drops one member of a contradictory control; each accepts a listed document, so every
member belongs to its control's explanation. -/

namespace A12Kernel.Dm.BaseYearCompletionControlLocks

open CaptureCodes

private def controls : List (String × Capture) := [
  ("CdDate",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/CdDate.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/request-CdDate.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/artifact-CdDate.json" }),
  ("CdFar",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/CdFar.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/request-CdFar.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/artifact-CdFar.json" }),
  ("CdDm",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/CdDm.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/request-CdDm.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/artifact-CdDm.json" }),
  ("CdDm-noReqFull",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/CdDm-noReqFull.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/request-CdDm-noReqFull.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/artifact-CdDm-noReqFull.json" }),
  ("CdDm-noR",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/CdDm-noR.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/request-CdDm-noR.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/artifact-CdDm-noR.json" }),
  ("CdMo",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/CdMo.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/request-CdMo.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/artifact-CdMo.json" }),
  ("CdMo-noReqFull",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/CdMo-noReqFull.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/request-CdMo-noReqFull.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/artifact-CdMo-noReqFull.json" }),
  ("CdMo-noR",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/CdMo-noR.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/request-CdMo-noR.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/artifact-CdMo-noR.json" }),
  ("CdSh",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/CdSh.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/request-CdSh.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/artifact-CdSh.json" }),
  ("CdSh-noReqFull",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/CdSh-noReqFull.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/request-CdSh-noReqFull.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/artifact-CdSh-noReqFull.json" }),
  ("CdSh-noR",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/CdSh-noR.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/request-CdSh-noR.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/artifact-CdSh-noR.json" }),
  ("CdNc",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/CdNc.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/request-CdNc.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/artifact-CdNc.json" }),
  ("CdNc-noReqN",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/CdNc-noReqN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/request-CdNc-noReqN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/artifact-CdNc-noReqN.json" }),
  ("CdNc-noCN",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/CdNc-noCN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/request-CdNc-noCN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/artifact-CdNc-noCN.json" }),
  ("CdYd",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-separators-2026-11-25/CdYd.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-separators-2026-11-25/request-CdYd.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-separators-2026-11-25/artifact-CdYd.json" }),
  ("CdPre",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-separators-2026-11-25/CdPre.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-separators-2026-11-25/request-CdPre.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-separators-2026-11-25/artifact-CdPre.json" }),
  ("CdPre-noReqN",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-separators-2026-11-25/CdPre-noReqN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-separators-2026-11-25/request-CdPre-noReqN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-separators-2026-11-25/artifact-CdPre-noReqN.json" }),
  ("CdPre-noCN",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-separators-2026-11-25/CdPre-noCN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-separators-2026-11-25/request-CdPre-noCN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-separators-2026-11-25/artifact-CdPre-noCN.json" }),
  ("CdDm0",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-separators-2026-11-25/CdDm0.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-separators-2026-11-25/request-CdDm0.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-separators-2026-11-25/artifact-CdDm0.json" }),
  ("CdDm0-noReqFull",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-separators-2026-11-25/CdDm0-noReqFull.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-separators-2026-11-25/request-CdDm0-noReqFull.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-separators-2026-11-25/artifact-CdDm0-noReqFull.json" }),
  ("CdDm0-noR",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-separators-2026-11-25/CdDm0-noR.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-separators-2026-11-25/request-CdDm0-noR.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-separators-2026-11-25/artifact-CdDm0-noR.json" }),
  ("CdDmY",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-daymonth-year-2026-11-25/CdDmY.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-daymonth-year-2026-11-25/request-CdDmY.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-base-year-daymonth-year-2026-11-25/artifact-CdDmY.json" })]

/-- Per control, the rows whose Kernel run reports no message, `none` where Lean's codes differ from the
Kernel's on any row. -/
private def accepted (c : Capture) : Option (List String) := do
  let rows ← codeRows c
  if !rows.all fun (_, kernel, lean) => kernel == lean then none
  pure (rows.filterMap fun (name, kernel, _) => if kernel.isEmpty then some name else none)

/-- Lean's validation codes equal the Kernel's on every row of every control, and the rows accepted are the
measured ones. A reached faulting read draws its rule's or computation's own code, which Lean reaches as
well. -/
example : controls.map (fun (name, c) => (name, accepted c)) = [
    ("CdDate", ["Full=2000-06-15"]),
    ("CdFar", ["Full=2000-06-15"]),
    ("CdDm", []),
    ("CdDm-noReqFull", ["empty"]),
    ("CdDm-noR", ["Full=2000-06-15"]),
    ("CdMo", []),
    ("CdMo-noReqFull", ["empty"]),
    ("CdMo-noR", ["Full=2000-06-15"]),
    ("CdSh", []),
    ("CdSh-noReqFull", ["empty"]),
    ("CdSh-noR", ["Full=2000-06-15"]),
    ("CdNc", []),
    ("CdNc-noReqN", ["empty", "Full=2000-06-15"]),
    ("CdNc-noCN", ["N=0", "N=24017", "Full=2000-06-15,N=0", "Full=2000-06-15,N=24017"]),
    ("CdYd", ["Full=2000-06-15,N=2001"]),
    ("CdPre", []),
    ("CdPre-noReqN", ["empty", "Full=2000-06-15", "Full=2000-06-16"]),
    ("CdPre-noCN", ["N=1", "N=1998", "N=2001", "Full=2000-06-15,N=1", "Full=2000-06-15,N=1998",
      "Full=2000-06-15,N=2001", "Full=2000-06-16,N=1", "Full=2000-06-16,N=1998", "Full=2000-06-16,N=2001"]),
    ("CdDm0", ["Full=2000-06-15", "Full=2000-06-16"]),
    ("CdDm0-noReqFull", ["empty", "Full=2000-06-15", "Full=2000-06-16"]),
    ("CdDm0-noR", ["Full=2000-06-15", "Full=2000-06-16"]),
    ("CdDmY", ["Full=2000-06-15,N=2001"])].map
      fun (name, rows) => (name, some rows) := by
  native_decide

/-- Lean's computed outcomes and formal-error channel equal the Kernel's on every row of every control. -/
example : controls.all fun (_, c) => ComputeCapture.agreed c.model c.request c.artifact := by
  native_decide

end A12Kernel.Dm.BaseYearCompletionControlLocks
