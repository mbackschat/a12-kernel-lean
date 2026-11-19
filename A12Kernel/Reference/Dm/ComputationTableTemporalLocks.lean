module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.ComputationTableControlLocks
public meta import A12Kernel.Reference.Dm.ComputationTableControlLocks
public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # The computation-table controls over dates and times

The [temporal capture](../../../evidence/kernel-31.3.1/captures/fc1b-table-temporal-2026-11-15/MANIFEST.sha256)
runs FC1b's `temporal` controls under `Europe/Berlin` at the request clock `2026-11-14T23:30:00.700Z`, whose
model-zone day is 15 November 2026. Each table follows the
[control capture](../../../evidence/kernel-31.3.1/captures/q3b-controls-2026-11-14)'s probe layout, a Number
target computing its alternative's number:

| Table | Alternatives | What it separates |
|---|---|---|
| `Day` | `[D] <= Today`, `[D] >= "15.11.2026"` | an overlap only where `Today` is the model-zone day |
| `Now` | `[DT1] < Now`, `[DT1] >= Now` | a stored wall time against the request instant |
| `Shift` | `AddYears(D, 292276970)` against `[D]` | an abort where the shift leaves the millisecond range |
| `Ctor` | `Date(Dd, "08", …)` of that shifted year against `[D]`, behind `[D] <= "17.08.2024"` | an abort where the constructed midnight leaves it, the shift itself in range |
| `Unreal` | `Date(Dd, "02", YearFromDate(D))` against `[D]` | no abort at an unreal day: it falls through |
| `ERead` | the Date `E`, computed `AddDays(D, 1)`, against `"01.03.2024"` | an abort where `E`'s year leaves its format |
| `TmRead` | the Time `Tm`, computed `Time(H)`, against `"12:00:00"` | a computed Time target read back |
| `DtRead` | the DateTime `Dt`, a copy of `DT1`, against a date-time constant | a computed DateTime target read back |
| `RgRead` | `StartOfDateRange(Rg)`, `Rg` a copy of the DateRange `R1` | an abort only at an inverted range, which validation flags |
| `YlRead` | `YearFromDate(Yl)` against 2024 and 2025, `Yl` computed `AddDays(Ys, 1)` in `dd.MM.` under Base Year 2024 | the stored yearless text read back in the Base Year, never the expression's year |

The documents Q3 searches are those full validation leaves without a finding: every `QTemporal` row but the one
holding the inverted range, and every `QTemporalBy` row. Every row agrees with the Kernel's computed outcomes
and formal-error channel on both strategies, in the request's world, and with its validation codes; each
answer is then judged by Lean alone over the same run of the model. -/

namespace A12Kernel.Dm.ComputationTableTemporalLocks

open Lean SampleAcceptanceCapture ComputeCapture ComputationTableControlLocks CaptureCodes

/-- Per request row in order, whether Lean's full validation codes equal the Kernel's, and whether the row
draws none: the second is Q3's searched documents. -/
private def searchedFlags (modelText requestText artifactText : String) : Option (List (Bool × Bool)) := do
  let dm ← ((parseModelJson modelText).bind (readModel ·)).toOption
  let request ← (Json.parse requestText).toOption
  let artifact ← (Json.parse artifactText).toOption
  let world ← requestWorld request
  let requested ← (request.getObjValAs? (Array Json) "rows").toOption
  let observed ← (artifact.getObjValAs? (Array Json) "rows").toOption
  let sort (codes : List String) := (codes.toArray.qsort (· < ·)).toList
  let codes := CaptureCodes.prepareCodes world dm
  requested.toList.mapM fun row => do
    let name ← (row.getObjValAs? String "name").toOption
    let doc ← (row.getObjVal? "documentInline").toOption
    let kernelRow ← observed.find? fun o => (o.getObjValAs? String "name").toOption == some name
    let kernel := sort (← CaptureCodes.kernelCodes kernelRow)
    pure (kernel == sort (← codes.bind (·.codes doc)), kernel.isEmpty)

/-- Each table's answers over the searched documents and whether its target follows its scan on every
document, from one agreeing run; `none` unless every row's codes agree. -/
private def tableAnswers (modelText requestText artifactText : String) (tables : List String) :
    Option (List (Answers × Bool)) := do
  let all ← agreedOutcomes modelText requestText artifactText
  let flags ← searchedFlags modelText requestText artifactText
  if !flags.all (·.1) then none
  let searched := (all.zip flags).filterMap fun (o, _, s) => if s then some o else none
  tables.mapM fun t => do pure (← answersOver searched t, ← followsScanOver all t)

private def temporal : Option (List (Answers × Bool)) :=
  tableAnswers
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-temporal-2026-11-15/QTemporal.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-temporal-2026-11-15/request-QTemporal.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-temporal-2026-11-15/artifact-QTemporal.json")
    ["Day", "Now", "Shift", "Ctor", "Unreal", "ERead", "TmRead", "DtRead", "RgRead"]

/-- `QTemporal.json` agrees with the Kernel on every row; `Day` overlaps at the model-zone day; `Shift` and
`Ctor` abort where their Date leaves the runtime range while `Unreal` falls through at an unreal day; `ERead`
aborts where `E`'s rejected year-10000 attempt poisons it; the computed Time, DateTime and DateRange targets
read back; and `RgRead`'s abort at the inverted range leaves with validation's finding. -/
example : temporal == some ([
    { guarded := true, selected := [true, true], overlap := true, gap := true, aborts := false },
    { guarded := true, selected := [true, true], overlap := false, gap := true, aborts := false },
    { guarded := true, selected := [true, false], overlap := false, gap := true, aborts := true },
    { guarded := true, selected := [true, false], overlap := false, gap := true, aborts := true },
    { guarded := true, selected := [true, true], overlap := false, gap := true, aborts := false },
    { guarded := true, selected := [true, true], overlap := false, gap := true, aborts := true },
    { guarded := true, selected := [true, true], overlap := false, gap := true, aborts := false },
    { guarded := true, selected := [true, true], overlap := false, gap := true, aborts := false },
    { guarded := true, selected := [true, true], overlap := false, gap := true, aborts := false }
    ].map (·, true)) := by
  native_decide

/-- `QTemporalBy.json` agrees with the Kernel on every row, and `YlRead` never selects 2025: the stored
`01.01.` that `31.12.` plus one day leaves reads in the Base Year. -/
example : tableAnswers
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-temporal-2026-11-15/QTemporalBy.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-temporal-2026-11-15/request-QTemporalBy.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-temporal-2026-11-15/artifact-QTemporalBy.json")
    ["YlRead"] ==
    some [({ guarded := true, selected := [true, false], overlap := false, gap := true, aborts := false }, true)] := by
  native_decide

/-- One row's computed `Due`, or `raised` where the call fails as a whole: on the Kernel's side a compute
observation that faulted, on Lean's the run's assembly fault; `none` where Lean faults otherwise or the
engines disagree. -/
private def raisedOrOutcome (dm : DmModel) (planned : PlannedComputations dm) (doc kernelRow : Json) :
    Option (String × String) := do
  if (kernelRow.getObjValAs? Bool "enginesAgree").toOption != some true then none
  let engine ← (← (kernelRow.getObjValAs? (Array Json) "engines").toOption)[0]?
  let kernel ← match engine.getObjVal? "fault" with
    | .ok fault =>
        if (fault.getObjValAs? String "observation").toOption == some "compute" then some "raised" else none
    | .error _ => (kernelOutcomes kernelRow).map fun (outcomes, _) =>
        outcomes.foldl (fun text o => text ++ o.outcome) ""
  let input ← (readDocument dm doc).toOption
  let checked ← (checkDocument planned.prepared "en_US" input.data).toOption
  let plan ← planned.plan
  let lean ← match plan.executeResult planned.world planned.prepared.patterns checked with
    | .error (.assembly _ (.duplicatePointer _)) => pure "raised"
    | .error _ => none
    | .ok _ => (leanOutcomesPlanned dm planned doc).map fun (outcomes, _) =>
        outcomes.foldl (fun text o => text ++ o.outcome) ""
  pure (kernel, lean)

private def yearlessRows (c : Capture) : Option (List (String × String × String)) := do
  let dm ← ((parseModelJson c.model).bind (readModel ·)).toOption
  let request ← (Json.parse c.request).toOption
  let observed ← ((← (Json.parse c.artifact).toOption).getObjValAs? (Array Json) "rows").toOption
  let planned ← planned? dm (← requestWorld request)
  ((← (request.getObjValAs? (Array Json) "rows").toOption).toList).mapM fun row => do
    let name ← (row.getObjValAs? String "name").toOption
    let kernelRow ← observed.find? fun o => (o.getObjValAs? String "name").toOption == some name
    let (kernel, lean) ← raisedOrOutcome dm planned (← (row.getObjVal? "documentInline").toOption) kernelRow
    pure (name, kernel, lean)

private def yearless : List Capture := [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-yearless-shift-2026-11-19/Copy.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-yearless-shift-2026-11-19/request-Copy.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-yearless-shift-2026-11-19/artifact-Copy.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-yearless-shift-2026-11-19/Next.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-yearless-shift-2026-11-19/request-Next.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-yearless-shift-2026-11-19/artifact-Next.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-yearless-shift-2026-11-19/Leap.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-yearless-shift-2026-11-19/request-Leap.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-yearless-shift-2026-11-19/artifact-Leap.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-yearless-shift-2026-11-19/LeapTwo.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-yearless-shift-2026-11-19/request-LeapTwo.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-yearless-shift-2026-11-19/artifact-LeapTwo.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-yearless-shift-2026-11-19/Full.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-yearless-shift-2026-11-19/request-Full.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc1b-yearless-shift-2026-11-19/artifact-Full.json" }]

/-- The [shifted-yearless capture](../../../evidence/kernel-31.3.1/captures/fc1b-yearless-shift-2026-11-19/MANIFEST.sha256)
computes the `MM-dd` Date `Due` from the `MM-dd` Date `Filed` under UTC and Base Year 2023, as a copy, by
`AddDays` of 1, 365 and 366, and from a full `Filed` of 2023 by `AddDays` of 1. A shifted yearless value keeps
the year it reaches, so `03-01` shifted by 365 and `02-28` by 366 reach 29 February 2024, which `Due` renders
as `02-29` and its Base Year makes unreal: both whole calls fail at assembly, and Lean's run raises its
duplicate-pointer fault on exactly those rows, agreeing with every other row's stored value. -/
example : yearless.mapM yearlessRows == some [
    [("02-28", "value 02-28", "value 02-28"), ("03-01", "value 03-01", "value 03-01"), ("12-31", "value 12-31", "value 12-31")],
    [("02-28", "value 03-01", "value 03-01"), ("03-01", "value 03-02", "value 03-02"), ("12-31", "value 01-01", "value 01-01")],
    [("02-28", "value 02-28", "value 02-28"), ("03-01", "raised", "raised"), ("12-31", "value 12-30", "value 12-30")],
    [("02-28", "raised", "raised"), ("03-01", "value 03-01", "value 03-01"), ("12-31", "value 12-31", "value 12-31")],
    [("02-28", "value 03-01", "value 03-01"), ("03-01", "value 03-02", "value 03-02"), ("12-31", "value 01-01", "value 01-01")]] := by
  native_decide

end A12Kernel.Dm.ComputationTableTemporalLocks
