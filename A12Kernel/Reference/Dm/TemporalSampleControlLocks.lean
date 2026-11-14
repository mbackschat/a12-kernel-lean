module

public import A12Kernel.Reference.Dm.TemporalDomainLocks
public meta import A12Kernel.Reference.Dm.TemporalDomainLocks

@[expose] public section

/-! # Separating controls for samples of temporal models (FC2)

The [controls capture](../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/MANIFEST.sha256)
holds eight models whose accepted documents each turn on one temporal mechanism, all run at the request
clock `2026-11-14T23:30:00.700Z`, each rule an ERROR rule firing on the named condition:

| Model | Zone, Base Year | Rules | Accepted |
|---|---|---|---|
| `TToday` | Berlin, 2020 | `D` and `N` filled, `[D] < Today`, `[D] > Today`, `[N] != BaseYear` | `D` 2026-11-15 and `N` 2020: an account taking `Today` in UTC accepts 14 November |
| `TNow` | UTC | `T` filled, `[T] >= Now`, `[T] <= AddSeconds(Now, -1)` | `T` 23:30:00: an account dropping `Now`'s milliseconds, whose `Now` is 23:30:00, accepts none |
| `TLeap23`, `TLeap24` | Berlin, 2023 and 2024 | `MM-dd` `D` filled, month 2, day 29 | none under 2023, whose stored domain lacks `02-29`; `02-29` under 2024 |
| `TFloor` | Berlin | `D` filled, year at most 1583, month at most 10, day at most 15 | none: every such date is below the floor |
| `TRange` | Berlin | `R` filled, start after end | none: an inverted range is no stored value |
| `TDstB`, `TDstU` | Berlin and UTC | `T` filled, `2024-03-31` at hour 2 | none under Berlin, whose skipped `02:30` reads as `03:30`; `02:30` under UTC |

Each single-removal model of the four contradictory ones, the model without one of its rules, accepts a
listed document, so its rules form an irreducible contradiction explanation. Every row agrees with the
Kernel on its codes through the Lean document route, both strategies agreeing, and each model's answer is
then judged by Lean alone over the listed documents. -/

namespace A12Kernel.Dm.TemporalSampleControlLocks

open Lean TemporalDomainLocks

private def controls : List (String × Capture) := [
  ("TToday",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/TToday.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/request-TToday.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/artifact-TToday.json" }),
  ("TNow",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/TNow.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/request-TNow.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/artifact-TNow.json" }),
  ("TLeap23",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/TLeap23.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/request-TLeap23.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/artifact-TLeap23.json" }),
  ("TLeap23-noDFilled",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/TLeap23-noDFilled.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/request-TLeap23-noDFilled.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/artifact-TLeap23-noDFilled.json" }),
  ("TLeap23-noDMonth",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/TLeap23-noDMonth.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/request-TLeap23-noDMonth.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/artifact-TLeap23-noDMonth.json" }),
  ("TLeap23-noDDay",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/TLeap23-noDDay.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/request-TLeap23-noDDay.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/artifact-TLeap23-noDDay.json" }),
  ("TLeap24",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/TLeap24.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/request-TLeap24.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/artifact-TLeap24.json" }),
  ("TFloor",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/TFloor.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/request-TFloor.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/artifact-TFloor.json" }),
  ("TFloor-noDFilled",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/TFloor-noDFilled.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/request-TFloor-noDFilled.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/artifact-TFloor-noDFilled.json" }),
  ("TFloor-noDYear",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/TFloor-noDYear.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/request-TFloor-noDYear.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/artifact-TFloor-noDYear.json" }),
  ("TFloor-noDMonth",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/TFloor-noDMonth.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/request-TFloor-noDMonth.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/artifact-TFloor-noDMonth.json" }),
  ("TFloor-noDDay",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/TFloor-noDDay.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/request-TFloor-noDDay.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/artifact-TFloor-noDDay.json" }),
  ("TRange",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/TRange.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/request-TRange.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/artifact-TRange.json" }),
  ("TRange-noRFilled",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/TRange-noRFilled.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/request-TRange-noRFilled.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/artifact-TRange-noRFilled.json" }),
  ("TRange-noROrder",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/TRange-noROrder.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/request-TRange-noROrder.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/artifact-TRange-noROrder.json" }),
  ("TDstB",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/TDstB.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/request-TDstB.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/artifact-TDstB.json" }),
  ("TDstB-noTFilled",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/TDstB-noTFilled.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/request-TDstB-noTFilled.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/artifact-TDstB-noTFilled.json" }),
  ("TDstB-noTYear",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/TDstB-noTYear.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/request-TDstB-noTYear.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/artifact-TDstB-noTYear.json" }),
  ("TDstB-noTMonth",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/TDstB-noTMonth.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/request-TDstB-noTMonth.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/artifact-TDstB-noTMonth.json" }),
  ("TDstB-noTDay",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/TDstB-noTDay.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/request-TDstB-noTDay.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/artifact-TDstB-noTDay.json" }),
  ("TDstB-noTHour",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/TDstB-noTHour.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/request-TDstB-noTHour.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/artifact-TDstB-noTHour.json" }),
  ("TDstU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/TDstU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/request-TDstU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/artifact-TDstU.json" })]

private def allRows : Option (List (String × List (String × String × List String × List String))) :=
  controls.mapM fun (name, capture) => (rows capture).map (name, ·)

/-- Every row of the 22 models has the Kernel's codes on the Lean document route. -/
example : (allRows.map fun ms => (ms.length, ms.all (·.2.all fun (_, _, k, l) => k == l))) =
    some (22, true) := by
  native_decide

/-- The names of each model's accepted rows, those with no message. -/
private def accepted : Option (List (String × List String)) :=
  allRows.map (·.map fun (model, rs) => (model, rs.filterMap fun (name, _, codes, _) =>
    if codes.isEmpty then some name else none))

/-- Each contradictory model accepts no listed document while each of its single removals accepts one,
and each satisfiable model accepts exactly its intended document. -/
example : accepted = some [
    ("TToday", ["berlin"]), ("TNow", ["second"]),
    ("TLeap23", []), ("TLeap23-noDFilled", ["empty"]), ("TLeap23-noDMonth", ["jan29"]),
    ("TLeap23-noDDay", ["feb28"]), ("TLeap24", ["leap"]),
    ("TFloor", []), ("TFloor-noDFilled", ["empty"]), ("TFloor-noDYear", ["jan"]),
    ("TFloor-noDMonth", ["nov"]), ("TFloor-noDDay", ["first"]),
    ("TRange", []), ("TRange-noRFilled", ["empty"]), ("TRange-noROrder", ["ordered"]),
    ("TDstB", []), ("TDstB-noTFilled", ["empty"]), ("TDstB-noTYear", ["y23"]), ("TDstB-noTMonth", ["jan"]),
    ("TDstB-noTDay", ["prior"]), ("TDstB-noTHour", ["gap", "after", "before"]), ("TDstU", ["gap"])] := by
  native_decide

/-! ## A skipped wall label is the label one gap later for every reader

`Gap` stores Berlin DateTimes `A` and `B` and a repeatable `K`, pairing the skipped `2024-03-31T02:30:00`
with itself, with `03:30:00` in either order, and with the autumn overlap's `2024-10-27T02:30:00`. Each
pairing of the gap label with `03:30:00` fires stored equality, `FieldValuesNotUnique`,
`RepetitionNotUnique` and the hour extractor's `3` exactly as two gap labels do: the document reader
stores the instant's rendering, and the components are the instant's label. -/

private def gap : Capture :=
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/Gap.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/request-Gap.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/artifact-Gap.json" }

example : ((rows gap).map fun rs => rs.map fun (name, _, k, l) => (name, k == l, k)) =
    some [("gap-after", true, ["Day", "Eq", "Fvnu", "Hour", "Rnu", "Rnu"]),
      ("gap-gap", true, ["Day", "Eq", "Fvnu", "Hour", "Rnu", "Rnu"]),
      ("after-gap", true, ["Day", "Eq", "Fvnu", "Hour", "Rnu", "Rnu"]),
      ("overlap-gap", true, [])] := by
  native_decide

end A12Kernel.Dm.TemporalSampleControlLocks
