module

public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # Separating controls for samples of models with a Base Year outside 1 to 9999 (FC2b)

The [controls capture](../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/MANIFEST.sha256)
holds nine models, each under UTC with ERROR rules, whose accepted documents each turn on one Base Year
mechanism, all run at the request clock `2026-11-18T12:00:00.700Z`:

| Model | Base Year | Rules | Accepted |
|---|---|---|---|
| `BDm10k`, `BDm20` | 10000, 2000 | `MM-dd` `D` filled | none under 10000, where a stored day and month reads as empty and draws `datumFormatFalsch`; `06-15` under 2000 |
| `BConst` | -1 | `Full` filled, `FieldFilled(Full) And [Full] < "13.07."` | none: the constant completes below year 1 and faults when reached, where reading it as a date accepts `2000-06-15` |
| `BBound` | -1 | `Full` filled, `FieldFilled(Full) And [Full] < StartOfDateRange(BaseYear)` | none: the bound faults as the constant does |
| `BMonth` | 10000 | `MM` `M` filled, `FieldFilled(M) And YearFromDate(M) != 10000` | `01`: a month alone completes to year 10000, where the day-month account accepts none |
| `BEra` | -1 | `N` filled, `[N] != BaseYear`, `FieldFilled(N) And YearFromDate(BaseYear) != 2` | `-1`: the numeric `BaseYear` is the year and the date-typed one its year of era |
| `BFar` | 1000000000 | `N` filled, `[N] != BaseYear`, `FieldFilled(N) And YearFromDate(BaseYear) != 0` | `1000000000`: the date-typed `BaseYear` is no date there |
| `BRng`, `BRng20` | 10000, 2000 | none over an `MM-dd` `/` DateRange | the empty document under 10000, where a filled range draws `datumBereichFormatFalsch`; both under 2000 |

Each single-removal model of the three contradictory ones, the model without one of its rules, accepts a
listed document, so its rules form an irreducible contradiction explanation. Every row agrees with the
Kernel on its codes through the Lean document route, both strategies agreeing, and each model's answer is
then judged by Lean alone over the listed documents. -/

namespace A12Kernel.Dm.BaseYearSampleControlLocks

open Lean CaptureCodes

private def controls : List (String × Capture) := [
  ("BDm10k",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/BDm10k.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/request-BDm10k.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/artifact-BDm10k.json" }),
  ("BDm20",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/BDm20.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/request-BDm20.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/artifact-BDm20.json" }),
  ("BConst",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/BConst.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/request-BConst.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/artifact-BConst.json" }),
  ("BBound",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/BBound.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/request-BBound.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/artifact-BBound.json" }),
  ("BMonth",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/BMonth.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/request-BMonth.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/artifact-BMonth.json" }),
  ("BEra",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/BEra.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/request-BEra.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/artifact-BEra.json" }),
  ("BFar",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/BFar.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/request-BFar.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/artifact-BFar.json" }),
  ("BRng",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/BRng.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/request-BRng.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/artifact-BRng.json" }),
  ("BRng20",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/BRng20.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/request-BRng20.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/artifact-BRng20.json" }),
  ("BDm10k-noRDf",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/BDm10k-noRDf.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/request-BDm10k-noRDf.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/artifact-BDm10k-noRDf.json" }),
  ("BConst-noRFill",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/BConst-noRFill.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/request-BConst-noRFill.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/artifact-BConst-noRFill.json" }),
  ("BConst-noRCmp",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/BConst-noRCmp.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/request-BConst-noRCmp.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/artifact-BConst-noRCmp.json" }),
  ("BBound-noRFill",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/BBound-noRFill.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/request-BBound-noRFill.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/artifact-BBound-noRFill.json" }),
  ("BBound-noRB",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/BBound-noRB.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/request-BBound-noRB.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/artifact-BBound-noRB.json" })]

private def allRows : Option (List (String × List (String × String × List String × List String))) :=
  controls.mapM fun (name, capture) => (rows capture).map (name, ·)

/-- Every row of the 14 models has the Kernel's codes on the Lean document route. -/
example : (allRows.map fun ms => (ms.length, ms.all (·.2.all fun (_, _, k, l) => k == l))) =
    some (14, true) := by
  native_decide

/-- The names of each model's accepted rows, those with no message. -/
private def accepted : Option (List (String × List String)) :=
  allRows.map (·.map fun (model, rs) => (model, rs.filterMap fun (name, _, codes, _) =>
    if codes.isEmpty then some name else none))

/-- Each contradictory model accepts no listed document while each of its single removals accepts one,
and each satisfiable model accepts exactly its intended documents. -/
example : accepted = some [
    ("BDm10k", []), ("BDm20", ["filled"]), ("BConst", []), ("BBound", []), ("BMonth", ["jan"]), ("BEra", ["m1"]), ("BFar", ["big"]), ("BRng", ["empty"]), ("BRng20", ["empty", "filled"]), ("BDm10k-noRDf", ["empty"]), ("BConst-noRFill", ["empty"]), ("BConst-noRCmp", ["late"]), ("BBound-noRFill", ["empty"]), ("BBound-noRB", ["late"])] := by
  native_decide

end A12Kernel.Dm.BaseYearSampleControlLocks
