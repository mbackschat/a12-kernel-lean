module

public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # A computation's filter over a group with no row (FC2c)

The [term-filter capture](../../../evidence/kernel-31.3.1/captures/fc2c-term-filter-2026-12-01/MANIFEST.sha256)
holds eight models under `Europe/Berlin`, run at the request clock `2026-11-18T12:00:00.700Z`. Each
computes the Number `Total` from the group `Boxes` of capacity two, whose rows hold the Number `Count` and
the Date `Loaded`, and validation runs the computation's generated rule. Under Base Year -1 reading
`EndOfDateRange(BaseYear)` faults; under 2000 it is a date:

| Model | Base Year | Computation |
|---|---|---|
| StarBefore, StarModern | -1, 2000 | `Sum(Boxes*/Count Having [Boxes/Loaded] < EndOfDateRange(BaseYear))` |
| TermsBefore, TermsModern | -1, 2000 | `SumOfTerms(Boxes* Having [Boxes/Loaded] < EndOfDateRange(BaseYear), [Boxes/Count])` |
| FilterFilled | -1 | the `SumOfTerms` filter behind `FieldFilled(Boxes/Count) And` |
| FilterFirst | -1 | the `SumOfTerms` filter behind `CurrentRepetition(Boxes) == 1 And` |
| FilterSecond | -1 | the `SumOfTerms` filter behind `CurrentRepetition(Boxes) == 2 And` |
| FilterTerm | -1 | `SumOfTerms(Boxes*, [Boxes/Count] + YearFromDate(EndOfDateRange(BaseYear)))`, unfiltered |

The rows are `empty`, `seed` (`Total` 0), `instantiated` (one row), `both` (`Total` 0 and one row) and,
for the last four, `two` (`Total` 0 and two rows). Over no row the filter is still evaluated once, at the
first declared slot with its fields empty and `CurrentRepetition` 1, so a fault reached there poisons the
target, which an empty `Total` keeps unwritten and a seeded one has cleared; a filter that is false there
leaves 0. The term is never read over no row, and with one row present the second slot is not visited. -/

namespace A12Kernel.Dm.EmptyGroupFilterLocks

open CaptureCodes

private def captures : List (String × Capture) := [
  ("StarBefore",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-term-filter-2026-12-01/StarBefore.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-term-filter-2026-12-01/request-StarBefore.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-term-filter-2026-12-01/artifact-StarBefore.json" }),
  ("StarModern",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-term-filter-2026-12-01/StarModern.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-term-filter-2026-12-01/request-StarModern.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-term-filter-2026-12-01/artifact-StarModern.json" }),
  ("TermsBefore",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-term-filter-2026-12-01/TermsBefore.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-term-filter-2026-12-01/request-TermsBefore.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-term-filter-2026-12-01/artifact-TermsBefore.json" }),
  ("TermsModern",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-term-filter-2026-12-01/TermsModern.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-term-filter-2026-12-01/request-TermsModern.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-term-filter-2026-12-01/artifact-TermsModern.json" }),
  ("FilterFilled",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-term-filter-2026-12-01/FilterFilled.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-term-filter-2026-12-01/request-FilterFilled.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-term-filter-2026-12-01/artifact-FilterFilled.json" }),
  ("FilterFirst",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-term-filter-2026-12-01/FilterFirst.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-term-filter-2026-12-01/request-FilterFirst.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-term-filter-2026-12-01/artifact-FilterFirst.json" }),
  ("FilterSecond",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-term-filter-2026-12-01/FilterSecond.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-term-filter-2026-12-01/request-FilterSecond.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-term-filter-2026-12-01/artifact-FilterSecond.json" }),
  ("FilterTerm",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-term-filter-2026-12-01/FilterTerm.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-term-filter-2026-12-01/request-FilterTerm.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc2c-term-filter-2026-12-01/artifact-FilterTerm.json" })]

/-- Lean's validation codes equal the Kernel's on every row of every model. -/
example : captures.all fun (_, c) => (codeRows c).any (·.all fun (_, kernel, lean) => kernel == lean) := by
  native_decide

/-- Lean's computed outcomes and formal-error channel equal the Kernel's on every row, and per row the
outcomes are the measured ones. An empty list is an unwritten target: poisoned where the formal-error
channel names `Total`, as on every `Before` model's `empty` row, and an unchanged seed otherwise. -/
example : captures.map (fun (name, c) => (name,
    (ComputeCapture.agreedOutcomes c.model c.request c.artifact).map (·.map (·.map (·.outcome))))) = [
    ("StarBefore", [[], ["cleared"], [], ["cleared"]]),
    ("StarModern", [["value 0"], [], ["value 1"], ["value 1"]]),
    ("TermsBefore", [[], ["cleared"], [], ["cleared"]]),
    ("TermsModern", [["value 0"], [], ["value 1"], ["value 1"]]),
    ("FilterFilled", [["value 0"], [], [], ["cleared"], ["cleared"]]),
    ("FilterFirst", [[], ["cleared"], [], ["cleared"], ["cleared"]]),
    ("FilterSecond", [["value 0"], [], ["value 0"], [], ["cleared"]]),
    ("FilterTerm", [["value 0"], [], [], ["cleared"], ["cleared"]])].map
      fun (name, rows) => (name, some rows) := by
  native_decide

end A12Kernel.Dm.EmptyGroupFilterLocks
