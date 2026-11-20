module

public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # Separating controls for filters, correlation, `@From` and relative requiredness in a nested model (FC4b `filters`)

The [filter capture](../../../evidence/kernel-31.3.1/captures/fc4b-filter-controls-2026-11-20/MANIFEST.sha256) holds six models over a non-repeatable root `P` holding a repeatable
`O` of two rows that holds a repeatable `I` of two, every rule an ERROR rule, each accepted set separating the
account [spec/07](../../../spec/07-repetition-and-iteration.md#32-correlation--and-currentrepetition) states
from a flattening one:

| Model | Mechanism | Accepted |
|---|---|---|
| `NFOuter` | at `O`, `NumberOfFilledFields(/P/O/I*/V Having [/P/O/I/F] == [/P/O/T]) < 1` filters the rule's own `O` row's inner rows by its own `T` | `own` and `mixed`; reading the first `O` row's `T` accepts `firstT`, filtering every `O` row's inner rows `crossed` |
| `NFCorr` | at `I`, a filter over `/P/O/I*` with `[$/P/O/I/F]` and `CurrentRepetition` correlation finds an equal `F` in another inner row of the same `O` row only | `perParent` and `distinct`; searching every `O` row refuses `perParent` |
| `NFRep` | `CurrentRepetition(/P/O/I) > 1` numbers inner rows within their `O` row, `CurrentRepetition(/P/O) > 1` the `O` rows | `firstEach` and `wFirstOuter`; a document-wide inner numbering refuses `firstEach` |
| `NFFromO` | `RepetitionNotUnique(/P/O/I/F @From /P/O)` searches the inner rows of every `O` row | `distinct` only; one `a` under each `O` row fires at both |
| `NFFromI` | the same key `@From /P/O/I` searches one `O` row's inner rows | `perParent` and `distinct` |
| `NFReq` | `relativeToParent` requires the inner `R` where its fixed parent `N` has content and the outer `Q` in each `O` row | `full`, `noN`, `noO` and `empty`; requiring `R` per inner row refuses `noN` |

Every row agrees with the Kernel on its codes, the generated requiredness findings included, through the Lean
document route, both strategies agreeing. -/

namespace A12Kernel.Dm.NestedFilterSampleControlLocks

open Lean CaptureCodes

private def controls : List (String × Capture) := [
  ("NFOuter",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-controls-2026-11-20/NFOuter.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-controls-2026-11-20/request-NFOuter.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-controls-2026-11-20/artifact-NFOuter.json" }),
  ("NFCorr",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-controls-2026-11-20/NFCorr.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-controls-2026-11-20/request-NFCorr.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-controls-2026-11-20/artifact-NFCorr.json" }),
  ("NFRep",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-controls-2026-11-20/NFRep.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-controls-2026-11-20/request-NFRep.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-controls-2026-11-20/artifact-NFRep.json" }),
  ("NFFromO",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-controls-2026-11-20/NFFromO.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-controls-2026-11-20/request-NFFromO.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-controls-2026-11-20/artifact-NFFromO.json" }),
  ("NFFromI",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-controls-2026-11-20/NFFromI.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-controls-2026-11-20/request-NFFromI.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-controls-2026-11-20/artifact-NFFromI.json" }),
  ("NFReq",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-controls-2026-11-20/NFReq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-controls-2026-11-20/request-NFReq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-controls-2026-11-20/artifact-NFReq.json" })]

private def allRows : Option (List (String × List (String × List String × List String))) :=
  controls.mapM fun (name, capture) => (codeRows capture).map (name, ·)

/-- Every row of the six models has the Kernel's codes on the Lean document route. -/
example : (allRows.map fun ms => (ms.map (·.2.length) |>.sum, ms.all (·.2.all fun (_, k, l) => k == l))) =
    some (24, true) := by
  native_decide

/-- The names of each model's accepted rows, those with no message. -/
private def accepted : Option (List (String × List String)) :=
  allRows.map (·.map fun (model, rs) => (model, rs.filterMap fun (name, codes, _) =>
    if codes.isEmpty then some name else none))

/-- Each model accepts only documents its stated account accepts. -/
example : accepted = some [
    ("NFOuter", ["own", "mixed"]),
    ("NFCorr", ["perParent", "distinct"]),
    ("NFRep", ["firstEach", "wFirstOuter"]),
    ("NFFromO", ["distinct"]),
    ("NFFromI", ["perParent", "distinct"]),
    ("NFReq", ["full", "noN", "noO", "empty"])] := by
  native_decide

end A12Kernel.Dm.NestedFilterSampleControlLocks
