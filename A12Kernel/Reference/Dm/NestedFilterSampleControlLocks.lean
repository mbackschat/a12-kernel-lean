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
document route, both strategies agreeing.

The [forcing capture](../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/MANIFEST.sha256) adds twenty models over the same shape, built so that a generator's verdict,
not only a document's codes, separates each account: a flattening account makes a satisfiable model
contradictory or a contradictory one satisfiable. Each contradictory model's single removals accept a listed
document, so its rules, and `NFReqS`'s requiredness of `R`, form an irreducible explanation.

| Model | Mechanism | Accepted |
|---|---|---|
| `NFHOwn` | `NFOuter`'s filter beside `Own`, each inner `F` equal to its own `O` row's `T`, distinct `T`s and two `O` rows | `witness`; reading the first `O` row's `T` accepts none |
| `NFHAll` | the filter beside `NoRows`, an `O` row holding `M` without inner rows, `OneM` and two `O` rows | none; filtering every `O` row's inner rows accepts `mRow` |
| `NFCorrF` | `NFCorr`'s filter beside `OnlyA` and `Diag`, `F` only `a` and only in the inner row numbered as its `O` row | `witness`; searching every `O` row accepts none |
| `NFRepF` | `V` only in an inner row numbered 1, beside a `V` asked under each of two `O` rows | `witness`; a document-wide inner numbering accepts none |
| `NFFromOF` | `@From /P/O` beside `OnlyA` and an `F` asked under each of two `O` rows | none; comparing per `O` row accepts `eachA` |
| `NFFromIF` | the same with `@From /P/O/I` | `eachA`; comparing across `O` rows accepts none |
| `NFReqR` | `R` required where its fixed parent `N` has content, `NoR` forbidding it, a `V` asked under each of two `O` rows | `witness`; requiring `R` per inner row accepts none |
| `NFReqS` | the same requiredness and `NoR` beside an `S` in `N` asked under each of two `O` rows | none; dropping the requiredness accepts `sOnly` |

Every forcing row agrees with the Kernel on its codes in the same way. -/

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

private def forcing : List (String × Capture) := [
  ("NFHOwn",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/NFHOwn.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/request-NFHOwn.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/artifact-NFHOwn.json" }),
  ("NFHAll",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/NFHAll.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/request-NFHAll.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/artifact-NFHAll.json" }),
  ("NFHAll-noMatch",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/NFHAll-noMatch.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/request-NFHAll-noMatch.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/artifact-NFHAll-noMatch.json" }),
  ("NFHAll-noTwo",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/NFHAll-noTwo.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/request-NFHAll-noTwo.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/artifact-NFHAll-noTwo.json" }),
  ("NFHAll-noOneM",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/NFHAll-noOneM.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/request-NFHAll-noOneM.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/artifact-NFHAll-noOneM.json" }),
  ("NFHAll-noNoRows",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/NFHAll-noNoRows.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/request-NFHAll-noNoRows.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/artifact-NFHAll-noNoRows.json" }),
  ("NFCorrF",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/NFCorrF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/request-NFCorrF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/artifact-NFCorrF.json" }),
  ("NFRepF",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/NFRepF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/request-NFRepF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/artifact-NFRepF.json" }),
  ("NFFromOF",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/NFFromOF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/request-NFFromOF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/artifact-NFFromOF.json" }),
  ("NFFromOF-noUniq",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/NFFromOF-noUniq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/request-NFFromOF-noUniq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/artifact-NFFromOF-noUniq.json" }),
  ("NFFromOF-noOnlyA",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/NFFromOF-noOnlyA.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/request-NFFromOF-noOnlyA.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/artifact-NFFromOF-noOnlyA.json" }),
  ("NFFromOF-noHaveF",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/NFFromOF-noHaveF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/request-NFFromOF-noHaveF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/artifact-NFFromOF-noHaveF.json" }),
  ("NFFromOF-noTwo",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/NFFromOF-noTwo.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/request-NFFromOF-noTwo.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/artifact-NFFromOF-noTwo.json" }),
  ("NFFromIF",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/NFFromIF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/request-NFFromIF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/artifact-NFFromIF.json" }),
  ("NFReqR",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/NFReqR.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/request-NFReqR.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/artifact-NFReqR.json" }),
  ("NFReqS",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/NFReqS.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/request-NFReqS.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/artifact-NFReqS.json" }),
  ("NFReqS-noHaveS",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/NFReqS-noHaveS.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/request-NFReqS-noHaveS.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/artifact-NFReqS-noHaveS.json" }),
  ("NFReqS-noTwo",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/NFReqS-noTwo.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/request-NFReqS-noTwo.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/artifact-NFReqS-noTwo.json" }),
  ("NFReqS-noNoR",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/NFReqS-noNoR.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/request-NFReqS-noNoR.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/artifact-NFReqS-noNoR.json" }),
  ("NFReqS-optR",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/NFReqS-optR.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/request-NFReqS-optR.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30/artifact-NFReqS-optR.json" })]

private def forcingRows : Option (List (String × List (String × List String × List String))) :=
  forcing.mapM fun (name, capture) => (codeRows capture).map (name, ·)

/-- Every row of the twenty forcing models has the Kernel's codes on the Lean document route. -/
example : (forcingRows.map fun ms => (ms.map (·.2.length) |>.sum, ms.all (·.2.all fun (_, k, l) => k == l))) =
    some (76, true) := by
  native_decide

/-- Each forcing model accepts only documents its stated account accepts. -/
example : (forcingRows.map (·.map fun (model, rs) => (model, rs.filterMap fun (name, codes, _) =>
    if codes.isEmpty then some name else none))) = some [
    ("NFHOwn", ["witness"]),
    ("NFHAll", []),
    ("NFHAll-noMatch", ["mRow"]),
    ("NFHAll-noTwo", ["oneM"]),
    ("NFHAll-noOneM", ["bothOwn"]),
    ("NFHAll-noNoRows", ["mWithRow"]),
    ("NFCorrF", ["witness"]),
    ("NFRepF", ["witness"]),
    ("NFFromOF", []),
    ("NFFromOF-noUniq", ["eachA"]),
    ("NFFromOF-noOnlyA", ["ab"]),
    ("NFFromOF-noHaveF", ["noF"]),
    ("NFFromOF-noTwo", ["oneO"]),
    ("NFFromIF", ["eachA"]),
    ("NFReqR", ["witness"]),
    ("NFReqS", []),
    ("NFReqS-noHaveS", ["noS"]),
    ("NFReqS-noTwo", ["emptyO"]),
    ("NFReqS-noNoR", ["sR"]),
    ("NFReqS-optR", ["sOnly"])] := by
  native_decide

/-- The [empty documents](../../../evidence/kernel-31.3.1/captures/fc4b-filter-empty-2026-11-30/MANIFEST.sha256), no `P` and an empty `P`, of the three contradictory
forcing models. -/
private def emptyDocuments : List (String × Capture) := [
  ("NFFromOF",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-empty-2026-11-30/NFFromOF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-empty-2026-11-30/request-NFFromOF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-empty-2026-11-30/artifact-NFFromOF.json" }),
  ("NFHAll",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-empty-2026-11-30/NFHAll.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-empty-2026-11-30/request-NFHAll.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-empty-2026-11-30/artifact-NFHAll.json" }),
  ("NFReqS",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-empty-2026-11-30/NFReqS.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-empty-2026-11-30/request-NFReqS.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-filter-empty-2026-11-30/artifact-NFReqS.json" })]

/-- Each empty document is rejected, `Two`'s small-side count running in the empty root, and Lean agrees. -/
example : (emptyDocuments.mapM fun (name, capture) => (codeRows capture).map fun rs =>
    (name, rs.all (fun (_, k, l) => k == l), rs.map fun (row, codes, _) => (row, codes))) = some [
    ("NFFromOF", true, [("empty", ["Two"]), ("emptyP", ["Two"])]),
    ("NFHAll", true, [("empty", ["OneM", "Two"]), ("emptyP", ["OneM", "Two"])]),
    ("NFReqS", true, [("empty", ["Two"]), ("emptyP", ["Two"])])] := by
  native_decide

end A12Kernel.Dm.NestedFilterSampleControlLocks
