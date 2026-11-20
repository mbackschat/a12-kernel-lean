module

public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # Separating controls for index nominations and keyed reads in a nested model (FC4b `keyed`)

The [keyed capture](../../../evidence/kernel-31.3.1/captures/fc4b-keyed-controls-2026-11-20/MANIFEST.sha256) holds eleven models over a non-repeatable root `P`
holding a repeatable `O` of two rows that holds a repeatable `I` of two, each accepted document turning on one
clause of [spec/08 §4.1](../../../spec/08-paths-and-references.md#41-what-a-semantic-index-read-yields)'s parent-scoped index column, every rule an
ERROR rule:

| Model | Mechanism | Accepted |
|---|---|---|
| `NKUniq` | an index `K` on `I`, an Enumeration of one value `A`, is unique per `O` row: `Have` asks one inner row under each `O` row with `T`, `Two` two such rows | `perParent`, one `A` under each `O` row; a document-wide uniqueness check accepts nothing |
| `NKDup` | two keys under one `O` row collide: `Have` asks two inner rows per `O` row | none, the index declaration a member of the explanation, its removal accepting `withinBoth` |
| `NKRead` | `NeedA`, `FieldFilled(T) And FieldNotFilled(/P/O/I/V For "A")` at `O`, reads its own `O` row's column: `OneM` asks an `O` row with `M`, which `NoRows` leaves without inner rows, and `Two` both rows with `T` | none; an account reading the first `O` row's column, or the whole document's, accepts `aFirstOnly` |
| `NKOuter` | with the index on `O`, `/P/O/I*/V For "A"` reads only the selected row's inner rows: `NeedTwoA` asks two under `A`, `NoB` none under `B`, `BothKeys` both keys | `witness` and `bFirst`; reading every `O` row's inner rows, or only the first, accepts none |

Each single-removal model of the two contradictory ones accepts a listed document, so their members form
irreducible explanations. Every row agrees with the Kernel on its codes, the index's generated findings
included, through the Lean document route, both strategies agreeing. -/

namespace A12Kernel.Dm.KeyedNestedSampleControlLocks

open Lean CaptureCodes

private def controls : List (String × Capture) := [
  ("NKUniq",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-keyed-controls-2026-11-20/NKUniq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-keyed-controls-2026-11-20/request-NKUniq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-keyed-controls-2026-11-20/artifact-NKUniq.json" }),
  ("NKDup",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-keyed-controls-2026-11-20/NKDup.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-keyed-controls-2026-11-20/request-NKDup.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-keyed-controls-2026-11-20/artifact-NKDup.json" }),
  ("NKDup-noTwo",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-keyed-controls-2026-11-20/NKDup-noTwo.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-keyed-controls-2026-11-20/request-NKDup-noTwo.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-keyed-controls-2026-11-20/artifact-NKDup-noTwo.json" }),
  ("NKDup-noHave",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-keyed-controls-2026-11-20/NKDup-noHave.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-keyed-controls-2026-11-20/request-NKDup-noHave.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-keyed-controls-2026-11-20/artifact-NKDup-noHave.json" }),
  ("NKDup-noIndex",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-keyed-controls-2026-11-20/NKDup-noIndex.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-keyed-controls-2026-11-20/request-NKDup-noIndex.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-keyed-controls-2026-11-20/artifact-NKDup-noIndex.json" }),
  ("NKRead",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-keyed-controls-2026-11-20/NKRead.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-keyed-controls-2026-11-20/request-NKRead.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-keyed-controls-2026-11-20/artifact-NKRead.json" }),
  ("NKRead-noNeedA",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-keyed-controls-2026-11-20/NKRead-noNeedA.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-keyed-controls-2026-11-20/request-NKRead-noNeedA.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-keyed-controls-2026-11-20/artifact-NKRead-noNeedA.json" }),
  ("NKRead-noNoRows",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-keyed-controls-2026-11-20/NKRead-noNoRows.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-keyed-controls-2026-11-20/request-NKRead-noNoRows.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-keyed-controls-2026-11-20/artifact-NKRead-noNoRows.json" }),
  ("NKRead-noTwo",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-keyed-controls-2026-11-20/NKRead-noTwo.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-keyed-controls-2026-11-20/request-NKRead-noTwo.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-keyed-controls-2026-11-20/artifact-NKRead-noTwo.json" }),
  ("NKRead-noOneM",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-keyed-controls-2026-11-20/NKRead-noOneM.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-keyed-controls-2026-11-20/request-NKRead-noOneM.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-keyed-controls-2026-11-20/artifact-NKRead-noOneM.json" }),
  ("NKOuter",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-keyed-controls-2026-11-20/NKOuter.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-keyed-controls-2026-11-20/request-NKOuter.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-keyed-controls-2026-11-20/artifact-NKOuter.json" })]

private def allRows : Option (List (String × List (String × List String × List String))) :=
  controls.mapM fun (name, capture) => (codeRows capture).map (name, ·)

/-- Every row of the eleven models has the Kernel's codes on the Lean document route. -/
example : (allRows.map fun ms => (ms.map (·.2.length) |>.sum, ms.all (·.2.all fun (_, k, l) => k == l))) =
    some (60, true) := by
  native_decide

/-- The names of each model's accepted rows, those with no message. -/
private def accepted : Option (List (String × List String)) :=
  allRows.map (·.map fun (model, rs) => (model, rs.filterMap fun (name, codes, _) =>
    if codes.isEmpty then some name else none))

/-- Each contradictory model accepts no listed document while each of its single removals accepts one,
and each satisfiable model accepts only documents of its intended shape. -/
example : accepted = some [
    ("NKUniq", ["perParent"]),
    ("NKDup", []),
    ("NKDup-noTwo", ["empty"]),
    ("NKDup-noHave", ["perParent"]),
    ("NKDup-noIndex", ["withinBoth"]),
    ("NKRead", []),
    ("NKRead-noNeedA", ["aFirstOnly", "aSecondOnly"]),
    ("NKRead-noNoRows", ["mWithRow"]),
    ("NKRead-noTwo", ["mOnly"]),
    ("NKRead-noOneM", ["bothA"]),
    ("NKOuter", ["witness", "bFirst"])] := by
  native_decide

end A12Kernel.Dm.KeyedNestedSampleControlLocks
