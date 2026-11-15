module

public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # Sample acceptance under a partial call against kernel 31.3.1

The [partial controls](../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/MANIFEST.sha256)
run Q2 sample controls over a root `P` through `validateFull` and `validatePart`, each row naming its own
relevant set. [`sampleAcceptancePartial`](SampleAcceptance.lean) judges each row's partial call:

| Control | Mechanism | Accepted under the partial call |
|---|---|---|
| PEmpty | a required `V` beside a rule firing on a filled one | both rows under the empty set, neither under `V` |
| PUnk | `FieldFilled(V) And FieldNotFilled(W)` | `a` with only `V` relevant, the uncovered `W` reading UNKNOWN |
| PFormal | a malformed Number `N` | the row covering `V` alone, the finding withheld |
| PFilter | a rule holding a `Having` filter | every row, the rule being skipped |
| PPhantom | `[Qty] < 100` over two declared rows | two filled rows, or the empty set: a missing row fires empty-as-0 |
| PGlobal | a required Global `G` | `G` filled only, the empty set included |
| PUnreg | a filled cell of an unregistered type | none observed: full validation faults first |
| PReq | a declared required `V` | every row not covering `V` |
| PReqRow | a required `Label` missing in row 2 of three | rows 1 and 3 covered: each requirement reads its own cell |
| PRow | `[Qty] > 5` failing in row 1 only | row 2 covered alone |
| PGroupT | a rule reporting on a group | every row: a group target reports nothing |

The full channel of the same rows agrees with [`sampleAcceptance`](SampleAcceptance.lean) too. -/

namespace A12Kernel.Dm.PartialSampleControlLocks

open CaptureCodes

private def controls : List (String × Capture) := [
  ("PEmpty",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/PEmpty.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/request-PEmpty.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/artifact-PEmpty.json" }),
  ("PUnk",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/PUnk.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/request-PUnk.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/artifact-PUnk.json" }),
  ("PFormal",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/PFormal.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/request-PFormal.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/artifact-PFormal.json" }),
  ("PFilter",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/PFilter.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/request-PFilter.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/artifact-PFilter.json" }),
  ("PPhantom",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/PPhantom.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/request-PPhantom.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/artifact-PPhantom.json" }),
  ("PGlobal",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/PGlobal.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/request-PGlobal.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/artifact-PGlobal.json" }),
  ("PUnreg",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/PUnreg.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/request-PUnreg.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/artifact-PUnreg.json" }),
  ("PReq",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/PReq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/request-PReq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/artifact-PReq.json" }),
  ("PReqRow",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/PReqRow.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/request-PReqRow.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/artifact-PReqRow.json" }),
  ("PRow",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/PRow.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/request-PRow.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/artifact-PRow.json" }),
  ("PGroupT",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/PGroupT.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/request-PGroupT.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/artifact-PGroupT.json" })]

/-- The rows whose partial call reports no message, or `none` when a row is undecided or Lean disagrees. -/
private def acceptedPartial (c : Capture) : Option (List String) := do
  let acceptance ← SampleAcceptanceCapture.agreedPartial c.model c.request c.artifact
  let request ← (Lean.Json.parse c.request).toOption
  let rows ← (request.getObjValAs? (Array Lean.Json) "rows").toOption
  let names ← rows.toList.mapM fun row => (row.getObjValAs? String "name").toOption
  pure ((names.zip acceptance).filterMap fun (name, (messageFree, _)) => if messageFree then some name else none)

/-- Lean's partial acceptance agrees with the Kernel's on every observed row. A Global field joins even the
empty set, so `PGlobal`'s `a0` fails while `PEmpty`'s empty set accepts a contradictory model. -/
example : (controls.filter (·.1 != "PUnreg")).map (fun (name, c) => (name, acceptedPartial c)) = [
    ("PEmpty", ["none0", "a0"]), ("PUnk", ["aV", "awVW"]), ("PFormal", ["badV"]), ("PFilter", ["a", "a9"]),
    ("PPhantom", ["two", "none0"]), ("PGlobal", ["ag"]), ("PReq", ["noneW", "none0"]), ("PReqRow", ["rows13"]),
    ("PRow", ["row2"]), ("PGroupT", ["boxX", "boxB"])].map (fun (name, rows) => (name, some rows)) := by
  native_decide

/-- A filled cell of an unregistered type leaves the partial call undecided on both sides: the probe faults
on full validation first, and Lean leaves it unrepresented. -/
example : ((controls.lookup "PUnreg").bind fun c =>
    SampleAcceptanceCapture.rowsPartial c.model c.request c.artifact) = some [(none, none), (none, none), (none, none)] := by
  native_decide

/-- The same rows' full validation agrees with `sampleAcceptance`, so each partial answer departs from a
full one the Lean route already holds. -/
example : controls.all fun (_, c) => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

end A12Kernel.Dm.PartialSampleControlLocks
