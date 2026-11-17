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

`PPhantomU`, `PGlobalU`, `PUnkU`, `PFilterU` and `PGroupTU` flip an answer between the two accounts, each with
its single-removal models. The full channel of every row agrees with [`sampleAcceptance`](SampleAcceptance.lean)
too. -/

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

/-- The capture's controls whose answer flips between the full and the partial account, with their
single-removal models. -/
private def flips : List (String × Capture) := [
  ("PGlobalReq",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/PGlobalReq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/request-PGlobalReq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/artifact-PGlobalReq.json" }),
  ("PPhantomU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/PPhantomU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/request-PPhantomU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/artifact-PPhantomU.json" }),
  ("PPhantomU-noR1",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/PPhantomU-noR1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/request-PPhantomU-noR1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/artifact-PPhantomU-noR1.json" }),
  ("PPhantomU-noR2",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/PPhantomU-noR2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/request-PPhantomU-noR2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/artifact-PPhantomU-noR2.json" }),
  ("PGlobalU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/PGlobalU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/request-PGlobalU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/artifact-PGlobalU.json" }),
  ("PGlobalU-noReqG",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/PGlobalU-noReqG.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/request-PGlobalU-noReqG.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/artifact-PGlobalU-noReqG.json" }),
  ("PGlobalU-noRG",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/PGlobalU-noRG.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/request-PGlobalU-noRG.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/artifact-PGlobalU-noRG.json" }),
  ("PUnkU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/PUnkU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/request-PUnkU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/artifact-PUnkU.json" }),
  ("PUnkU-noReqV",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/PUnkU-noReqV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/request-PUnkU-noReqV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/artifact-PUnkU-noReqV.json" }),
  ("PUnkU-noR",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/PUnkU-noR.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/request-PUnkU-noR.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/artifact-PUnkU-noR.json" }),
  ("PUnkU-noR2",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/PUnkU-noR2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/request-PUnkU-noR2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/artifact-PUnkU-noR2.json" }),
  ("PFilterU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/PFilterU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/request-PFilterU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/artifact-PFilterU.json" }),
  ("PFilterU-noReqV",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/PFilterU-noReqV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/request-PFilterU-noReqV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/artifact-PFilterU-noReqV.json" }),
  ("PFilterU-noR",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/PFilterU-noR.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/request-PFilterU-noR.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/artifact-PFilterU-noR.json" }),
  ("PFilterU-noR4",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/PFilterU-noR4.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/request-PFilterU-noR4.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/artifact-PFilterU-noR4.json" }),
  ("PGroupTU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/PGroupTU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/request-PGroupTU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/artifact-PGroupTU.json" }),
  ("PGroupTU-noReqX",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/PGroupTU-noReqX.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/request-PGroupTU-noReqX.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/artifact-PGroupTU-noReqX.json" }),
  ("PGroupTU-noRG",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/PGroupTU-noRG.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/request-PGroupTU-noRG.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15/artifact-PGroupTU-noRG.json" })]

/-- Under the partial call every declared row of `PPhantomU` fires one of its two rules, a missing row
included, and `PGlobalU`'s Global field contradicts every set; `PUnkU` rejects every document once `W` is
covered and accepts `V` alone while it is not; `PFilterU` and `PGroupTU`, contradictory fully, pass a partial
call that skips the filtered rule and the group target. `PGlobalReq`'s declared-required Global field
reports its requirement under the empty set as under a set naming another field. Each removal model accepts a row, so every dropped
member belongs to its control's explanation under the partial call. -/
example : flips.map (fun (name, c) => (name, acceptedPartial c)) = [
    ("PGlobalReq", ["g0"]), ("PPhantomU", []), ("PPhantomU-noR1", ["none"]), ("PPhantomU-noR2", ["both"]),
    ("PGlobalU", []), ("PGlobalU-noReqG", ["none0", "aV"]), ("PGlobalU-noRG", ["g0", "agV"]),
    ("PUnkU", ["aV"]), ("PUnkU-noReqV", ["aV", "noneVW"]), ("PUnkU-noR", ["aV", "aVW"]), ("PUnkU-noR2", ["aV", "awVW"]),
    ("PFilterU", ["a", "a1"]), ("PFilterU-noReqV", ["a", "a1"]), ("PFilterU-noR", ["a", "a1"]),
    ("PFilterU-noR4", ["a", "a9", "a1"]), ("PGroupTU", ["x"]), ("PGroupTU-noReqX", ["x", "none"]),
    ("PGroupTU-noRG", ["x"])].map (fun (name, rows) => (name, some rows)) ∧
    flips.all (fun (_, c) => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome) := by
  native_decide

/-- [`PPhantomU` without its root](../../../evidence/kernel-31.3.1/captures/fc10-absent-root-2026-11-17/MANIFEST.sha256)
fails the partial call as with an empty root: a document lacking the root lacks every declared row, and each
still fires empty-as-0 (spec/10 §5.1), while full validation accepts both rows. -/
private def absentRoot : Capture :=
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10-absent-root-2026-11-17/PPhantomU.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc10-absent-root-2026-11-17/request-PPhantomUroot.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10-absent-root-2026-11-17/artifact-PPhantomUroot.json" }

example : acceptedPartial absentRoot = some [] ∧
    (SampleAcceptanceCapture.agreed absentRoot.model absentRoot.request absentRoot.artifact).isSome := by
  native_decide

end A12Kernel.Dm.PartialSampleControlLocks
