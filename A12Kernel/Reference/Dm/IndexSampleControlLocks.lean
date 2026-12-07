module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes
public import A12Kernel.Reference.Dm.CapturePointers
public meta import A12Kernel.Reference.Dm.CapturePointers
public import A12Kernel.Reference.Dm.ComputeCapture
public meta import A12Kernel.Reference.Dm.ComputeCapture

@[expose] public section

/-! # FC3's index controls

The [index-control capture](../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/MANIFEST.sha256) holds four controls and the single-removal models of the
two contradictory ones. `IUnique` asks two rows of a group indexed by a one-value Enumeration, so only
the uniqueness check refuses every document; `IMand` asks one row and forbids its index to be filled,
so only the generated mandatory check refuses the empty one. Each removal of a rule or of the index
declaration accepts a document, so `{Two, index R}` and `{One, KFill, index R}` are their irreducible
explanations. `INonRep` nominates an index in a non-repeatable group inside a repeatable one: two outer
rows sharing a key are accepted, since such a nomination arms no uniqueness check. `IRead` asks two
keyed reads that only a correct key lookup satisfies together, and `IKey` reads through an empty key
beside other content.

Each row's Kernel codes are compared with Lean's formal findings, the index preliminary's generated
findings and the authored rules' messages, and its acceptance under both relations with
`sampleAcceptance`'s. -/

namespace A12Kernel.Dm.IndexSampleControlLocks

open Lean CaptureCodes CapturePointers

private def captures : List Capture := [
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/IUnique.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/request-IUnique.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/artifact-IUnique.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/IUnique-noTwo.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/request-IUnique-noTwo.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/artifact-IUnique-noTwo.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/IUnique-noIndex.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/request-IUnique-noIndex.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/artifact-IUnique-noIndex.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/IMand.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/request-IMand.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/artifact-IMand.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/IMand-noOne.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/request-IMand-noOne.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/artifact-IMand-noOne.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/IMand-noKFill.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/request-IMand-noKFill.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/artifact-IMand-noKFill.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/IMand-noIndex.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/request-IMand-noIndex.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/artifact-IMand-noIndex.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/INonRep.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/request-INonRep.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/artifact-INonRep.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/IRead.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/request-IRead.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/artifact-IRead.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/IKey.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/request-IKey.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-controls-2026-11-14/artifact-IKey.json" }]

private def allRows : Option (List (List (String × List String × List String))) := captures.mapM codeRows

/-- Every row's codes agree, and so does its acceptance under both relations. -/
example : (allRows.map fun ws => (ws.map List.length, ws.all (·.all fun (_, k, l) => k == l))) =
    some ([4, 2, 1, 3, 2, 1, 1, 3, 7, 4], true) := by
  native_decide

example : captures.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

/-- The codes of the named rows of the capture at `index`. -/
private def pick (index : Nat) (names : List String) : Option (List (List String)) := do
  let rs ← (← allRows)[index]?
  names.mapM fun name => do
    let (_, codes, _) ← rs.find? (·.1 == name)
    pure codes

/-- `IUnique` refuses the duplicate by uniqueness and one row by its count rule, and each removal accepts;
`IMand` refuses a filled key by its rule and an empty one by the generated mandatory check, and each
removal accepts; `INonRep` accepts two outer rows sharing a key. -/
example : [pick 0 ["dup", "one"], pick 1 ["one"], pick 2 ["dup"], pick 3 ["filledK", "emptyK"], pick 4 ["none"],
      pick 5 ["filledK"], pick 6 ["emptyK"], pick 7 ["sameKey", "emptyK"]] =
    [some [["uniqueIndex", "uniqueIndex"], ["Two"]], some [[]], some [[]], some [["KFill"], ["mandatoryField"]],
      some [[]], some [[]], some [[]], some [[], ["mandatoryField"]]] := by
  native_decide

/-- A keyed read selects its key's row whatever the row order, and reading the first row instead fails
`ReadB`. An unmatched key, and an empty key beside other content, read the Number target's empty value 0;
a duplicated key compromises the column. -/
example : [pick 8 ["witness", "swapped", "firstOnly", "noMatch", "dupKey"], pick 9 ["wOnly", "wRow", "wMatch"]] =
    [some [[], [], ["ReadB"], ["ReadQ", "ZeroQ"], ["uniqueIndex", "uniqueIndex"]],
      some [["ReadQ", "ZeroQ"], ["ReadQ", "ZeroQ"], []]] := by
  native_decide

/-! ## Keyed reads in each consumer family

The [keyed-runtime capture](../../../evidence/kernel-31.3.1/captures/fc3-keyed-runtime-2026-11-14/MANIFEST.sha256) reads a keyed field through a sum, a shift, `Length`,
the Date and Time extractors, the DateTime split, the range start, `FieldNotFilled` and a bracketed read,
under a match, a key no row carries, and each over a column a duplicate or an empty index compromises. -/

private def keyedRuntime : Capture :=
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-keyed-runtime-2026-11-14/KR.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-keyed-runtime-2026-11-14/request-KR.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-keyed-runtime-2026-11-14/artifact-KR.json" }

/-- A matched key reads its row whatever compromises the column elsewhere; a key no row carries reads the
empty target over a clean column, so the presence rules fire on Time, DateTime and DateRange targets, and is
UNKNOWN over a compromised column, as is a duplicated selected key. -/
example : (codeRows keyedRuntime).map (·.map fun (n, k, l) => (n, k == l, k.length)) =
    some [("match", true, 8), ("noMatch", true, 3), ("dupMatch", true, 10), ("dupNoMatch", true, 2),
      ("emptyKeyMatch", true, 9), ("emptyKeyNoMatch", true, 1), ("dupSelected", true, 2)] := by
  native_decide

/-! ## The index default of a non-repeatable nomination

The [index-default capture](../../../evidence/kernel-31.3.1/captures/fc3-index-default-2026-11-14/MANIFEST.sha256) gives an Enumeration index of
values `A` and `B` the `sValue` `A` and fires `KisA` on `[K] == "A"`, in a repeatable group (`DRep`), in a
non-repeatable group inside a repeatable one (`DNest`) and in a non-repeatable root child (`DRoot`). -/

private def defaultCaptures : List Capture :=
  [ { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-default-2026-11-14/DRep.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-default-2026-11-14/request-DRep.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-default-2026-11-14/artifact-DRep.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-default-2026-11-14/DNest.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-default-2026-11-14/request-DNest.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-default-2026-11-14/artifact-DNest.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-default-2026-11-14/DRoot.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-default-2026-11-14/request-DRoot.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-default-2026-11-14/artifact-DRoot.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-default-2026-11-14/DRootMand.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-default-2026-11-14/request-DRootMand.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-default-2026-11-14/artifact-DRootMand.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-default-2026-11-14/DRootPad.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-default-2026-11-14/request-DRootPad.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-default-2026-11-14/artifact-DRootPad.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-default-2026-11-14/DRootBlank.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-default-2026-11-14/request-DRootBlank.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-default-2026-11-14/artifact-DRootBlank.json" } ]

/-- A non-repeatable nomination stages its default wherever its generated mandatory check would fire, in
every instance of its group, each outer row's included, so its empty index fires `KisA` instead; an absent
group instance (`noN`) or one holding nothing (`emptyN`) stages nothing, beside other content. The
repeatable control stages it only for a lone row. An explicitly mandatory nomination stages nothing and keeps
its one mandatory finding; a padded `sValue` ` A` and a blank one are staged as written, filled (`KF`) and
equal to no entry. Lean's codes equal the Kernel's on every row. -/
example : defaultCaptures.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [[("oneEmpty", ["KisA"], true), ("twoEmpty", ["mandatoryField", "mandatoryField"], true), ("oneB", [], true)],
      [("oneEmpty", ["KisA"], true), ("twoEmpty", ["KisA", "KisA"], true), ("oneB", [], true), ("noN", [], true),
        ("emptyN", [], true)],
      [("empty", ["KisA"], true), ("oneB", [], true), ("noN", [], true), ("emptyN", [], true)],
      [("empty", ["mandatoryField"], true), ("filledB", ["KF"], true)],
      [("empty", ["KF"], true), ("filledB", ["KF"], true)], [("empty", ["KF"], true), ("filledB", ["KF"], true)]] := by
  native_decide

private def padControls : List Capture :=
  [ { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-default-2026-11-14/IPad.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-default-2026-11-14/request-IPad.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-default-2026-11-14/artifact-IPad.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-default-2026-11-14/IPadRep.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-default-2026-11-14/request-IPadRep.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-default-2026-11-14/artifact-IPadRep.json" } ]

/-- FC3's default controls: with the `sValue` ` A` and rules refusing `A`, `B` and an empty key, only an
eligible index left to its default is accepted, in a non-repeatable nomination (`IPad`) and in a repeatable
group's lone row (`IPadRep`); typing ` A` draws its leading-blank finding instead, and two empty rows lose
eligibility to the mandatory check. Codes and acceptance agree on every row. -/
example : padControls.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [[("witness", [], true), ("explicitA", ["NotA"], true), ("explicitB", ["NotB"], true),
        ("typedPad", ["blank"], true), ("noN", ["KEmpty", "VFill"], true), ("none", ["KEmpty", "VFill"], true)],
      [("witness", [], true), ("explicitA", ["NotA"], true), ("twoRows", ["mandatoryField", "mandatoryField"], true),
        ("explicitB", ["NotB"], true), ("none", ["One"], true)]] := by
  native_decide

example : padControls.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

/-- A computation reading the empty key of a non-repeatable nomination with a default reads a clean empty:
it stores nothing and reports no operand error, where the repeatable control's lone row computes the
default `A` and two empty rows report their mandatory findings among the operand errors. -/
example : ComputeCapture.agreed
    (include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-default-2026-11-14/DComp.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-default-2026-11-14/request-DComp.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-default-2026-11-14/artifact-DComp.json") = true := by
  native_decide

private def defaultReads : Capture :=
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-reads-2026-11-19/DGoal.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-reads-2026-11-19/request-DGoal.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-reads-2026-11-19/artifact-DGoal.json" }

/-- The [default reads capture](../../../evidence/kernel-31.3.1/captures/fc3b-index-default-reads-2026-11-19/MANIFEST.sha256)
reads a staged default `A` three ways. The computation's generated validation rule compares a stored
`Echo` with it: `B` fires `EchoComp` and `A` does not, also where `Echo` is `N`'s only content
(`nEchoOnly`), while an explicit key `B` (`nKB`) matches `B`. `FieldNotFilled(N/K)` counts the default as
filled and fires only where `N` has no instance. The starred count `NumberOfFilledFields(R*/K) == 0` counts
a lone row's default (`rLone`); two rows with empty keys draw their mandatory findings and leave it unfired
(`rTwo`). Codes, acceptance and computed outcomes agree with the Kernel on every row. -/
example : (codeRows defaultReads).map (·.map fun (n, k, l) => (n, k, k == l)) =
    some [("nV", ["GR"], true), ("nEchoA", ["GR"], true), ("nEchoB", ["EchoComp", "GR"], true),
      ("nEchoOnly", ["EchoComp", "GR"], true), ("noN", ["GN", "GR"], true), ("nKB", ["GR"], true),
      ("rLone", ["GN"], true), ("rTwo", ["GN", "mandatoryField", "mandatoryField"], true),
      ("rLoneKB", ["GN"], true)] := by
  native_decide

example : (SampleAcceptanceCapture.agreed defaultReads.model defaultReads.request defaultReads.artifact).isSome := by
  native_decide

example : ComputeCapture.agreed defaultReads.model defaultReads.request defaultReads.artifact = true := by
  native_decide

private def goalControls : List Capture :=
  [ { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-goals-2026-11-19/IPadGoal.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-goals-2026-11-19/request-IPadGoal.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-goals-2026-11-19/artifact-IPadGoal.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-goals-2026-11-19/IPadRepGoal.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-goals-2026-11-19/request-IPadRepGoal.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-goals-2026-11-19/artifact-IPadRepGoal.json" } ]

/-- The [goal capture](../../../evidence/kernel-31.3.1/captures/fc3b-index-default-goals-2026-11-19/MANIFEST.sha256)
adds field fillability's goal rule for the key to `IPad` (`FieldNotFilled(N/K)`) and to `IPadRep`
(`NumberOfFilledFields(R*/K) == 0`), each declared in the root: the witness leaving the key to its padded
default is still accepted, so the key is fillable only through its default. Codes and acceptance agree. -/
example : goalControls.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [[("witness", [], true), ("noN", ["GN", "KEmpty", "VFill"], true), ("none", ["GN", "KEmpty", "VFill"], true)],
      [("witness", [], true), ("twoRows", ["mandatoryField", "mandatoryField"], true), ("none", ["GR", "One"], true)]] := by
  native_decide

example : goalControls.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

private def padRows : Capture :=
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-default-2026-11-14/IPadRep.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-rows-2026-11-19/request-IPadRepN9.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-rows-2026-11-19/artifact-IPadRepN9.json" }

/-- The [control rows capture](../../../evidence/kernel-31.3.1/captures/fc3b-index-default-rows-2026-11-19/MANIFEST.sha256)
gives `IPadRep` a lone row holding nothing, accepted since its default fills the key and `V` is empty,
and a lone row typing ` A`, which draws its leading-blank finding. Codes and acceptance agree. -/
example : (codeRows padRows).map (·.map fun (n, k, l) => (n, k, k == l)) =
    some [("emptyRow", [], true), ("typedPad", ["blank"], true)] := by
  native_decide

example : (SampleAcceptanceCapture.agreed padRows.model padRows.request padRows.artifact).isSome := by
  native_decide

private def forcing : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-force-2026-11-19/DForce.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-force-2026-11-19/request-DForce.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-force-2026-11-19/artifact-DForce.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-force-2026-11-19/DForceGoal.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-force-2026-11-19/request-DForceGoal.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-force-2026-11-19/artifact-DForceGoal.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-force-2026-11-19/DForceGoalNoA.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-force-2026-11-19/request-DForceGoalNoA.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-force-2026-11-19/artifact-DForceGoalNoA.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-force-2026-11-19/DForceGoalNoB.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-force-2026-11-19/request-DForceGoalNoB.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-force-2026-11-19/artifact-DForceGoalNoB.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-force-2026-11-19/DForceGoalNoIdx.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-force-2026-11-19/request-DForceGoalNoIdx.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-force-2026-11-19/artifact-DForceGoalNoIdx.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-force-2026-11-19/DForceRep.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-force-2026-11-19/request-DForceRep.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-force-2026-11-19/artifact-DForceRep.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-force-2026-11-19/DForceRepGoal.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-force-2026-11-19/request-DForceRepGoal.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-force-2026-11-19/artifact-DForceRepGoal.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-force-2026-11-19/DForceRepGoalNoA.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-force-2026-11-19/request-DForceRepGoalNoA.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-force-2026-11-19/artifact-DForceRepGoalNoA.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-force-2026-11-19/DForceRepGoalNoB.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-force-2026-11-19/request-DForceRepGoalNoB.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-force-2026-11-19/artifact-DForceRepGoalNoB.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-force-2026-11-19/DForceRepGoalNoIdx.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-force-2026-11-19/request-DForceRepGoalNoIdx.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3b-index-default-force-2026-11-19/artifact-DForceRepGoalNoIdx.json" } ]

/-- The [forcing capture](../../../evidence/kernel-31.3.1/captures/fc3b-index-default-force-2026-11-19/MANIFEST.sha256)
adds the rule `[K] == "B"` beside `DRoot`'s and `DRep`'s `[K] == "A"`, their declared `sValue` `A`: a
non-repeatable `N` or an `R` row holding content is then rejected, its empty key read as the default `A`,
while a typed key fires either rule; only a document without such content is accepted. The goal models add
field fillability's goal rule for `V`, `FieldNotFilled(N/V)` and `NumberOfFilledFields(R*/V) == 0`, and each
of their single removals of `KisA`, `KisB` and the index declaration accepts a document filling `V`, so
every one of the three explains why `V` cannot be filled. Codes and acceptance agree. -/
example : forcing.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k.isEmpty, k == l))) =
    some [[("none", true, true), ("emptyN", true, true), ("nV", false, true), ("nA", false, true), ("nB", false, true)],
      [("none", false, true), ("emptyN", false, true), ("nV", false, true), ("nA", false, true), ("nB", false, true)],
      [("none", false, true), ("emptyN", false, true), ("nV", true, true), ("nA", true, true), ("nB", false, true)],
      [("none", false, true), ("emptyN", false, true), ("nV", false, true), ("nA", false, true), ("nB", true, true)],
      [("none", false, true), ("emptyN", false, true), ("nV", true, true), ("nA", false, true), ("nB", false, true)],
      [("none", true, true), ("emptyRow", false, true), ("rowV", false, true), ("rowA", false, true), ("rowB", false, true), ("twoRows", false, true)],
      [("none", false, true), ("emptyRow", false, true), ("rowV", false, true), ("rowA", false, true), ("rowB", false, true), ("twoRows", false, true)],
      [("none", false, true), ("emptyRow", false, true), ("rowV", true, true), ("rowA", true, true), ("rowB", false, true), ("twoRows", false, true)],
      [("none", false, true), ("emptyRow", false, true), ("rowV", false, true), ("rowA", false, true), ("rowB", true, true), ("twoRows", false, true)],
      [("none", false, true), ("emptyRow", false, true), ("rowV", true, true), ("rowA", false, true), ("rowB", false, true), ("twoRows", true, true)]] := by
  native_decide

example : forcing.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

/-! ## Empty rows

The [empty-row capture](../../../evidence/kernel-31.3.1/captures/fc3-index-rows-2026-11-14/MANIFEST.sha256) reads
created-but-empty rows: `INonRep` accepts two, since each counts as a filled outer row while its absent
non-repeatable group arms no mandatory check, and `IMand`'s lone empty row draws the index's mandatory
check. `INonRepV` counts filled `N/V` cells instead of rows, so only two rows each holding `V` and the key
`A` are accepted. -/

private def emptyRowCaptures : List Capture :=
  [ { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-rows-2026-11-14/INonRepV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-rows-2026-11-14/request-INonRepV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-rows-2026-11-14/artifact-INonRepV.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-rows-2026-11-14/INonRep.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-rows-2026-11-14/request-INonRep.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-rows-2026-11-14/artifact-INonRep.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-rows-2026-11-14/IMand.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-rows-2026-11-14/request-IMand.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-rows-2026-11-14/artifact-IMand.json" } ]

example : emptyRowCaptures.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [[("emptyRows", ["TwoV"], true), ("sameKey", [], true), ("emptyK", ["mandatoryField"], true),
        ("one", ["TwoV"], true), ("halfEmpty", ["TwoV"], true)],
      [("emptyRows", [], true), ("halfEmpty", [], true)], [("emptyRow", ["mandatoryField"], true)]] := by
  native_decide

example : emptyRowCaptures.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

/-! ## Temporal keys and the nominating group's content

The [key capture](../../../evidence/kernel-31.3.1/captures/fc3-index-keys-2026-11-14/MANIFEST.sha256) reads a
`dd.MM.yyyy` Date index by Date keys of three formats and a DateTime key, and an `HH:mm:ss` Time index by
a format-less Time key and a DateTime key, all naming one instant (`TK`); and gives a non-repeatable
nomination content only through a repeatable child row or a nested group (`NC`); `DEmpty` declares an empty
`sValue` on a non-repeatable and on a repeatable nomination; `LK` keys a read of the indexed `R` by
each row of a sibling repeatable `L`; `KIn` declares keyed reads inside `R` itself, by a literal and by a
root field; `LC` declares them in `L`, by `L`'s field and by a literal, over documents with no `L` row; `NK` keys a
Number index by the literals `5`, `05`, `5.00` and `5.0`. -/

private def keyCaptures : List Capture :=
  [ { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-keys-2026-11-14/TK.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-keys-2026-11-14/request-TK.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-keys-2026-11-14/artifact-TK.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-keys-2026-11-14/NC.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-keys-2026-11-14/request-NC.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-keys-2026-11-14/artifact-NC.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-keys-2026-11-14/DEmpty.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-keys-2026-11-14/request-DEmpty.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-keys-2026-11-14/artifact-DEmpty.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-keys-2026-11-14/LK.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-keys-2026-11-14/request-LK.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-keys-2026-11-14/artifact-LK.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-keys-2026-11-14/KIn.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-keys-2026-11-14/request-KIn.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-keys-2026-11-14/artifact-KIn.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-keys-2026-11-14/LC.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-keys-2026-11-14/request-LC.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-keys-2026-11-14/artifact-LC.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-keys-2026-11-14/NK.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-keys-2026-11-14/request-NK.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3-index-keys-2026-11-14/artifact-NK.json" } ]

/-- A temporal key selects only the row whose stored index text equals its own: the same-format Date key
and the format-less Time key match, while a Date key of another format and a DateTime key naming the same
instant read the empty target. The nomination's mandatory check counts a repeatable child row, an empty
one included, and a filled nested group as content, and an empty nested group not. An empty `sValue` supplies
no default on either arm, so both empty keys draw the mandatory check. Each `L` row reads the `R` row its
own key names, and its empty key reads the empty target. A rule inside `R` whose only reads of `R` are
keyed runs once, not per row, firing on a missing key, `R` absent included, and on the selected row's value;
over an absent root only its `FieldNotFilled` fires. A keyed comparison in `L` fires on each declared `L`
slot of a document whose root holds content, `L` without rows included, its empty key reading the empty
target. Each literal spelling of five selects the row keyed `5` and no other. -/
example : keyCaptures.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [[("match", ["RI", "RN", "RT", "SS"], true), ("other", ["RD", "RI", "RN", "RT", "SH", "SS"], true)],
      [("direct", ["mandatoryField"], true), ("emptySRow", ["mandatoryField"], true),
        ("filledSRow", ["mandatoryField"], true), ("nestedM", ["mandatoryField"], true), ("emptyM", [], true),
        ("keyed", [], true)],
      [("nonRep", ["mandatoryField"], true), ("rep", ["mandatoryField"], true), ("filled", ["KF"], true)],
      [("match", [], true), ("swap", ["Look", "Look"], true), ("noMatch", ["Look"], true), ("emptyC", [], true)],
      [("noR", ["InLit", "InNF", "InQ"], true), ("rowA", [], true), ("rowB", ["InLit", "InNF", "InQ"], true),
        ("rowsAB", [], true), ("rowA3", ["InLit", "InQ"], true), ("empty", ["InNF"], true)],
      [("noL7", ["LFld", "LFld", "LLit", "LLit"], true), ("noL3", ["LFld", "LFld", "LLit", "LLit"], true),
        ("lA", ["LFld", "LLit", "LLit"], true), ("lB", ["LFld", "LFld", "LLit", "LLit"], true),
        ("lX", ["LFld", "LFld", "LLit", "LLit"], true), ("empty", [], true)],
      [("five", [], true), ("fiveFrac", ["K05", "K5", "K50", "K500"], true),
        ("six", ["K05", "K5", "K50", "K500"], true)]] := by
  native_decide

example : keyCaptures.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

/-! ## Comma-spelled Number keys

The [comma-key capture](../../../evidence/kernel-31.3.1/captures/fc3c-number-comma-keys-2026-11-25/MANIFEST.sha256)
reads `NK`'s Number index by the literals `5,00`, `5.00`, `1,5`, `1.5` and `500`, declaring `.` as the
model's decimal separator (`NKCd`) and `,` (`NKCc`), over rows keyed 5, 500, 5000, 1.5 and 15. -/

private def commaKeyCaptures : List Capture :=
  [ { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-number-comma-keys-2026-11-25/NKCd.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-number-comma-keys-2026-11-25/request-NKCd.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-number-comma-keys-2026-11-25/artifact-NKCd.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-number-comma-keys-2026-11-25/NKCc.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-number-comma-keys-2026-11-25/request-NKCc.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-number-comma-keys-2026-11-25/artifact-NKCc.json" } ]

/-- A comma-spelled Number key selects no row under either declared separator, so its read is the empty
target on every row (`KC`, `KOC`), while the dot spellings and `500` select the row their value names.
The rows keyed 500 and 15 separate a comma read as a grouping mark or dropped from one read as nothing. -/
example : commaKeyCaptures.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some (List.replicate 2
      [("five", ["K500", "KC", "KOC", "KOD"], true), ("fiveHundred", ["KC", "KD", "KOC", "KOD"], true),
        ("fiveThousand", ["K500", "KC", "KD", "KOC", "KOD"], true), ("oneHalf", ["K500", "KC", "KD", "KOC"], true),
        ("fifteen", ["K500", "KC", "KD", "KOC", "KOD"], true)]) := by
  native_decide

example : commaKeyCaptures.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

/-! ## Keyed reads over a non-repeatable nomination

The [non-repeatable keyed capture](../../../evidence/kernel-31.3.1/captures/fc3c-keyed-nonrep-2026-11-19/MANIFEST.sha256)
reads a non-repeatable `N` indexed by a String `K` from root rules, by value (`NKey`) and by group presence
(`NKeyG`), and a repeatable `R` by group presence reporting on `R` (`KR1`) and on its fixed `T` (`KR3`). -/

private def keyedCapture (name : String) (model request artifact : String) : String × Capture :=
  (name, { model, request, artifact })

private def keyedNonRep : List (String × Capture) :=
  [ keyedCapture "NKey"
      (include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-nonrep-2026-11-19/NKey.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-nonrep-2026-11-19/request-NKey.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-nonrep-2026-11-19/artifact-NKey.json"),
    keyedCapture "NKeyG"
      (include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-nonrep-2026-11-19/NKeyG.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-nonrep-2026-11-19/request-NKeyG.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-nonrep-2026-11-19/artifact-NKeyG.json"),
    keyedCapture "KR1"
      (include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-nonrep-2026-11-19/KR1.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-nonrep-2026-11-19/request-KR1.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-nonrep-2026-11-19/artifact-KR1.json"),
    keyedCapture "KR3"
      (include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-nonrep-2026-11-19/KR3.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-nonrep-2026-11-19/request-KR3.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-nonrep-2026-11-19/artifact-KR3.json") ]

/-- An absent, empty or differently keyed `N` is a clean no-match, each value rule firing at the
placeholder row and `GroupNotFilled` firing; a selected `N` is filled by its key alone. `N` holding
content without a key draws only the key's mandatory check, no keyed rule firing. A root that is absent,
or present and empty, fires only `FieldNotFilled` and `GroupNotFilled`. The keyed group presence reaches
its group target here only because Lean counts it as a reference outside every repeatable level. -/
example : (keyedNonRep.take 2).mapM (fun (_, c) => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("noRoot", ["NNF"], true), ("emptyRoot", ["NNF"], true), ("noN", ["NLit", "NNF", "NQ"], true),
        ("emptyN", ["NLit", "NNF", "NQ"], true), ("nOnlyS", ["mandatoryField"], true), ("keyA7", [], true),
        ("keyA3", ["NLit", "NQ"], true), ("keyB7", ["NLit", "NNF", "NQ"], true),
        ("keyAnoV", ["NLit", "NNF", "NQ"], true), ("qEmpty", ["NQ"], true), ("keyAS", ["NLit", "NNF", "NQ"], true)],
      [("noRoot", ["NGNF"], true), ("emptyRoot", ["NGNF"], true), ("noN", ["NGNF"], true),
        ("emptyN", ["NGNF"], true), ("nOnlyS", ["mandatoryField"], true), ("keyA7", ["NGF"], true),
        ("keyA3", ["NGF"], true), ("keyB7", ["NGNF"], true), ("keyAnoV", ["NGF"], true), ("qEmpty", ["NGF"], true),
        ("keyAS", ["NGF"], true)]] := by
  native_decide

/-- A keyed repeatable group's presence references a group target at or below that group, and the rule
reports where a rule with no iteration-bearing reference does: every repeatable level of the target pinned
to row `1`, rendered bare ([spec/07 §1.1](../../../spec/07-repetition-and-iteration.md#11-iteration-scope)).
`rowsBA` separates that from selected-reference reanchoring: its key selects row 2, the address stays at
row 1 while the references name row 2. -/
example : (keyedNonRep.drop 2).mapM (fun (_, c) => pointerRows c) =
    some [
      [([], []), (["RGF@P/R"], ["RGF@P/R"]), ([], []), (["RGF@P/R"], ["RGF@P/R"]), (["RGF@P/R"], ["RGF@P/R"])],
      [([], []), (["TGF@P/R/T"], ["TGF@P/R/T"]), ([], []), (["TGF@P/R/T"], ["TGF@P/R/T"]),
        (["TGF@P/R/T"], ["TGF@P/R/T"])]] := by
  native_decide

/-! ## Keyed forcing controls

The [keyed forcing capture](../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/MANIFEST.sha256)
reads a non-repeatable `N` (`KForce`) and a repeatable `R` (`KForceRep`) by value, and `N` by group presence
(`KForceG`), each keyed `"a"`, beside a root String `Z`. -/

private def keyedForcing : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/KForce.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/request-KForce.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/artifact-KForce.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/KForceGoal.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/request-KForceGoal.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/artifact-KForceGoal.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/KForceGoalNoSel.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/request-KForceGoalNoSel.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/artifact-KForceGoalNoSel.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/KForceGoalNoZ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/request-KForceGoalNoZ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/artifact-KForceGoalNoZ.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/KForceRep.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/request-KForceRep.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/artifact-KForceRep.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/KForceRepGoal.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/request-KForceRepGoal.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/artifact-KForceRepGoal.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/KForceRepGoalNoSel.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/request-KForceRepGoalNoSel.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/artifact-KForceRepGoalNoSel.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/KForceRepGoalNoZ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/request-KForceRepGoalNoZ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/artifact-KForceRepGoalNoZ.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/KForceG.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/request-KForceG.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/artifact-KForceG.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/KForceGGoal.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/request-KForceGGoal.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/artifact-KForceGGoal.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/KForceGGoalNoSel.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/request-KForceGGoalNoSel.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/artifact-KForceGGoalNoSel.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/KForceGGoalNoZ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/request-KForceGGoalNoZ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/artifact-KForceGGoalNoZ.json" } ]

/-- `KSel` rejects a document unless the group keyed `a` holds `V` 7 (by value) or exists (by group
presence), the value form excepting a root holding nothing, where only presence negations fire; `KZ`
rejects a filled `Z` beside that selection, so no accepted document fills `Z`. The goal models add field fillability's goal rule `FieldNotFilled(Z)`, and each single
removal of `KSel` or `KZ` accepts a document filling `Z`; removing the index declaration fails the model
check with `MVK_NO_INDEX_FIELD`, recorded in the capture's `model-check.json`, so the index is fixed. Codes and
acceptance agree. -/
example : keyedForcing.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k.isEmpty, k == l))) =
    some [
      [("none", true, true), ("zOnly", false, true), ("a7", true, true), ("a7z", false, true), ("a3", false, true), ("b7z", false, true), ("aOnly", false, true), ("aOnlyZ", false, true)],
      [("none", false, true), ("zOnly", false, true), ("a7", false, true), ("a7z", false, true), ("a3", false, true), ("b7z", false, true), ("aOnly", false, true), ("aOnlyZ", false, true)],
      [("none", false, true), ("zOnly", true, true), ("a7", false, true), ("a7z", false, true), ("a3", false, true), ("b7z", true, true), ("aOnly", false, true), ("aOnlyZ", true, true)],
      [("none", false, true), ("zOnly", false, true), ("a7", false, true), ("a7z", true, true), ("a3", false, true), ("b7z", false, true), ("aOnly", false, true), ("aOnlyZ", false, true)],
      [("none", true, true), ("zOnly", false, true), ("a7", true, true), ("a7z", false, true), ("a3", false, true), ("b7z", false, true), ("aOnly", false, true), ("aOnlyZ", false, true), ("b7a7z", false, true)],
      [("none", false, true), ("zOnly", false, true), ("a7", false, true), ("a7z", false, true), ("a3", false, true), ("b7z", false, true), ("aOnly", false, true), ("aOnlyZ", false, true), ("b7a7z", false, true)],
      [("none", false, true), ("zOnly", true, true), ("a7", false, true), ("a7z", false, true), ("a3", false, true), ("b7z", true, true), ("aOnly", false, true), ("aOnlyZ", true, true), ("b7a7z", false, true)],
      [("none", false, true), ("zOnly", false, true), ("a7", false, true), ("a7z", true, true), ("a3", false, true), ("b7z", false, true), ("aOnly", false, true), ("aOnlyZ", false, true), ("b7a7z", true, true)],
      [("none", false, true), ("zOnly", false, true), ("a7", true, true), ("a7z", false, true), ("a3", true, true), ("b7z", false, true), ("aOnly", true, true), ("aOnlyZ", false, true)],
      [("none", false, true), ("zOnly", false, true), ("a7", false, true), ("a7z", false, true), ("a3", false, true), ("b7z", false, true), ("aOnly", false, true), ("aOnlyZ", false, true)],
      [("none", false, true), ("zOnly", true, true), ("a7", false, true), ("a7z", false, true), ("a3", false, true), ("b7z", true, true), ("aOnly", false, true), ("aOnlyZ", false, true)],
      [("none", false, true), ("zOnly", false, true), ("a7", false, true), ("a7z", true, true), ("a3", false, true), ("b7z", false, true), ("aOnly", false, true), ("aOnlyZ", true, true)]] := by
  native_decide

example : keyedForcing.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

/-! ## Keyed read loci

The [keyed locus capture](../../../evidence/kernel-31.3.1/captures/fc3c-keyed-loci-2026-11-19/MANIFEST.sha256)
places keyed reads of a repeatable `R` of two slots indexed by a String `K` in rules declared in a sibling
repeatable `L` of six (`KL6`) and of three slots (`KL3`) and in a fixed sibling `M` (`KM`), in a rule declared
inside a fixed nomination `N` (`KNIn`), and over an Enumeration index (`KEnum`); `KFF` reads
`FieldFilled` by key over both group kinds. -/

private def keyedLoci : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-loci-2026-11-19/KL6.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-loci-2026-11-19/request-KL6.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-loci-2026-11-19/artifact-KL6.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-loci-2026-11-19/KL3.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-loci-2026-11-19/request-KL3.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-loci-2026-11-19/artifact-KL3.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-loci-2026-11-19/KM.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-loci-2026-11-19/request-KM.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-loci-2026-11-19/artifact-KM.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-loci-2026-11-19/KNIn.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-loci-2026-11-19/request-KNIn.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-loci-2026-11-19/artifact-KNIn.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-loci-2026-11-19/KEnum.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-loci-2026-11-19/request-KEnum.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-loci-2026-11-19/artifact-KEnum.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-loci-2026-11-19/KFF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-loci-2026-11-19/request-KFF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-loci-2026-11-19/artifact-KFF.json" } ]

/-- `L`'s field-keyed rule walks `L`'s own declared slots at three, the keyed level adding nothing to
the declared product, and the occupied prefixes at six, where `R`'s row occupies the first. A rule in a
fixed sibling or inside `N` runs as a root rule, so over a root holding nothing only a presence negation
fires; an empty field key is a no-match, and a nomination holding content without its key draws only the
mandatory check. An Enumeration key selects as a String one. Codes and acceptance agree. -/
example : keyedLoci.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("rOnly", ["LFld"], true), ("none", [], true), ("lOne", [], true), ("lTwoBad", ["LFld"], true)],
      [("rOnly", ["LFld", "LFld", "LFld"], true), ("none", [], true), ("lOne", ["LFld", "LFld"], true), ("lTwoBad", ["LFld", "LFld"], true)],
      [("none", [], true), ("rA7", ["MFld"], true), ("rA7q", [], true), ("rB7", ["MFld", "MSel"], true), ("mOnly", ["MFld", "MSel"], true), ("rA7m", ["MFld"], true)],
      [("none", ["NInNF"], true), ("zOnly", ["NIn", "NInNF"], true), ("nA7", [], true), ("nA3", ["NIn"], true), ("nB7", ["NIn", "NInNF"], true), ("nEmpty", ["NInNF"], true), ("nVonly", ["mandatoryField"], true)],
      [("none", ["ENF"], true), ("a7b1", [], true), ("a3", ["ENF", "ESel"], true), ("b7", ["ESel"], true), ("bNoV", ["ENF"], true)],
      [("none", [], true), ("zOnly", [], true), ("rA", ["RFF"], true), ("rAnoV", [], true), ("rB", [], true), ("rBA", ["RFF"], true),
        ("nA", ["NFF"], true), ("nAnoV", [], true), ("nB", [], true)]] := by
  native_decide

example : keyedLoci.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

/-! ## Key-separating controls

The [separator capture](../../../evidence/kernel-31.3.1/captures/fc3c-keyed-separators-2026-11-19/MANIFEST.sha256)
fills a root String `Z` only beside a group keyed other than `"a"`: `KA` rejects a filled `Z` beside the
group keyed `a`, holding `V` 7 (`KSep` over a repeatable `R`, `KSepN` over a fixed `N`) or existing
(`KSepG`), and `KB` rejects it unless the group the root String `Q` names holds `V` 7, or, in `KSepG`,
unless `N` exists. A read blind to the key makes `KA` and `KB` exclusive, so no document would fill `Z`.
`KRF` reads a repeatable `R`'s keyed presence the same way: `RGF`, `FieldFilled(Z) And GroupFilled(/P/R For "a")`,
and `RGNF`, `FieldFilled(Z) And GroupNotFilled(/P/R For "b")`, admit a filled `Z` beside a row keyed `b` and none
keyed `a`. -/

private def keyedSeparators : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-separators-2026-11-19/KSep.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-separators-2026-11-19/request-KSep.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-separators-2026-11-19/artifact-KSep.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-separators-2026-11-19/KSepGoal.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-separators-2026-11-19/request-KSepGoal.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-separators-2026-11-19/artifact-KSepGoal.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-separators-2026-11-19/KSepN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-separators-2026-11-19/request-KSepN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-separators-2026-11-19/artifact-KSepN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-separators-2026-11-19/KSepNGoal.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-separators-2026-11-19/request-KSepNGoal.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-separators-2026-11-19/artifact-KSepNGoal.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-separators-2026-11-19/KSepG.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-separators-2026-11-19/request-KSepG.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-separators-2026-11-19/artifact-KSepG.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-separators-2026-11-19/KSepGGoal.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-separators-2026-11-19/request-KSepGGoal.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-separators-2026-11-19/artifact-KSepGGoal.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-separators-2026-11-19/KRF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-separators-2026-11-19/request-KRF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-separators-2026-11-19/artifact-KRF.json" } ]

/-- Each witness, `Q` and the key `b` beside `V` 7 or `N` keyed `b`, is accepted with `Z` filled, by the goal
models too, while the `a`-keyed group, an empty or unmatched `Q` and an absent or empty `N` are rejected.
Codes and acceptance agree. -/
example : keyedSeparators.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("wit", [], true), ("wit2", [], true), ("aRow", ["KA", "KB"], true), ("qA", ["KA"], true), ("qEmpty", ["KB"], true), ("qMiss", ["KB"], true), ("bThenA", ["KA"], true), ("noZ", [], true)],
      [("wit", [], true), ("wit2", [], true), ("aRow", ["KA", "KB"], true), ("qA", ["KA"], true), ("qEmpty", ["KB"], true), ("qMiss", ["KB"], true), ("bThenA", ["KA"], true), ("noZ", ["GZ"], true)],
      [("wit", [], true), ("aN", ["KA", "KB"], true), ("qA", ["KA"], true), ("qEmpty", ["KB"], true), ("noN", ["KB"], true), ("noZ", [], true)],
      [("wit", [], true), ("aN", ["KA", "KB"], true), ("qA", ["KA"], true), ("qEmpty", ["KB"], true), ("noN", ["KB"], true), ("noZ", ["GZ"], true)],
      [("wit", [], true), ("witV", [], true), ("aN", ["KA"], true), ("noN", ["KB"], true), ("emptyN", ["KB"], true), ("noZ", [], true)],
      [("wit", [], true), ("witV", [], true), ("aN", ["KA"], true), ("noN", ["KB"], true), ("emptyN", ["KB"], true), ("noZ", ["GZ"], true)],
      [("z", ["RGNF"], true), ("zA", ["RGF", "RGNF"], true), ("zB", [], true), ("zBV", [], true), ("zAB", ["RGF"], true),
        ("zCB", [], true), ("noZ", [], true), ("none", [], true)]] := by
  native_decide

example : keyedSeparators.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

/-! ## Index placements

The [placement capture](../../../evidence/kernel-31.3.1/captures/fc3c-placements-2026-11-19/MANIFEST.sha256)
nominates an index outside FC3's placements: on a repeatable root (`PRoot`), on the non-repeatable root
itself (`PSelf`), on a repeatable or a fixed group inside a fixed one (`PDeepR`, `PDeepN`), as a second
nomination inside an indexed repeatable group, beside a sibling inside an unindexed one or on a second
repeatable group (`PTwoNest`, `PTwoSib`, `PTwoR`), and spelled `./K` or `../R/K` (`PPathRel`, `PPathUp`). -/

private def placements : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placements-2026-11-19/PRoot.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placements-2026-11-19/request-PRoot.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placements-2026-11-19/artifact-PRoot.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placements-2026-11-19/PSelf.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placements-2026-11-19/request-PSelf.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placements-2026-11-19/artifact-PSelf.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placements-2026-11-19/PDeepR.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placements-2026-11-19/request-PDeepR.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placements-2026-11-19/artifact-PDeepR.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placements-2026-11-19/PDeepN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placements-2026-11-19/request-PDeepN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placements-2026-11-19/artifact-PDeepN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placements-2026-11-19/PTwoNest.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placements-2026-11-19/request-PTwoNest.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placements-2026-11-19/artifact-PTwoNest.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placements-2026-11-19/PTwoSib.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placements-2026-11-19/request-PTwoSib.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placements-2026-11-19/artifact-PTwoSib.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placements-2026-11-19/PTwoR.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placements-2026-11-19/request-PTwoR.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placements-2026-11-19/artifact-PTwoR.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placements-2026-11-19/PPathRel.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placements-2026-11-19/request-PPathRel.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placements-2026-11-19/artifact-PPathRel.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placements-2026-11-19/PPathUp.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placements-2026-11-19/request-PPathUp.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placements-2026-11-19/artifact-PPathUp.json" } ]

/-- Each nomination draws the generated checks of its own group's kind wherever it lies: a repeatable
group's, the repeatable root's included, per instance holding content or created empty, and unique across
its instances; a fixed group's, the root's own included, only where that group holds content. A path
spelling names the same field. Codes and acceptance agree. -/
example : placements.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("none", [], true), ("rows0", [], true), ("emptyInst", ["mandatoryField"], true), ("oneKey", [], true), ("oneV", ["mandatoryField"], true), ("two", [], true), ("twoSame", ["uniqueIndex", "uniqueIndex"], true), ("twoNoKey", ["mandatoryField", "mandatoryField"], true), ("aAndEmpty", ["mandatoryField"], true)],
      [("none", [], true), ("empty", [], true), ("vOnly", ["mandatoryField"], true), ("kOnly", [], true), ("sOnly", ["mandatoryField"], true), ("sEmpty", [], true)],
      [("none", [], true), ("fEmpty", [], true), ("ok", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("missing", ["mandatoryField"], true), ("emptyRow", ["mandatoryField"], true), ("emptyRows", ["mandatoryField", "mandatoryField"], true)],
      [("none", [], true), ("fOnly", [], true), ("nV", ["mandatoryField"], true), ("nK", [], true), ("nEmpty", [], true)],
      [("ok", [], true), ("nNoKey", ["mandatoryField"], true), ("rNoKey", ["mandatoryField"], true), ("nEmpty", [], true)],
      [("ok", [], true), ("n1NoKey", ["mandatoryField"], true), ("n2NoKey", ["mandatoryField"], true), ("uOnly", [], true)],
      [("ok", [], true), ("dup2", ["uniqueIndex", "uniqueIndex"], true), ("miss1", ["mandatoryField"], true)],
      [("ok", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("missing", ["mandatoryField"], true), ("emptyRow", ["mandatoryField"], true)],
      [("ok", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("missing", ["mandatoryField"], true), ("emptyRow", ["mandatoryField"], true)]] := by
  native_decide

example : placements.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

/-! ## Placement content

The [placement content capture](../../../evidence/kernel-31.3.1/captures/fc3c-placement-content-2026-11-20/MANIFEST.sha256) gives the root's own nomination (`PSelfQ`) and a fixed
nomination inside a fixed group (`PDeepNQ`, `PDeepNS`) a nested repeatable or fixed group, which alone holds
what the document writes, and keys a repeatable nomination inside a fixed group by a Number (`PDeepRNum`). -/

private def placementContent : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-content-2026-11-20/PSelfQ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-content-2026-11-20/request-PSelfQ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-content-2026-11-20/artifact-PSelfQ.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-content-2026-11-20/PDeepNQ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-content-2026-11-20/request-PDeepNQ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-content-2026-11-20/artifact-PDeepNQ.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-content-2026-11-20/PDeepNS.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-content-2026-11-20/request-PDeepNS.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-content-2026-11-20/artifact-PDeepNS.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-content-2026-11-20/PDeepRNum.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-content-2026-11-20/request-PDeepRNum.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-content-2026-11-20/artifact-PDeepRNum.json" } ]

/-- A fixed nomination's content counts a nested group's: a row of a nested repeatable group, an empty one
included, and a nested fixed group holding a field arm its mandatory check, while no rows or a nested group
holding nothing arm none. A Number key's equal values draw the uniqueness check there, written at one scale or
two. Codes and acceptance agree. -/
example : placementContent.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("qRows0", [], true), ("qEmptyRow", ["mandatoryField"], true), ("qRow", ["mandatoryField"], true), ("qRowKey", [], true)],
      [("qRows0", [], true), ("qEmptyRow", ["mandatoryField"], true), ("qRow", ["mandatoryField"], true), ("qRowKey", [], true)],
      [("sOnly", ["mandatoryField"], true), ("sEmpty", [], true), ("sKey", [], true)],
      [("dupInt", ["uniqueIndex", "uniqueIndex"], true), ("dupFrac", ["uniqueIndex", "uniqueIndex"], true), ("dupScale", ["uniqueIndex", "uniqueIndex"], true), ("dupScaleFrac", ["uniqueIndex", "uniqueIndex"], true), ("distinct", [], true), ("nearFrac", [], true), ("missing", ["mandatoryField"], true)]] := by
  native_decide

example : placementContent.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

/-! ## Placement controls

The [placement control capture](../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/MANIFEST.sha256)
repeats `IUnique` and `IMand` on the new placements: `CDeepU`, `CPathU` and `CTwoU` ask two rows of a group
indexed by a one-value Enumeration inside a fixed group, through `./K`, or beside another indexed group;
`CDeepM`, `CSelfM`, `CTwoNestM` and `CTwoSibM` ask content of a fixed nomination, inside a fixed group, on
the root itself, inside an indexed repeatable group or beside a sibling nomination, and forbid its key. -/

private def placementControls : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/CDeepM.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/request-CDeepM.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/artifact-CDeepM.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/CDeepM-without-Idx.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/request-CDeepM-without-Idx.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/artifact-CDeepM-without-Idx.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/CDeepM-without-KFill.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/request-CDeepM-without-KFill.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/artifact-CDeepM-without-KFill.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/CDeepM-without-NeedN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/request-CDeepM-without-NeedN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/artifact-CDeepM-without-NeedN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/CDeepU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/request-CDeepU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/artifact-CDeepU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/CDeepU-without-Idx.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/request-CDeepU-without-Idx.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/artifact-CDeepU-without-Idx.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/CDeepU-without-Two.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/request-CDeepU-without-Two.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/artifact-CDeepU-without-Two.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/CPathU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/request-CPathU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/artifact-CPathU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/CPathU-without-Idx.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/request-CPathU-without-Idx.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/artifact-CPathU-without-Idx.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/CPathU-without-Two.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/request-CPathU-without-Two.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/artifact-CPathU-without-Two.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/CSelfM.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/request-CSelfM.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/artifact-CSelfM.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/CSelfM-without-Idx.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/request-CSelfM-without-Idx.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/artifact-CSelfM-without-Idx.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/CSelfM-without-KFill.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/request-CSelfM-without-KFill.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/artifact-CSelfM-without-KFill.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/CSelfM-without-NeedV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/request-CSelfM-without-NeedV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/artifact-CSelfM-without-NeedV.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/CTwoNestM.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/request-CTwoNestM.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/artifact-CTwoNestM.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/CTwoNestM-without-Idx.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/request-CTwoNestM-without-Idx.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/artifact-CTwoNestM-without-Idx.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/CTwoNestM-without-KFill.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/request-CTwoNestM-without-KFill.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/artifact-CTwoNestM-without-KFill.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/CTwoNestM-without-NeedW.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/request-CTwoNestM-without-NeedW.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/artifact-CTwoNestM-without-NeedW.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/CTwoSibM.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/request-CTwoSibM.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/artifact-CTwoSibM.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/CTwoSibM-without-Idx.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/request-CTwoSibM-without-Idx.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/artifact-CTwoSibM-without-Idx.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/CTwoSibM-without-KFill.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/request-CTwoSibM-without-KFill.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/artifact-CTwoSibM-without-KFill.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/CTwoSibM-without-NeedW.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/request-CTwoSibM-without-NeedW.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/artifact-CTwoSibM-without-NeedW.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/CTwoU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/request-CTwoU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/artifact-CTwoU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/CTwoU-without-Idx.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/request-CTwoU-without-Idx.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/artifact-CTwoU-without-Idx.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/CTwoU-without-Two.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/request-CTwoU-without-Two.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/artifact-CTwoU-without-Two.json" } ]

/-- Every base model rejects each row, and each single removal of a rule or of the index declaration
accepts one, so every rule and the index are necessary. Codes and acceptance agree. -/
example : placementControls.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("empty", ["NeedN"], true), ("nV", ["mandatoryField"], true), ("nK", ["KFill"], true), ("nKV", ["KFill"], true)],
      [("empty", ["NeedN"], true), ("nV", [], true), ("nK", ["KFill"], true), ("nKV", ["KFill"], true)],
      [("empty", ["NeedN"], true), ("nV", ["mandatoryField"], true), ("nK", [], true), ("nKV", [], true)],
      [("empty", [], true), ("nV", ["mandatoryField"], true), ("nK", ["KFill"], true), ("nKV", ["KFill"], true)],
      [("empty", ["Two"], true), ("oneA", ["Two"], true), ("twoA", ["uniqueIndex", "uniqueIndex"], true), ("twoAZ", ["Two", "uniqueIndex", "uniqueIndex"], true)],
      [("empty", ["Two"], true), ("oneA", ["Two"], true), ("twoA", [], true), ("twoAZ", ["Two"], true)],
      [("empty", [], true), ("oneA", [], true), ("twoA", ["uniqueIndex", "uniqueIndex"], true), ("twoAZ", ["uniqueIndex", "uniqueIndex"], true)],
      [("empty", ["Two"], true), ("oneA", ["Two"], true), ("twoA", ["uniqueIndex", "uniqueIndex"], true)],
      [("empty", ["Two"], true), ("oneA", ["Two"], true), ("twoA", [], true)],
      [("empty", [], true), ("oneA", [], true), ("twoA", ["uniqueIndex", "uniqueIndex"], true)],
      [("none", ["NeedV"], true), ("empty", ["NeedV"], true), ("v", ["mandatoryField"], true), ("k", ["KFill", "NeedV"], true), ("kv", ["KFill"], true)],
      [("none", ["NeedV"], true), ("empty", ["NeedV"], true), ("v", [], true), ("k", ["KFill", "NeedV"], true), ("kv", ["KFill"], true)],
      [("none", ["NeedV"], true), ("empty", ["NeedV"], true), ("v", ["mandatoryField"], true), ("k", ["NeedV"], true), ("kv", [], true)],
      [("none", [], true), ("empty", [], true), ("v", ["mandatoryField"], true), ("k", ["KFill"], true), ("kv", ["KFill"], true)],
      [("empty", ["NeedW"], true), ("w", ["mandatoryField"], true), ("wk", ["KFill"], true), ("wNoRK", ["mandatoryField", "mandatoryField"], true)],
      [("empty", ["NeedW"], true), ("w", [], true), ("wk", ["KFill"], true), ("wNoRK", ["mandatoryField"], true)],
      [("empty", ["NeedW"], true), ("w", ["mandatoryField"], true), ("wk", [], true), ("wNoRK", ["mandatoryField", "mandatoryField"], true)],
      [("empty", [], true), ("w", ["mandatoryField"], true), ("wk", ["KFill"], true), ("wNoRK", ["mandatoryField", "mandatoryField"], true)],
      [("empty", ["NeedW"], true), ("w", ["mandatoryField"], true), ("wk", ["KFill"], true), ("wN1", ["mandatoryField", "mandatoryField"], true)],
      [("empty", ["NeedW"], true), ("w", [], true), ("wk", ["KFill"], true), ("wN1", ["mandatoryField"], true)],
      [("empty", ["NeedW"], true), ("w", ["mandatoryField"], true), ("wk", [], true), ("wN1", ["mandatoryField", "mandatoryField"], true)],
      [("empty", [], true), ("w", ["mandatoryField"], true), ("wk", ["KFill"], true), ("wN1", ["mandatoryField", "mandatoryField"], true)],
      [("empty", ["Two"], true), ("oneA", ["Two"], true), ("twoA", ["uniqueIndex", "uniqueIndex"], true), ("twoAr1", ["uniqueIndex", "uniqueIndex"], true)],
      [("empty", ["Two"], true), ("oneA", ["Two"], true), ("twoA", [], true), ("twoAr1", [], true)],
      [("empty", [], true), ("oneA", [], true), ("twoA", ["uniqueIndex", "uniqueIndex"], true), ("twoAr1", ["uniqueIndex", "uniqueIndex"], true)]] := by
  native_decide

example : placementControls.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

end A12Kernel.Dm.IndexSampleControlLocks
