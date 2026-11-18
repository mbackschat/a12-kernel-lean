module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.ComputationTableControlLocks
public meta import A12Kernel.Reference.Dm.ComputationTableControlLocks
public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # The computation-table controls over the models and targets Q3's admission refuses

[FC1b](../../../docs/PLAN.md#q2-full-coverage-programme) widens Q3's analysis to models holding authored rules
the profile refuses, suppressed error codes, Confirm targets and index nominations. The
[capture](../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/MANIFEST.sha256) holds
fifteen models, each table reusing `QTable`'s probes, a precondition's state read off a status probe.

`QAdmit` ranges over a Number `A` (0 to 9) absent, empty and at each value, a String `S` absent, empty, `A`, `B`
and `x`, a Date `D` absent or in the past, which the authored rule `Late`, `[D] < Today`, reports, and a Confirm
`C0` absent or `true`:

| Table | Reads | Answer |
|---|---|---|
| `Auth` | `QTable`'s `Gap` beside the authored temporal rule | `Gap`'s answers: an authored rule constrains no table |
| `SupRead` | `SupN`, `[A] / 4` into a whole-number target under the preamble suppressing `MVK_INVALID_COMPARE_DEC_PLACES`, against 1 | aborts where the quotient has a fraction: the suppressed scale class leaves a rejected attempt, read as poison |
| `EnRead` | `En`, `[S]` into an Enumeration of `A` and `B` under the preamble suppressing `MVK_ERROR_INVALID_ENUM_CALCULATION`, against `A` and `B` | aborts at `x`, an undeclared text the target rejects, and falls through where `S` is unfilled |
| `CfRead` | the Confirm `Cf`, computed `True` above `A` 5 and below 2, by `[Cf] == True` and `FieldNotFilled(Cf)` | no gap: an unset Confirm is unfilled |
| `Cf` | the Confirm target's own table | a gap at `A` 2 to 5, where `Cf` stays unset; elsewhere it computes `true` |
| `CfNe` | `[Cf] != True`, then `[Cf] == True` | no gap: an unset Confirm compares as `False` |
| `CopyRead` | `CfCopy`, a copy of `C0`, by `[CfCopy] == True` and `FieldNotFilled(CfCopy)` | no gap: the copy holds `true` or no value |

`QIndex` nominates the Enumeration `K2` in the fixed group `N` and `K` in the repeatable `R` of two slots, neither
declaring a default, over `N` absent or holding each key state beside `V2` absent or `v`, and `R` absent, with one
row of each key state beside `V` absent or `v`, or with two rows of filled or empty keys. `NT` reads `[N/K2]` from
the root and `RT` reads `[K]` in each row, each against `A` and `B`. Over every document `NT` falls through at an
empty key, while `RT` aborts there, since the empty key of an instantiated row draws `mandatoryField` in the compute
call too and a read of it is poison. Over the documents Q3 searches, where no index finding stands, `RT` never
aborts, a row's index being mandatory and unique, while `NT` still falls through, since `N` holding only an empty
key holds nothing.

`QIdxKind` and the twelve `Gate` models measure the compute call's account of a fixed nomination's mandatory
check ([spec/03 §B.4](../../../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique)):
the group holds content only through a cell of a field some computation of the model references, so a key read
beside an unreferenced filled field reads as a clean empty, with no finding, whatever the key's kind or the read's
place; a referenced filled field, through an operation, a precondition, group presence, a subgroup or an operand no
scan reaches, draws `mandatoryField` and poisons the key; a referenced empty field draws nothing; and a declared
default is staged where the check would fire, so `GateDefault` computes `A` where `GateDefaultKey`, reading only
the key, stores nothing.

The [layout capture](../../../evidence/kernel-31.3.1/captures/fc1b-index-layouts-2026-11-15/MANIFEST.sha256) measures
the other layouts `indexRoles` admits. A fixed nomination inside a repeatable row, its key read by a computation
declared in that row, draws the finding beside a filled field of the nomination that no computation references, as
Lean's account of the row computation's implicit reads predicts; the measurement does not isolate that cause. A repeatable row below
a fixed nomination counts as content, an empty row included, only when a computation references a field of its group.
A computed field inside the nomination never counts, read or not; the
[inner capture](../../../evidence/kernel-31.3.1/captures/fc1b-index-inner-2026-11-15/MANIFEST.sha256) adds that field
inside a nomination in a repeatable row and computed by a declaration inside the nomination itself, at the root and in
the row, with the same result. Every row agrees with the Kernel's computed outcomes and formal-error channel on both
strategies; each answer is then judged by Lean alone over the same run of the model. -/

namespace A12Kernel.Dm.ComputationTableAdmissionLocks

open Lean SampleAcceptanceCapture ComputeCapture ComputationTableControlLocks

/-- Whether `Cf` holds `true` exactly where its own scan selects an alternative and stays unset otherwise. -/
private def confirmFollowsScan (all : List (List ComputedOutcome)) : Option Bool := do
  let checks ← all.mapM fun o => do
    let states ← [1, 2].mapM fun i => stateOf o s!"CfAlt{i}"
    let target := (o.find? (·.pointer == "Probe/Cf")).map (·.outcome)
    pure <| target == match scan states with
      | .selects _ => some "value true"
      | _ => none
  pure (checks.all id)

/-- `QAdmit`'s reader tables, and the Confirm target's own table with its target, over one agreeing run. -/
private def admit : Option (List (Answers × Bool) × Answers × Bool) := do
  let all ← agreedOutcomes
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/QAdmit.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/request-QAdmit.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/artifact-QAdmit.json")
  let readers ← ["Auth", "SupRead", "EnRead", "CfRead", "CfNe", "CopyRead"].mapM fun t =>
    do pure (← answersOver all t, ← followsScanOver all t)
  pure (readers, ← answersOver all "Cf", ← confirmFollowsScan all)

/-- `QAdmit.json` agrees with the Kernel on every row; `Auth` answers as `Gap` does; a suppressed scale or
Enumeration class leaves a rejected attempt that aborts its reader's scan; an unset Confirm reads as unfilled;
an unset one compares as `False`; a Confirm copy holds `true` or no value; and the Confirm target computes `true`
exactly where its scan selects. -/
example : admit == some (
    [answer true [true, true] false true false, answer true [true, true] false false true,
      answer true [true, true] false true true, answer true [true, true] false false false,
      answer true [true, true] false false false, answer true [true, true] false false false].map (·, true),
    answer true [true, true] false true false, true) := by
  native_decide

private def indexModel : String :=
  include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/QIndex.json"

private def indexRequest : String :=
  include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/request-QIndex.json"

private def indexArtifact : String :=
  include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/artifact-QIndex.json"

/-- Per request row in order, whether Lean's full validation codes equal the Kernel's and draw no index
finding: the second is Q3's searched documents, whose index checks hold. -/
private def indexSearched : Option (List (Bool × Bool)) := do
  let dm ← ((parseModelJson indexModel).bind (readModel ·)).toOption
  let request ← (Json.parse indexRequest).toOption
  let artifact ← (Json.parse indexArtifact).toOption
  let world := SampleAcceptanceCapture.requestWorld request
  let requested ← (request.getObjValAs? (Array Json) "rows").toOption
  let observed ← (artifact.getObjValAs? (Array Json) "rows").toOption
  let sort (codes : List String) := (codes.toArray.qsort (· < ·)).toList
  let codes := CaptureCodes.prepareCodes world dm
  requested.toList.mapM fun row => do
    let name ← (row.getObjValAs? String "name").toOption
    let doc ← (row.getObjVal? "documentInline").toOption
    let kernelRow ← observed.find? fun o => (o.getObjValAs? String "name").toOption == some name
    let kernel := sort (← CaptureCodes.kernelCodes kernelRow)
    pure (kernel == sort (← codes.bind (·.codesWithIndex doc)),
      !kernel.any fun code => code == "mandatoryField" || code == "uniqueIndex")

/-- `NT` and `RT` in each row of `R`, over every document and over the searched ones, from one agreeing run. -/
private def index : Option (Bool × List Answers × Bool) := do
  let all ← agreedOutcomes indexModel indexRequest indexArtifact
  let flags ← indexSearched
  let searched := (all.zip flags).filterMap fun (o, _, s) => if s then some o else none
  let over (docs : List (List ComputedOutcome)) : Option (List Answers) := do
    pure ([← answersOver docs "NT"] ++
      (← ["R", "R[2]"].mapM fun row => answersOver (rowOutcomes docs row "RTGuardS") "RT"))
  let follows ← ([followsScanOver all "NT"] ++ ["R", "R[2]"].map fun row =>
    followsScanOver (rowOutcomes all row "RTGuardS") "RT").mapM id
  pure (flags.all (·.1), (← over all) ++ (← over searched), follows.all id)

/-- `QIndex.json` agrees with the Kernel's computed outcomes on every row and with its validation codes, and
the searched documents keep `NT`'s gap, `N` holding only its empty key, while `RT`'s abort at an empty or
duplicated row key leaves with the index's findings. -/
example : index == some (true,
    [answer true [true, true] false true false, answer true [true, true] false false true,
      answer true [true, true] false false true,
      answer true [true, true] false true false, answer true [true, true] false false false,
      answer true [true, true] false false false], true) := by
  native_decide

/-- `QIdxKind.json` agrees with the Kernel on every row: a fixed nomination's empty String, Number or
Enumeration key, read through an operation or a precondition beside an unreferenced filled field, is a clean
empty with no finding. -/
example : ComputeCapture.agreed
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/QIdxKind.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/request-QIdxKind.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/artifact-QIdxKind.json") = true := by
  native_decide

/-- Each `Gate` model agrees with the Kernel's computed outcomes and formal-error channel on every row, so Lean
counts a fixed nomination's content in a compute call through referenced fields alone, and stages its default
where that check would fire. -/
example : [
    ComputeCapture.agreed
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/GateKey.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/request-GateKey.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/artifact-GateKey.json"),
    ComputeCapture.agreed
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/GateSame.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/request-GateSame.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/artifact-GateSame.json"),
    ComputeCapture.agreed
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/GateOther.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/request-GateOther.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/artifact-GateOther.json"),
    ComputeCapture.agreed
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/GateRoot.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/request-GateRoot.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/artifact-GateRoot.json"),
    ComputeCapture.agreed
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/GatePre.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/request-GatePre.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/artifact-GatePre.json"),
    ComputeCapture.agreed
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/GateGroup.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/request-GateGroup.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/artifact-GateGroup.json"),
    ComputeCapture.agreed
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/GateSub.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/request-GateSub.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/artifact-GateSub.json"),
    ComputeCapture.agreed
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/GateStatic.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/request-GateStatic.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/artifact-GateStatic.json"),
    ComputeCapture.agreed
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/GateEmpty.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/request-GateEmpty.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/artifact-GateEmpty.json"),
    ComputeCapture.agreed
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/GateDefaultKey.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/request-GateDefaultKey.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/artifact-GateDefaultKey.json"),
    ComputeCapture.agreed
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/GateDefault.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/request-GateDefault.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/artifact-GateDefault.json"),
    ComputeCapture.agreed
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/GateNoDefault.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/request-GateNoDefault.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/artifact-GateNoDefault.json")
    ] == List.replicate 12 true := by
  native_decide

/-- Each layout model agrees with the Kernel's computed outcomes and formal-error channel on every row, so Lean
counts a nested nomination's row fields, a row below a nomination only through a referenced field of its group, and
no computed field. -/
example : [
    ComputeCapture.agreed
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-layouts-2026-11-15/LayNestKey.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-layouts-2026-11-15/request-LayNestKey.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-layouts-2026-11-15/artifact-LayNestKey.json"),
    ComputeCapture.agreed
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-layouts-2026-11-15/LayNestOther.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-layouts-2026-11-15/request-LayNestOther.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-layouts-2026-11-15/artifact-LayNestOther.json"),
    ComputeCapture.agreed
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-layouts-2026-11-15/LayRowsKey.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-layouts-2026-11-15/request-LayRowsKey.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-layouts-2026-11-15/artifact-LayRowsKey.json"),
    ComputeCapture.agreed
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-layouts-2026-11-15/LayRowsRef.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-layouts-2026-11-15/request-LayRowsRef.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-layouts-2026-11-15/artifact-LayRowsRef.json"),
    ComputeCapture.agreed
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-layouts-2026-11-15/LayCompKey.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-layouts-2026-11-15/request-LayCompKey.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-layouts-2026-11-15/artifact-LayCompKey.json"),
    ComputeCapture.agreed
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-layouts-2026-11-15/LayCompRead.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-layouts-2026-11-15/request-LayCompRead.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-layouts-2026-11-15/artifact-LayCompRead.json")
    ] == List.replicate 6 true := by
  native_decide

/-- Each inner-layout model agrees with the Kernel's computed outcomes and formal-error channel on every row, so
Lean counts no computed field inside a nomination, whether the nomination lies in a repeatable row or the
declaration lies inside the nomination. -/
example : [
    ComputeCapture.agreed
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-inner-2026-11-15/LayNestCompKey.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-inner-2026-11-15/request-LayNestCompKey.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-inner-2026-11-15/artifact-LayNestCompKey.json"),
    ComputeCapture.agreed
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-inner-2026-11-15/LayNestCompRead.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-inner-2026-11-15/request-LayNestCompRead.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-inner-2026-11-15/artifact-LayNestCompRead.json"),
    ComputeCapture.agreed
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-inner-2026-11-15/LayDeclKey.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-inner-2026-11-15/request-LayDeclKey.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-inner-2026-11-15/artifact-LayDeclKey.json"),
    ComputeCapture.agreed
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-inner-2026-11-15/LayDeclRead.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-inner-2026-11-15/request-LayDeclRead.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-inner-2026-11-15/artifact-LayDeclRead.json"),
    ComputeCapture.agreed
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-inner-2026-11-15/LayNestDeclKey.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-inner-2026-11-15/request-LayNestDeclKey.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-inner-2026-11-15/artifact-LayNestDeclKey.json"),
    ComputeCapture.agreed
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-inner-2026-11-15/LayNestDeclRead.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-inner-2026-11-15/request-LayNestDeclRead.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-inner-2026-11-15/artifact-LayNestDeclRead.json")
    ] == List.replicate 6 true := by
  native_decide

/-- A row below a fixed nomination counts when the only computation of its group targets a field there,
behind a guard that is false: the target's implicit row guard reads the group, so the empty rows draw the
finding and the root's read of the empty key stores nothing, while the same documents without that
computation compute 1 ([row-target checkpoint](../../../docs/sources/fc1b-computation-table-probes.md#src-fc1b-index-row-target)). -/
example : [
    ComputeCapture.agreed
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-row-target-2026-11-18/target-only-true.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-row-target-2026-11-18/request-target-only-true.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-row-target-2026-11-18/artifact-target-only-true.json"),
    ComputeCapture.agreed
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-row-target-2026-11-18/target-only-false.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-row-target-2026-11-18/request-target-only-false.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1b-index-row-target-2026-11-18/artifact-target-only-false.json")
    ] == [true, true] := by
  native_decide

end A12Kernel.Dm.ComputationTableAdmissionLocks
