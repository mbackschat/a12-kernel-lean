module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # Group lists, group counts and starred operands across a keyed join

The [capture](../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/MANIFEST.sha256) joins two String-keyed repeatable siblings `R1` and `R2`, each holding a
String `V`, below a non-repeatable root `P`, by one rule `J` in `R1` reporting on its `V`, as the
[list-leaf capture](../../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/MANIFEST.sha256)
does. Its admitted `JR…` models hold `AllGroupsFilled`, `AtLeastOneGroupFilled` and
`GroupsNotCollectivelyFilled` over both sides, `NoGroupFilled` and `NotAllGroupsFilled` beside a presence,
`NumberOfFilledGroups` over both sides, starred group and field operands of either side beside the pair, and a
side as a group operand of a field list or count. Each reads fourteen rows, ten pairing, separating or omitting
one row per side and four holding two rows on one side or both.

Six check-only models are refused: the two negative group lists as the whole condition, and four starred
operands beside a partner read that never read the error field. Each runtime row's Kernel codes are compared
with Lean's and its acceptance under both relations with `sampleAcceptance`'s; each check-only model's classes
with the ones Lean's reader gives its rules. -/

namespace A12Kernel.Dm.IndexJoinGroupListLocks

open Lean CaptureCodes

private def controls : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/JRAllBoth.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/request-JRAllBoth.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/artifact-JRAllBoth.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/JRAnyBoth.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/request-JRAnyBoth.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/artifact-JRAnyBoth.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/JRCntEq1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/request-JRCntEq1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/artifact-JRCntEq1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/JRCntGt1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/request-JRCntGt1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/artifact-JRCntGt1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/JRCntLt2G.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/request-JRCntLt2G.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/artifact-JRCntLt2G.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/JRGncfBoth.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/request-JRGncfBoth.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/artifact-JRGncfBoth.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/JRNoneRight.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/request-JRNoneRight.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/artifact-JRNoneRight.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/JRNotAllG.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/request-JRNotAllG.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/artifact-JRNotAllG.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/JRSideFldAll.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/request-JRSideFldAll.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/artifact-JRSideFldAll.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/JRSideFldCnt.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/request-JRSideFldCnt.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/artifact-JRSideFldCnt.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/JRSideFldNone.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/request-JRSideFldNone.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/artifact-JRSideFldNone.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/JRStarFldAny.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/request-JRStarFldAny.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/artifact-JRStarFldAny.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/JRStarFldCntV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/request-JRStarFldCntV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/artifact-JRStarFldCntV.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/JRStarGrpAnyV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/request-JRStarGrpAnyV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/artifact-JRStarGrpAnyV.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/JRStarGrpCntV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/request-JRStarGrpCntV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/artifact-JRStarGrpCntV.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/JRStarGrpOwnV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/request-JRStarGrpOwnV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/artifact-JRStarGrpOwnV.json" } ]

/-- Each side reads as a fixed group at its joined row, an unmatched side as an empty row, and a starred
operand of a side as every row of that side: each runtime row fires as the Kernel does. -/
example : controls.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("bothV", ["AllBoth"], true), ("bothVDiff", ["AllBoth"], true), ("errVOnly", ["AllBoth"], true), ("partVOnly", ["AllBoth"], true), ("keysOnly", ["AllBoth"], true), ("errUnmatchedV", [], true), ("partUnmatchedV", [], true), ("apartV", [], true), ("errUnmatchedKey", [], true), ("partUnmatchedKey", [], true), ("twoRight", ["AllBoth"], true), ("twoRightKeys", ["AllBoth"], true), ("twoLeft", ["AllBoth"], true), ("twoEach", ["AllBoth", "AllBoth"], true)],
      [("bothV", ["AnyBoth"], true), ("bothVDiff", ["AnyBoth"], true), ("errVOnly", ["AnyBoth"], true), ("partVOnly", ["AnyBoth"], true), ("keysOnly", ["AnyBoth"], true), ("errUnmatchedV", ["AnyBoth"], true), ("partUnmatchedV", ["AnyBoth"], true), ("apartV", ["AnyBoth", "AnyBoth"], true), ("errUnmatchedKey", ["AnyBoth"], true), ("partUnmatchedKey", ["AnyBoth"], true), ("twoRight", ["AnyBoth", "AnyBoth"], true), ("twoRightKeys", ["AnyBoth", "AnyBoth"], true), ("twoLeft", ["AnyBoth", "AnyBoth"], true), ("twoEach", ["AnyBoth", "AnyBoth"], true)],
      [("bothV", [], true), ("bothVDiff", [], true), ("errVOnly", [], true), ("partVOnly", [], true), ("keysOnly", [], true), ("errUnmatchedV", ["CntEq1"], true), ("partUnmatchedV", ["CntEq1"], true), ("apartV", ["CntEq1", "CntEq1"], true), ("errUnmatchedKey", ["CntEq1"], true), ("partUnmatchedKey", ["CntEq1"], true), ("twoRight", ["CntEq1"], true), ("twoRightKeys", ["CntEq1"], true), ("twoLeft", ["CntEq1"], true), ("twoEach", [], true)],
      [("bothV", ["CntGt1"], true), ("bothVDiff", ["CntGt1"], true), ("errVOnly", ["CntGt1"], true), ("partVOnly", ["CntGt1"], true), ("keysOnly", ["CntGt1"], true), ("errUnmatchedV", [], true), ("partUnmatchedV", [], true), ("apartV", [], true), ("errUnmatchedKey", [], true), ("partUnmatchedKey", [], true), ("twoRight", ["CntGt1"], true), ("twoRightKeys", ["CntGt1"], true), ("twoLeft", ["CntGt1"], true), ("twoEach", ["CntGt1", "CntGt1"], true)],
      [("bothV", [], true), ("bothVDiff", [], true), ("errVOnly", [], true), ("partVOnly", [], true), ("keysOnly", [], true), ("errUnmatchedV", ["CntLt2G"], true), ("partUnmatchedV", [], true), ("apartV", ["CntLt2G"], true), ("errUnmatchedKey", [], true), ("partUnmatchedKey", [], true), ("twoRight", [], true), ("twoRightKeys", [], true), ("twoLeft", ["CntLt2G"], true), ("twoEach", [], true)],
      [("bothV", [], true), ("bothVDiff", [], true), ("errVOnly", [], true), ("partVOnly", [], true), ("keysOnly", [], true), ("errUnmatchedV", ["GncfBoth"], true), ("partUnmatchedV", ["GncfBoth"], true), ("apartV", ["GncfBoth", "GncfBoth"], true), ("errUnmatchedKey", ["GncfBoth"], true), ("partUnmatchedKey", ["GncfBoth"], true), ("twoRight", ["GncfBoth"], true), ("twoRightKeys", ["GncfBoth"], true), ("twoLeft", ["GncfBoth"], true), ("twoEach", [], true)],
      [("bothV", [], true), ("bothVDiff", [], true), ("errVOnly", [], true), ("partVOnly", [], true), ("keysOnly", [], true), ("errUnmatchedV", ["NoneRight"], true), ("partUnmatchedV", [], true), ("apartV", ["NoneRight"], true), ("errUnmatchedKey", [], true), ("partUnmatchedKey", [], true), ("twoRight", [], true), ("twoRightKeys", [], true), ("twoLeft", ["NoneRight"], true), ("twoEach", [], true)],
      [("bothV", [], true), ("bothVDiff", [], true), ("errVOnly", [], true), ("partVOnly", [], true), ("keysOnly", [], true), ("errUnmatchedV", ["NotAllG"], true), ("partUnmatchedV", [], true), ("apartV", ["NotAllG"], true), ("errUnmatchedKey", [], true), ("partUnmatchedKey", [], true), ("twoRight", [], true), ("twoRightKeys", [], true), ("twoLeft", ["NotAllG"], true), ("twoEach", [], true)],
      [("bothV", ["SideFldAll"], true), ("bothVDiff", ["SideFldAll"], true), ("errVOnly", [], true), ("partVOnly", [], true), ("keysOnly", [], true), ("errUnmatchedV", [], true), ("partUnmatchedV", [], true), ("apartV", [], true), ("errUnmatchedKey", [], true), ("partUnmatchedKey", [], true), ("twoRight", ["SideFldAll"], true), ("twoRightKeys", [], true), ("twoLeft", ["SideFldAll"], true), ("twoEach", ["SideFldAll", "SideFldAll"], true)],
      [("bothV", ["SideFldCnt"], true), ("bothVDiff", ["SideFldCnt"], true), ("errVOnly", [], true), ("partVOnly", [], true), ("keysOnly", [], true), ("errUnmatchedV", [], true), ("partUnmatchedV", [], true), ("apartV", [], true), ("errUnmatchedKey", [], true), ("partUnmatchedKey", [], true), ("twoRight", ["SideFldCnt"], true), ("twoRightKeys", [], true), ("twoLeft", ["SideFldCnt"], true), ("twoEach", ["SideFldCnt", "SideFldCnt"], true)],
      [("bothV", [], true), ("bothVDiff", [], true), ("errVOnly", [], true), ("partVOnly", [], true), ("keysOnly", [], true), ("errUnmatchedV", ["SideFldNone"], true), ("partUnmatchedV", [], true), ("apartV", ["SideFldNone"], true), ("errUnmatchedKey", [], true), ("partUnmatchedKey", [], true), ("twoRight", [], true), ("twoRightKeys", [], true), ("twoLeft", ["SideFldNone"], true), ("twoEach", [], true)],
      [("bothV", ["StarFldAny"], true), ("bothVDiff", ["StarFldAny"], true), ("errVOnly", [], true), ("partVOnly", [], true), ("keysOnly", [], true), ("errUnmatchedV", [], true), ("partUnmatchedV", [], true), ("apartV", [], true), ("errUnmatchedKey", [], true), ("partUnmatchedKey", [], true), ("twoRight", ["StarFldAny"], true), ("twoRightKeys", [], true), ("twoLeft", ["StarFldAny"], true), ("twoEach", ["StarFldAny", "StarFldAny"], true)],
      [("bothV", [], true), ("bothVDiff", [], true), ("errVOnly", [], true), ("partVOnly", [], true), ("keysOnly", [], true), ("errUnmatchedV", [], true), ("partUnmatchedV", [], true), ("apartV", [], true), ("errUnmatchedKey", [], true), ("partUnmatchedKey", [], true), ("twoRight", ["StarFldCntV"], true), ("twoRightKeys", [], true), ("twoLeft", [], true), ("twoEach", ["StarFldCntV", "StarFldCntV"], true)],
      [("bothV", ["StarGrpAnyV"], true), ("bothVDiff", ["StarGrpAnyV"], true), ("errVOnly", [], true), ("partVOnly", [], true), ("keysOnly", [], true), ("errUnmatchedV", [], true), ("partUnmatchedV", [], true), ("apartV", [], true), ("errUnmatchedKey", [], true), ("partUnmatchedKey", [], true), ("twoRight", ["StarGrpAnyV"], true), ("twoRightKeys", [], true), ("twoLeft", ["StarGrpAnyV"], true), ("twoEach", ["StarGrpAnyV", "StarGrpAnyV"], true)],
      [("bothV", [], true), ("bothVDiff", [], true), ("errVOnly", [], true), ("partVOnly", [], true), ("keysOnly", [], true), ("errUnmatchedV", [], true), ("partUnmatchedV", [], true), ("apartV", [], true), ("errUnmatchedKey", [], true), ("partUnmatchedKey", [], true), ("twoRight", ["StarGrpCntV"], true), ("twoRightKeys", [], true), ("twoLeft", [], true), ("twoEach", ["StarGrpCntV", "StarGrpCntV"], true)],
      [("bothV", [], true), ("bothVDiff", [], true), ("errVOnly", [], true), ("partVOnly", [], true), ("keysOnly", [], true), ("errUnmatchedV", [], true), ("partUnmatchedV", [], true), ("apartV", [], true), ("errUnmatchedKey", [], true), ("partUnmatchedKey", [], true), ("twoRight", [], true), ("twoRightKeys", [], true), ("twoLeft", ["StarGrpOwnV"], true), ("twoEach", ["StarGrpOwnV", "StarGrpOwnV"], true)]] := by
  native_decide

example : controls.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

/-- The 31.3.1 model check's codes per check-only model. -/
private def modelCheck : String := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/model-check.json"

private def checkOnlyNames : List String := ["JRNoneBoth", "JRNotAllBoth", "JRStarFldCnt", "JRStarGrpAll", "JRStarGrpCnt", "JRStarGrpOwn"]

/-- The Kernel's classes per model `keep` selects in a capture's `model-check.json`. -/
private def kernelClasses (modelCheck : String) (keep : String → Bool) : Option (List (String × List String)) := do
  let checks ← ((Json.parse modelCheck).toOption >>= (·.getObjValAs? (Array Json) "checks" |>.toOption))
  let classes ← checks.toList.mapM fun check => do
    let model ← (check.getObjValAs? String "model").toOption
    let codes ← (check.getObjValAs? (Array String) "codes").toOption
    pure ((model.dropEnd 5).toString, codes.toList)
  pure (classes.filter (keep ·.1))

private def checkOnly : List (String × String) := [
  ("JRNoneBoth", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/JRNoneBoth.json"),
  ("JRNotAllBoth", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/JRNotAllBoth.json"),
  ("JRStarFldCnt", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/JRStarFldCnt.json"),
  ("JRStarGrpAll", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/JRStarGrpAll.json"),
  ("JRStarGrpCnt", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/JRStarGrpCnt.json"),
  ("JRStarGrpOwn", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/JRStarGrpOwn.json")]

/-- The classes Lean's reader gives a model's rules, each once, in first-refusal order. -/
private def leanClasses (checkOnly : List (String × String)) : Option (List (String × List String)) :=
  checkOnly.mapM fun (name, text) => do
    let dm ← ((parseModelJson text).bind (readModel ·)).toOption
    let language ← Language.ofCode? dm.conditionLanguage
    let classes := dm.rules.flatMap fun rule => match checkValidationRule dm language rule with
      | .ok _ => []
      | .error refusal => if refusal.kernelClasses.isEmpty then [refusal.detail] else refusal.kernelClasses
    pure (name, classes.eraseDups)

/-- The negative group lists alone draw `MVK_PARALLEL_ITERATION_INVALID`, and the starred operands without
a read of the error field draw the class the Kernel gives each. -/
example : (do
    let kernel ← kernelClasses modelCheck checkOnlyNames.contains
    let lean ← leanClasses checkOnly
    pure (kernel.length, (kernel.zip lean).all fun ((k, kc), (l, lc)) => k == l && kc == lc)) =
    some (6, true) := by
  native_decide

/-! ## Contradiction controls

The [controls capture](../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/MANIFEST.sha256) forces each admitted leaf shape with rules in `P` reporting on a
String `Z`, each ending `Or FieldFilled(Z)`, which ask or forbid a row or a filled `V` on either side, and with
`PinK1` and `PinK2` holding both keys at `a`: `JRAllBothU` and `JRCntGt1U` force a key-only row on each side,
`JRSideFldAllU`, `JRSideFldCntU` and `JRFldCntU` a filled `V` on each, so the two rows pair; `JRAnyBothU` asks any
`R1` row; `JRGncfBothU` and `JRCntEq1U` an `R1` row without a partner, and `JRNoneRightU`, `JRNotAllGU`,
`JRCntLt2GU` and `JRSideFldNoneU` an `R1` `V` without one, whose `NoR2` removal row offers a key-only partner.
Each control comes with one model per removal of a rule, probed over rows one of which only that rule rejects,
`empty` standing in where that is the empty document, and two check-only models removing one side's index
declaration. -/

private def controlCaptures : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRAllBothU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRAllBothU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRAllBothU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRAllBothU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRAllBothU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRAllBothU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRAllBothU-without-PinK1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRAllBothU-without-PinK1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRAllBothU-without-PinK1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRAllBothU-without-PinK2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRAllBothU-without-PinK2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRAllBothU-without-PinK2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRAllBothU-without-NeedR1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRAllBothU-without-NeedR1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRAllBothU-without-NeedR1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRAllBothU-without-NeedR2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRAllBothU-without-NeedR2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRAllBothU-without-NeedR2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRCntGt1U.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRCntGt1U.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRCntGt1U.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRCntGt1U-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRCntGt1U-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRCntGt1U-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRCntGt1U-without-PinK1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRCntGt1U-without-PinK1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRCntGt1U-without-PinK1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRCntGt1U-without-PinK2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRCntGt1U-without-PinK2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRCntGt1U-without-PinK2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRCntGt1U-without-NeedR1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRCntGt1U-without-NeedR1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRCntGt1U-without-NeedR1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRCntGt1U-without-NeedR2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRCntGt1U-without-NeedR2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRCntGt1U-without-NeedR2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRAnyBothU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRAnyBothU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRAnyBothU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRAnyBothU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRAnyBothU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRAnyBothU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRAnyBothU-without-NeedR1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRAnyBothU-without-NeedR1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRAnyBothU-without-NeedR1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRGncfBothU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRGncfBothU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRGncfBothU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRGncfBothU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRGncfBothU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRGncfBothU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRGncfBothU-without-NeedR1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRGncfBothU-without-NeedR1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRGncfBothU-without-NeedR1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRGncfBothU-without-NoR2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRGncfBothU-without-NoR2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRGncfBothU-without-NoR2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRCntEq1U.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRCntEq1U.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRCntEq1U.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRCntEq1U-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRCntEq1U-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRCntEq1U-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRCntEq1U-without-NeedR1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRCntEq1U-without-NeedR1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRCntEq1U-without-NeedR1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRCntEq1U-without-NoR2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRCntEq1U-without-NoR2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRCntEq1U-without-NoR2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRNoneRightU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRNoneRightU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRNoneRightU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRNoneRightU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRNoneRightU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRNoneRightU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRNoneRightU-without-NeedV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRNoneRightU-without-NeedV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRNoneRightU-without-NeedV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRNoneRightU-without-NoR2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRNoneRightU-without-NoR2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRNoneRightU-without-NoR2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRNotAllGU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRNotAllGU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRNotAllGU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRNotAllGU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRNotAllGU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRNotAllGU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRNotAllGU-without-NeedV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRNotAllGU-without-NeedV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRNotAllGU-without-NeedV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRNotAllGU-without-NoR2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRNotAllGU-without-NoR2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRNotAllGU-without-NoR2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRCntLt2GU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRCntLt2GU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRCntLt2GU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRCntLt2GU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRCntLt2GU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRCntLt2GU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRCntLt2GU-without-NeedV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRCntLt2GU-without-NeedV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRCntLt2GU-without-NeedV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRCntLt2GU-without-NoR2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRCntLt2GU-without-NoR2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRCntLt2GU-without-NoR2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRSideFldNoneU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRSideFldNoneU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRSideFldNoneU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRSideFldNoneU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRSideFldNoneU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRSideFldNoneU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRSideFldNoneU-without-NeedV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRSideFldNoneU-without-NeedV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRSideFldNoneU-without-NeedV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRSideFldNoneU-without-NoR2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRSideFldNoneU-without-NoR2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRSideFldNoneU-without-NoR2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRSideFldAllU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRSideFldAllU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRSideFldAllU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRSideFldAllU-without-PinK1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRSideFldAllU-without-PinK1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRSideFldAllU-without-PinK1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRSideFldAllU-without-PinK2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRSideFldAllU-without-PinK2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRSideFldAllU-without-PinK2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRSideFldAllU-without-NeedV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRSideFldAllU-without-NeedV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRSideFldAllU-without-NeedV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRSideFldAllU-without-NeedV2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRSideFldAllU-without-NeedV2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRSideFldAllU-without-NeedV2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRSideFldAllU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRSideFldAllU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRSideFldAllU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRSideFldCntU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRSideFldCntU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRSideFldCntU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRSideFldCntU-without-PinK1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRSideFldCntU-without-PinK1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRSideFldCntU-without-PinK1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRSideFldCntU-without-PinK2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRSideFldCntU-without-PinK2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRSideFldCntU-without-PinK2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRSideFldCntU-without-NeedV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRSideFldCntU-without-NeedV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRSideFldCntU-without-NeedV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRSideFldCntU-without-NeedV2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRSideFldCntU-without-NeedV2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRSideFldCntU-without-NeedV2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRSideFldCntU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRSideFldCntU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRSideFldCntU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRFldCntU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRFldCntU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRFldCntU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRFldCntU-without-PinK1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRFldCntU-without-PinK1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRFldCntU-without-PinK1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRFldCntU-without-PinK2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRFldCntU-without-PinK2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRFldCntU-without-PinK2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRFldCntU-without-NeedV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRFldCntU-without-NeedV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRFldCntU-without-NeedV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRFldCntU-without-NeedV2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRFldCntU-without-NeedV2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRFldCntU-without-NeedV2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRFldCntU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/request-JRFldCntU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/artifact-JRFldCntU-without-J.json" } ]

/-- Each control rejects every row, and each removal of one rule accepts exactly the row only that rule rejects:
a key-only side counts as a filled group and its key as a filled field, and an unmatched side as neither. -/
example : controlCaptures.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("empty", ["NeedR1", "NeedR2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedR1", ["NeedR1"], true), ("forNeedR2", ["NeedR2"], true)],
      [("empty", ["NeedR1", "NeedR2"], true), ("forJ", [], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedR1", ["NeedR1"], true), ("forNeedR2", ["NeedR2"], true)],
      [("empty", ["NeedR1", "NeedR2"], true), ("forJ", ["J"], true), ("forPinK1", [], true), ("forPinK2", ["PinK2"], true), ("forNeedR1", ["NeedR1"], true), ("forNeedR2", ["NeedR2"], true)],
      [("empty", ["NeedR1", "NeedR2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", [], true), ("forNeedR1", ["NeedR1"], true), ("forNeedR2", ["NeedR2"], true)],
      [("empty", ["NeedR2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedR1", [], true), ("forNeedR2", ["NeedR2"], true)],
      [("empty", ["NeedR1"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedR1", ["NeedR1"], true), ("forNeedR2", [], true)],
      [("empty", ["NeedR1", "NeedR2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedR1", ["NeedR1"], true), ("forNeedR2", ["NeedR2"], true)],
      [("empty", ["NeedR1", "NeedR2"], true), ("forJ", [], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedR1", ["NeedR1"], true), ("forNeedR2", ["NeedR2"], true)],
      [("empty", ["NeedR1", "NeedR2"], true), ("forJ", ["J"], true), ("forPinK1", [], true), ("forPinK2", ["PinK2"], true), ("forNeedR1", ["NeedR1"], true), ("forNeedR2", ["NeedR2"], true)],
      [("empty", ["NeedR1", "NeedR2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", [], true), ("forNeedR1", ["NeedR1"], true), ("forNeedR2", ["NeedR2"], true)],
      [("empty", ["NeedR2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedR1", [], true), ("forNeedR2", ["NeedR2"], true)],
      [("empty", ["NeedR1"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedR1", ["NeedR1"], true), ("forNeedR2", [], true)],
      [("empty", ["NeedR1"], true), ("forJ", ["J"], true)],
      [("empty", ["NeedR1"], true), ("forJ", [], true)],
      [("empty", [], true), ("forJ", ["J"], true)],
      [("empty", ["NeedR1"], true), ("forJ", ["J"], true), ("forNoR2", ["NoR2"], true)],
      [("empty", ["NeedR1"], true), ("forJ", [], true), ("forNoR2", ["NoR2"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forNoR2", ["NoR2"], true)],
      [("empty", ["NeedR1"], true), ("forJ", ["J"], true), ("forNoR2", [], true)],
      [("empty", ["NeedR1"], true), ("forJ", ["J"], true), ("forNoR2", ["NoR2"], true)],
      [("empty", ["NeedR1"], true), ("forJ", [], true), ("forNoR2", ["NoR2"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forNoR2", ["NoR2"], true)],
      [("empty", ["NeedR1"], true), ("forJ", ["J"], true), ("forNoR2", [], true)],
      [("empty", ["NeedV1"], true), ("forJ", ["J"], true), ("forNoR2", ["NoR2"], true)],
      [("empty", ["NeedV1"], true), ("forJ", [], true), ("forNoR2", ["NoR2"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forNoR2", ["NoR2"], true)],
      [("empty", ["NeedV1"], true), ("forJ", ["J"], true), ("forNoR2", [], true)],
      [("empty", ["NeedV1"], true), ("forJ", ["J"], true), ("forNoR2", ["NoR2"], true)],
      [("empty", ["NeedV1"], true), ("forJ", [], true), ("forNoR2", ["NoR2"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forNoR2", ["NoR2"], true)],
      [("empty", ["NeedV1"], true), ("forJ", ["J"], true), ("forNoR2", [], true)],
      [("empty", ["NeedV1"], true), ("forJ", ["J"], true), ("forNoR2", ["NoR2"], true)],
      [("empty", ["NeedV1"], true), ("forJ", [], true), ("forNoR2", ["NoR2"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forNoR2", ["NoR2"], true)],
      [("empty", ["NeedV1"], true), ("forJ", ["J"], true), ("forNoR2", [], true)],
      [("empty", ["NeedV1"], true), ("forJ", ["J"], true), ("forNoR2", ["NoR2"], true)],
      [("empty", ["NeedV1"], true), ("forJ", [], true), ("forNoR2", ["NoR2"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forNoR2", ["NoR2"], true)],
      [("empty", ["NeedV1"], true), ("forJ", ["J"], true), ("forNoR2", [], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forJ", ["J"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forPinK1", [], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forJ", ["J"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", [], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forJ", ["J"], true)],
      [("empty", ["NeedV2"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", [], true), ("forNeedV2", ["NeedV2"], true), ("forJ", ["J"], true)],
      [("empty", ["NeedV1"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", [], true), ("forJ", ["J"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forJ", [], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forJ", ["J"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forPinK1", [], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forJ", ["J"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", [], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forJ", ["J"], true)],
      [("empty", ["NeedV2"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", [], true), ("forNeedV2", ["NeedV2"], true), ("forJ", ["J"], true)],
      [("empty", ["NeedV1"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", [], true), ("forJ", ["J"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forJ", [], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forJ", ["J"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forPinK1", [], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forJ", ["J"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", [], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forJ", ["J"], true)],
      [("empty", ["NeedV2"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", [], true), ("forNeedV2", ["NeedV2"], true), ("forJ", ["J"], true)],
      [("empty", ["NeedV1"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", [], true), ("forJ", ["J"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true), ("forJ", [], true)]] := by
  native_decide

example : controlCaptures.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

private def controlModelCheck : String := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/model-check.json"

private def controlCheckOnly : List (String × String) := [
  ("JRAllBothU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRAllBothU-without-R1Idx.json"),
  ("JRAllBothU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRAllBothU-without-R2Idx.json"),
  ("JRCntGt1U-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRCntGt1U-without-R1Idx.json"),
  ("JRCntGt1U-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRCntGt1U-without-R2Idx.json"),
  ("JRAnyBothU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRAnyBothU-without-R1Idx.json"),
  ("JRAnyBothU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRAnyBothU-without-R2Idx.json"),
  ("JRGncfBothU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRGncfBothU-without-R1Idx.json"),
  ("JRGncfBothU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRGncfBothU-without-R2Idx.json"),
  ("JRCntEq1U-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRCntEq1U-without-R1Idx.json"),
  ("JRCntEq1U-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRCntEq1U-without-R2Idx.json"),
  ("JRNoneRightU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRNoneRightU-without-R1Idx.json"),
  ("JRNoneRightU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRNoneRightU-without-R2Idx.json"),
  ("JRNotAllGU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRNotAllGU-without-R1Idx.json"),
  ("JRNotAllGU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRNotAllGU-without-R2Idx.json"),
  ("JRCntLt2GU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRCntLt2GU-without-R1Idx.json"),
  ("JRCntLt2GU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRCntLt2GU-without-R2Idx.json"),
  ("JRSideFldNoneU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRSideFldNoneU-without-R1Idx.json"),
  ("JRSideFldNoneU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRSideFldNoneU-without-R2Idx.json"),
  ("JRSideFldAllU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRSideFldAllU-without-R1Idx.json"),
  ("JRSideFldAllU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRSideFldAllU-without-R2Idx.json"),
  ("JRSideFldCntU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRSideFldCntU-without-R1Idx.json"),
  ("JRSideFldCntU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRSideFldCntU-without-R2Idx.json"),
  ("JRFldCntU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRFldCntU-without-R1Idx.json"),
  ("JRFldCntU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/JRFldCntU-without-R2Idx.json")]

/-- Removing the error side's index draws `MVK_ERROR_FIELD_NO_INDEX`, and the partner's `MVK_NO_WILDCARD`, under
every control. -/
example : (do
    let kernel ← kernelClasses controlModelCheck (·.endsWith "Idx")
    let lean ← leanClasses controlCheckOnly
    pure (kernel.length, (kernel.zip lean).all fun ((k, kc), (l, lc)) => k == l && kc == lc)) =
    some (24, true) := by
  native_decide

/-! ## Starred side controls

The [starred controls capture](../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/MANIFEST.sha256) forces each starred operand the group-list capture admits,
`J` in `R1` reading `FieldFilled(V) And FieldFilled(/P/R2/V)` beside it. `ReqV1` and `ReqV2` ask a `V` in every
row holding a key, `PinK1` and `PinK2` restrict the keys and the `Need…` rules in `P`, each ending
`Or FieldFilled(Z)`, ask one or two rows of a side. `JRStarFldAnyU` and `JRStarGrpAnyU` force one pair, which a
star read as empty would let escape. `JRStarFldCntU` and `JRStarGrpCntU` force a pair at `a` beside a second `R2`
row at `b`, and `JRStarGrpOwnU` a pair at `a` beside a second `R1` row at `b`; there a star read as the joined row
alone would count one and let the pair escape. -/

private def starControls : List (String × Capture) := [
  ("JRStarFldAnyU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarFldAnyU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarFldAnyU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarFldAnyU.json" }),
  ("JRStarFldAnyU-without-J",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarFldAnyU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarFldAnyU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarFldAnyU-without-J.json" }),
  ("JRStarFldAnyU-without-NeedR1",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarFldAnyU-without-NeedR1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarFldAnyU-without-NeedR1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarFldAnyU-without-NeedR1.json" }),
  ("JRStarFldAnyU-without-NeedR2",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarFldAnyU-without-NeedR2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarFldAnyU-without-NeedR2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarFldAnyU-without-NeedR2.json" }),
  ("JRStarFldAnyU-without-PinK1",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarFldAnyU-without-PinK1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarFldAnyU-without-PinK1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarFldAnyU-without-PinK1.json" }),
  ("JRStarFldAnyU-without-PinK2",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarFldAnyU-without-PinK2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarFldAnyU-without-PinK2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarFldAnyU-without-PinK2.json" }),
  ("JRStarFldAnyU-without-ReqV1",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarFldAnyU-without-ReqV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarFldAnyU-without-ReqV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarFldAnyU-without-ReqV1.json" }),
  ("JRStarFldAnyU-without-ReqV2",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarFldAnyU-without-ReqV2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarFldAnyU-without-ReqV2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarFldAnyU-without-ReqV2.json" }),
  ("JRStarFldCntU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarFldCntU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarFldCntU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarFldCntU.json" }),
  ("JRStarFldCntU-without-J",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarFldCntU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarFldCntU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarFldCntU-without-J.json" }),
  ("JRStarFldCntU-without-NeedR1",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarFldCntU-without-NeedR1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarFldCntU-without-NeedR1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarFldCntU-without-NeedR1.json" }),
  ("JRStarFldCntU-without-NeedTwoR2",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarFldCntU-without-NeedTwoR2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarFldCntU-without-NeedTwoR2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarFldCntU-without-NeedTwoR2.json" }),
  ("JRStarFldCntU-without-PinK1",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarFldCntU-without-PinK1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarFldCntU-without-PinK1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarFldCntU-without-PinK1.json" }),
  ("JRStarFldCntU-without-PinK2",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarFldCntU-without-PinK2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarFldCntU-without-PinK2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarFldCntU-without-PinK2.json" }),
  ("JRStarFldCntU-without-ReqV1",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarFldCntU-without-ReqV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarFldCntU-without-ReqV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarFldCntU-without-ReqV1.json" }),
  ("JRStarFldCntU-without-ReqV2",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarFldCntU-without-ReqV2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarFldCntU-without-ReqV2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarFldCntU-without-ReqV2.json" }),
  ("JRStarGrpAnyU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarGrpAnyU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarGrpAnyU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarGrpAnyU.json" }),
  ("JRStarGrpAnyU-without-J",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarGrpAnyU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarGrpAnyU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarGrpAnyU-without-J.json" }),
  ("JRStarGrpAnyU-without-NeedR1",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarGrpAnyU-without-NeedR1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarGrpAnyU-without-NeedR1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarGrpAnyU-without-NeedR1.json" }),
  ("JRStarGrpAnyU-without-NeedR2",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarGrpAnyU-without-NeedR2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarGrpAnyU-without-NeedR2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarGrpAnyU-without-NeedR2.json" }),
  ("JRStarGrpAnyU-without-PinK1",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarGrpAnyU-without-PinK1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarGrpAnyU-without-PinK1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarGrpAnyU-without-PinK1.json" }),
  ("JRStarGrpAnyU-without-PinK2",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarGrpAnyU-without-PinK2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarGrpAnyU-without-PinK2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarGrpAnyU-without-PinK2.json" }),
  ("JRStarGrpAnyU-without-ReqV1",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarGrpAnyU-without-ReqV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarGrpAnyU-without-ReqV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarGrpAnyU-without-ReqV1.json" }),
  ("JRStarGrpAnyU-without-ReqV2",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarGrpAnyU-without-ReqV2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarGrpAnyU-without-ReqV2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarGrpAnyU-without-ReqV2.json" }),
  ("JRStarGrpCntU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarGrpCntU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarGrpCntU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarGrpCntU.json" }),
  ("JRStarGrpCntU-without-J",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarGrpCntU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarGrpCntU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarGrpCntU-without-J.json" }),
  ("JRStarGrpCntU-without-NeedR1",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarGrpCntU-without-NeedR1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarGrpCntU-without-NeedR1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarGrpCntU-without-NeedR1.json" }),
  ("JRStarGrpCntU-without-NeedTwoR2",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarGrpCntU-without-NeedTwoR2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarGrpCntU-without-NeedTwoR2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarGrpCntU-without-NeedTwoR2.json" }),
  ("JRStarGrpCntU-without-PinK1",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarGrpCntU-without-PinK1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarGrpCntU-without-PinK1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarGrpCntU-without-PinK1.json" }),
  ("JRStarGrpCntU-without-PinK2",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarGrpCntU-without-PinK2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarGrpCntU-without-PinK2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarGrpCntU-without-PinK2.json" }),
  ("JRStarGrpCntU-without-ReqV1",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarGrpCntU-without-ReqV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarGrpCntU-without-ReqV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarGrpCntU-without-ReqV1.json" }),
  ("JRStarGrpCntU-without-ReqV2",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarGrpCntU-without-ReqV2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarGrpCntU-without-ReqV2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarGrpCntU-without-ReqV2.json" }),
  ("JRStarGrpOwnU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarGrpOwnU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarGrpOwnU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarGrpOwnU.json" }),
  ("JRStarGrpOwnU-without-J",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarGrpOwnU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarGrpOwnU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarGrpOwnU-without-J.json" }),
  ("JRStarGrpOwnU-without-NeedR2",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarGrpOwnU-without-NeedR2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarGrpOwnU-without-NeedR2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarGrpOwnU-without-NeedR2.json" }),
  ("JRStarGrpOwnU-without-NeedTwoR1",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarGrpOwnU-without-NeedTwoR1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarGrpOwnU-without-NeedTwoR1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarGrpOwnU-without-NeedTwoR1.json" }),
  ("JRStarGrpOwnU-without-PinK1",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarGrpOwnU-without-PinK1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarGrpOwnU-without-PinK1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarGrpOwnU-without-PinK1.json" }),
  ("JRStarGrpOwnU-without-PinK2",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarGrpOwnU-without-PinK2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarGrpOwnU-without-PinK2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarGrpOwnU-without-PinK2.json" }),
  ("JRStarGrpOwnU-without-ReqV1",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarGrpOwnU-without-ReqV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarGrpOwnU-without-ReqV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarGrpOwnU-without-ReqV1.json" }),
  ("JRStarGrpOwnU-without-ReqV2",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/JRStarGrpOwnU-without-ReqV2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/request-JRStarGrpOwnU-without-ReqV2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/artifact-JRStarGrpOwnU-without-ReqV2.json" })]

private def starRows (name : String) : Option (List (String × Bool)) :=
  ((starControls.lookup name).bind codeRows).map (·.map fun (row, kernel, _) => (row, kernel.isEmpty))

/-- Lean's codes equal the Kernel's on every row of every starred control and removal. -/
example : starControls.all fun (_, c) => (codeRows c).any (·.all fun (_, kernel, lean) => kernel == lean) := by
  native_decide

/-- Each control rejects every row, and each removal of one rule accepts exactly the row only that rule rejects:
a starred operand of a side counts every row of that side, not the joined row. -/
example : starControls.all fun (name, _) =>
    match name.splitOn "-without-" with
    | [_] => (starRows name).any (·.all fun (_, accepted) => !accepted)
    | [_, rule] => (starRows name).any (·.all fun (row, accepted) => accepted == (row == s!"for{rule}"))
    | _ => false := by
  native_decide

example : starControls.all fun (_, c) => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

end A12Kernel.Dm.IndexJoinGroupListLocks
