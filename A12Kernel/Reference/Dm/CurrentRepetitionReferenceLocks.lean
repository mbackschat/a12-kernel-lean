module

public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes
public import A12Kernel.Reference.Dm.Validate
public meta import A12Kernel.Reference.Dm.Validate

@[expose] public section

/-! # A `CurrentRepetition(G)` operand references `G`'s subtree for the error-entity gate

The [capture](../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/MANIFEST.sha256) holds 42 one-rule models: below a non-repeatable root `P`, a
repeatable `O` of two rows, nested over a repeatable `I`, flat, or holding a fixed group `N`, and below a
non-repeatable `Depot`, a repeatable `Bins` indexed by `BinCode` over a repeatable `Slots`. Reporting on a
field or group in `G`'s subtree, `FieldFilled(X) And CurrentRepetition(G) > 1` is admitted where its control
without `CurrentRepetition` draws `MVK_ERROR_FIELD_NOT_REFERENCED`, and `CurrentRepetition(G)` alone passes
the reference gate to draw the negative-condition class, as a group operand naming `G` would
([spec/07 §1.4](../../../spec/07-repetition-and-iteration.md#14-the-reference-set)). Beside the keyed
`[Qty For "b"] > 0` from `Slots`, `CurrentRepetition(/Depot/Bins) > 1` reporting on `Qty` draws the
negative-condition class at `Bins` (`BKCurRep`), since a selection does not reference the row it selects
([keyed guard scope](KeyedGuardScopeLocks.lean)). A root `G` and a non-repeatable `G` reference their
subtrees too (`Root…`, `Fix…`).

At runtime each admitted rule fires at its error entity without naming it among its `referenced` pointers:
a fixed group target at the firing `O` row's `N`, present or not, and a repeatable child target once at the
bare `O[2]/I`, whatever rows `I` holds. Lean's static classes agree with the 31.3.1 model check on every
model but `RootBox`, and its firings with every runtime row's codes and error pointers; its message
pointers and parameter queries leave `CurrentRepetition` out. -/

namespace A12Kernel.Dm.CurrentRepetitionReferenceLocks

open Lean CaptureCodes

private def models : List (String × String) := [
  ("RoSelf", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/RoSelf.json"),
  ("RiSelf", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/RiSelf.json"),
  ("RfixedSub", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/RfixedSub.json"),
  ("Eboth", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/Eboth.json"),
  ("BKPlain", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/BKPlain.json"),
  ("BKCurRepOnly", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/BKCurRepOnly.json"),
  ("GFixed", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/GFixed.json"),
  ("GFixedLt", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/GFixedLt.json"),
  ("GRep", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/GRep.json"),
  ("BKCurRep", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/BKCurRep.json"),
  ("Econtrol", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/Econtrol.json"),
  ("EcurRep", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/EcurRep.json"),
  ("EcurRepRel", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/EcurRepRel.json"),
  ("EfieldE", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/EfieldE.json"),
  ("Egroups", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/Egroups.json"),
  ("EgroupsAnd", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/EgroupsAnd.json"),
  ("Flatboth", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/Flatboth.json"),
  ("Flatcontrol", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/Flatcontrol.json"),
  ("FlatcurRep", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/FlatcurRep.json"),
  ("FlatcurRepRel", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/FlatcurRepRel.json"),
  ("FlatfieldE", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/FlatfieldE.json"),
  ("Flatgroups", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/Flatgroups.json"),
  ("FlatgroupsAnd", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/FlatgroupsAnd.json"),
  ("GFixedAlone", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/GFixedAlone.json"),
  ("GRepCtl", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/GRepCtl.json"),
  ("RfixedSubCtl", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/RfixedSubCtl.json"),
  ("RfixedSubGroup", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/RfixedSubGroup.json"),
  ("RfixedSubGroupCtl", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/RfixedSubGroupCtl.json"),
  ("RiOuter", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/RiOuter.json"),
  ("RiOuterCtl", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/RiOuterCtl.json"),
  ("RiUpT", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/RiUpT.json"),
  ("RiUpTCtl", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/RiUpTCtl.json"),
  ("RiUpTOuter", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/RiUpTOuter.json"),
  ("RoSelfCtl", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/RoSelfCtl.json"),
  ("RootF", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/RootF.json"),
  ("RootFCtl", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/RootFCtl.json"),
  ("RootBox", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/RootBox.json"),
  ("RootBoxCtl", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/RootBoxCtl.json"),
  ("FixBoxF", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/FixBoxF.json"),
  ("FixNW", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/FixNW.json"),
  ("FixNWCtl", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/FixNWCtl.json"),
  ("FixN", include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/FixN.json")]

private def modelCheck : String := include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/model-check.json"

/-- The 31.3.1 model check's codes per model. -/
private def kernelClasses : Option (List (String × List String)) := do
  let checks ← ((Json.parse modelCheck).toOption >>= (·.getObjValAs? (Array Json) "checks" |>.toOption))
  checks.toList.mapM fun check => do
    let model ← (check.getObjValAs? String "model").toOption
    let codes ← (check.getObjValAs? (Array String) "codes").toOption
    pure ((model.dropEnd 5).toString, codes.toList)

/-- Lean's static classes of each model's one rule, `[]` when admitted; a refusal the Kernel has no
class for keeps its detail, so it never reads as an admission. -/
private def leanClasses : Option (List (String × List String)) :=
  models.mapM fun (name, text) => do
    let dm ← ((parseModelJson text).bind (readModel ·)).toOption
    let language ← Language.ofCode? dm.conditionLanguage
    let rule ← dm.rules.head?
    pure (name, match checkValidationRule dm language rule with
      | .ok _ => []
      | .error refusal => if refusal.kernelClasses.isEmpty then [refusal.detail] else refusal.kernelClasses)

/-- Every model but `RootBox` has the model check's classes. The Kernel admits `RootBox`, a root rule's
`CurrentRepetition(/P)` reporting on the fixed `Box`, which Lean refuses as an unsupported group target:
a lower target referenced only through the root has no measured runtime placement
([gap](../../../docs/gaps/paths-and-groups.md#gap-sg9)). -/
example : (do
    let kernel ← kernelClasses
    let lean ← leanClasses
    pure (kernel.length, ((kernel.zip lean).filter fun ((k, kc), (l, lc)) => k != l || kc != lc).map
      fun ((k, kc), (_, lc)) => (k, kc, lc))) =
    some (42, [("RootBox", [], ["A12Kernel.FlatRuleAssemblyError.groupErrorTarget [\"P\", \"Box\"] (A12Kernel.GroupTargetRefusal.unsupported)"])]) := by
  native_decide

/-- `RoSelf`'s model, its `O` level and the named field. -/
private def roSelf (field : String) : Option (DmModel × RepeatableLevel × FieldId) := do
  let dm ← ((parseModelJson (← models.lookup "RoSelf")).bind (readModel ·)).toOption
  let level ← (dm.flat.repeatableGroups.find? (·.path == ["P", "O"])).map (·.level)
  let id ← (dm.flat.fields.find? (·.name == field)).map (·.id)
  pure (dm, level, id)

/-- Whether the message-parameter queries count a read of `field` in `condition`, lowered in `O`: one
that is not a keyed selection, and one written without a wildcard. -/
private def messageReads (condition field : String) : Option (Option Bool × Option Bool) := do
  let (dm, _, id) ← roSelf field
  let parsed ← (parseText .english condition).toOption
  let checked ← (lowerCondition dm.flat ["P", "O"] false parsed.body).toOption
  pure (ValidationCondition.messageUnselectedReference? checked.core id,
    ValidationCondition.messageUnstarredReference? checked.core id)

/-- A message parameter does not count `CurrentRepetition(/P/O)` as a read of `T`: no capture measures
that use, so `T` stays no unkeyed member beside it, and a read of `T` through a star alone still
supplies no unstarred one. -/
example : messageReads "FieldFilled(X) And CurrentRepetition(/P/O) > 1" "T" = some (some false, some false) ∧
    messageReads "NumberOfFilledFields(/P/O*/T) > 0 And CurrentRepetition(/P/O) > 1" "T" =
      some (some true, some false) := by
  native_decide

/-- The pointers `RoSelf`'s condition names at `O[2]` of a document filling `X` and `T` in both rows:
only `X`, the field it reads, never `T` or another field `CurrentRepetition(/P/O)` reaches
(`Eboth`'s Kernel row likewise names only the read `E`). -/
example : (do
    let (dm, level, x) ← roSelf "X"
    let input ← (readDocument dm (Json.mkObj [("P", Json.mkObj [("O", Json.arr #[
      Json.mkObj [("T", "t"), ("X", "x")], Json.mkObj [("T", "t"), ("X", "x")]])])])).toOption
    if !input.refusals.isEmpty then none
    let prepared ← (prepareFlatStringContext { now := { epochMillis := 0 } } builtinStringPatternCompiler dm.flat).toOption
    let checked ← (checkDocument prepared "en_US" input.data).toOption
    let context ← (checked.applyFullIndexPreliminary.toOption.bind (·.messageReferenceInputs.toOption))
    let parsed ← (parseText .english "FieldFilled(X) And CurrentRepetition(/P/O) > 1").toOption
    let condition ← (lowerCondition dm.flat ["P", "O"] false parsed.body).toOption
    let pointers ← (condition.core.referencePointers [(level, 2)] (some context)).toOption
    pure (pointers.map (·.field) == [x])) = some true := by
  native_decide

private def runtime : List Capture := [
  { model := include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/RoSelf.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/request-RoSelf.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/artifact-RoSelf.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/RiSelf.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/request-RiSelf.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/artifact-RiSelf.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/RfixedSub.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/request-RfixedSub.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/artifact-RfixedSub.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/Eboth.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/request-Eboth.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/artifact-Eboth.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/BKPlain.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/request-BKPlain.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/artifact-BKPlain.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/BKCurRepOnly.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/request-BKCurRepOnly.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/artifact-BKCurRepOnly.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/GFixed.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/request-GFixed.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/artifact-GFixed.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/GFixedLt.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/request-GFixedLt.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/artifact-GFixedLt.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/GRep.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/request-GRep.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/current-repetition-reference-2026-11-20/artifact-GRep.json" }]

private def sorted (l : List String) : List String := (l.toArray.qsort (· < ·)).toList

/-- One captured row's firings as `code@pointer`, the Kernel's and Lean's, both sorted. -/
private def pointerRows (capture : Capture) : Option (List (List String × List String)) := do
  let dm ← ((parseModelJson capture.model).bind (readModel ·)).toOption
  let request ← (Json.parse capture.request).toOption
  let artifact ← (Json.parse capture.artifact).toOption
  let world ← SampleAcceptanceCapture.requestWorld request
  let language ← Language.ofCode? dm.conditionLanguage
  let rule ← (checkValidationRule dm language (← dm.rules.head?) world).toOption
  let prepared ← (prepareFlatStringContext world builtinStringPatternCompiler dm.flat).toOption
  let requested ← (request.getObjValAs? (Array Json) "rows").toOption
  let observed ← (artifact.getObjValAs? (Array Json) "rows").toOption
  requested.toList.mapM fun row => do
    let name ← (row.getObjValAs? String "name").toOption
    let kernelRow ← observed.find? fun o => (o.getObjValAs? String "name").toOption == some name
    if (kernelRow.getObjValAs? Bool "enginesAgree").toOption != some true then none
    let engine ← (kernelRow.getObjValAs? (Array Json) "engines").toOption >>= (·[0]?)
    let messages ← (engine.getObjValAs? (Array Json) "messages").toOption
    let kernel ← messages.toList.mapM fun message => do
      pure s!"{← (message.getObjValAs? String "code").toOption}@{← (message.getObjValAs? String "field").toOption}"
    let input ← (readDocument dm (← (row.getObjVal? "documentInline").toOption)).toOption
    let validated ← ((checkDocument prepared "en_US" input.data).toOption >>= (·.fullValidationDocument.toOption))
    let fired ← (runValidationRule world validated rule).toOption
    pure (sorted kernel, sorted (fired.map fun message => let o := observe dm.flat message; s!"{o.code}@{o.pointer}"))

/-- Every runtime row has the Kernel's firings at the Kernel's pointers. -/
example : (runtime.mapM pointerRows).map (fun ms => (ms.map (·.length) |>.sum, ms.all (·.all fun (k, l) => k == l))) =
    some (28, true) := by
  native_decide

end A12Kernel.Dm.CurrentRepetitionReferenceLocks
