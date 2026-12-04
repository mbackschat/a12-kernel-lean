module

public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes
public import A12Kernel.Reference.Dm.Validate
public meta import A12Kernel.Reference.Dm.Validate
public import A12Kernel.Reference.Dm.CheckOnlyClasses
public meta import A12Kernel.Reference.Dm.CheckOnlyClasses

@[expose] public section

/-! # Where a rule iterating a repeatable root runs

The [capture](../../../evidence/kernel-31.3.1/captures/root-iteration-2026-11-27/MANIFEST.sha256)
([checkpoint](../../../docs/sources/model-structure-and-declaration-probes.md#src-root-iteration-content)) holds ten
one-rule models, each declared in a repeatable root `P` of two instances holding Strings `V` and `W`, reporting on
`V`, beside a fixed root `Q` holding a Number `O`:

| Model | Condition | Model check |
|---|---|---|
| RAnd | `[/Q/O] > 5 And FieldFilled(V)` | admitted |
| RAlone | `[/Q/O] > 5 And [V] == "x"` | admitted |
| RCountAnd | `NumberOfFilledFields(V, W) < 2 And FieldFilled(V)` | admitted |
| RNegAnd | `FieldNotFilled(V) And FieldFilled(W)` | admitted |
| RNe | `[/Q/O] > 5 And [V] != "x"` | admitted |
| ROr, RNeg, RCount, RNo | the second root in a disjunction, `FieldNotFilled(V)`, a count below one, `NoFieldFilled(V, W)` | `MVK_NEG_CONDITION_IN_ITERATION` |
| RAndW | `[/Q/O] > 5 And FieldFilled(W)` | `MVK_ERROR_FIELD_NOT_REFERENCED` |

Over a document lacking `P`, or holding one or two instances created empty, no admitted rule fires; each fires only
at an instance holding the field its positive conjunct reads, and `[V] != "x"` holds over no empty `V`. A second
root's read, beside no such conjunct, does run without content, as the second section shows. -/

namespace A12Kernel.Dm.RootIterationLocks

open Lean CaptureCodes

private def capture (name : String) (model request artifact : String) : String × Capture :=
  (name, { model, request, artifact })

private def admitted : List (String × Capture) := [
  capture "RAnd" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-2026-11-27/RAnd.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-2026-11-27/request-RAnd.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-2026-11-27/artifact-RAnd.json"),
  capture "RAlone" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-2026-11-27/RAlone.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-2026-11-27/request-RAlone.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-2026-11-27/artifact-RAlone.json"),
  capture "RCountAnd" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-2026-11-27/RCountAnd.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-2026-11-27/request-RCountAnd.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-2026-11-27/artifact-RCountAnd.json"),
  capture "RNegAnd" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-2026-11-27/RNegAnd.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-2026-11-27/request-RNegAnd.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-2026-11-27/artifact-RNegAnd.json"),
  capture "RNe" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-2026-11-27/RNe.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-2026-11-27/request-RNe.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-2026-11-27/artifact-RNe.json")]

private def refused : List (String × String) := [
  ("RAndW", include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-2026-11-27/RAndW.json"),
  ("ROr", include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-2026-11-27/ROr.json"),
  ("RNeg", include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-2026-11-27/RNeg.json"),
  ("RCount", include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-2026-11-27/RCount.json"),
  ("RNo", include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-2026-11-27/RNo.json")]

/-- The rows whose Kernel codes are non-empty, when Lean's codes equal the Kernel's on every row. -/
private def firing (c : Capture) : Option (List String) := do
  let rows ← codeRows c
  if !rows.all fun (_, kernel, lean) => kernel == lean then none
  pure (rows.filterMap fun (name, kernel, _) => if kernel.isEmpty then none else some name)

/-- Lean's codes equal the Kernel's on every row, and only rows with an instance holding the read content fire:
none over a missing `P` (`none`) or instances created empty (`empty`, `emptyTwo`). -/
example : admitted.map (fun (name, c) => (name, firing c)) = [
    ("RAnd", ["v", "emptyV"]), ("RAlone", ["v", "emptyV"]), ("RCountAnd", ["v", "emptyV"]), ("RNegAnd", ["w"]),
    ("RNe", [])].map (fun (name, rows) => (name, some rows)) := by
  native_decide

/-- Full validation agrees with `sampleAcceptance` on every row. -/
example : admitted.all fun (_, c) => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

private def modelCheck : String :=
  include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-2026-11-27/model-check.json"

/-- The 31.3.1 model check's codes per model. -/
private def kernelClasses : Option (List (String × List String)) := do
  let checks ← ((Json.parse modelCheck).toOption >>= (·.getObjValAs? (Array Json) "checks" |>.toOption))
  checks.toList.mapM fun check => do
    let model ← (check.getObjValAs? String "model").toOption
    let codes ← (check.getObjValAs? (Array String) "codes").toOption
    pure ((model.dropEnd 5).toString, codes.toList)

/-- Lean's static classes of each model's one rule, `[]` when admitted; a refusal the Kernel has no class for keeps
its detail, so it never reads as an admission. -/
private def leanClasses : Option (List (String × List String)) :=
  let models : List (String × String) := admitted.map (fun entry => (entry.1, entry.2.model)) ++ refused
  models.mapM fun (name, text) => do
    let dm ← ((parseModelJson text).bind (readModel ·)).toOption
    let language ← Language.ofCode? dm.conditionLanguage
    let rule ← dm.rules.head?
    pure (name, match checkValidationRule dm language rule with
      | .ok _ => []
      | .error refusal => if refusal.kernelClasses.isEmpty then [refusal.detail] else refusal.kernelClasses)

/-- Every model has the model check's classes. -/
example : (do
    let kernel ← kernelClasses
    let lean ← leanClasses
    pure (kernel.length, kernel.length == lean.length && (kernel.zip lean).all fun ((k, kc), (l, lc)) => k == l && kc == lc,
      (kernel.filter (!·.2.isEmpty)).map (·.1))) =
    some (10, true, ["RAndW", "ROr", "RNeg", "RCount", "RNo"]) := by
  native_decide

/-! ## A second root's read dispatches a repeatable root's declared slots

The [dispatch capture](../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/MANIFEST.sha256)
([checkpoint](../../../docs/sources/model-structure-and-declaration-probes.md#src-root-iteration-dispatch)) adds a Number
`N` to `P` and a String `Z` to `Q`. The Kernel admits `[N] < 5 And [/Q/O] > 5` and `[N] < 5`, and refuses
`FieldNotFilled(V) And [/Q/O] > 5`, `NumberOfFilledFields(V, W) < 1 And [/Q/O] > 5` and
`Invalid(Date("01", N, "2024"))`, alone or beside `[/Q/O] > 5`, with the negative-iteration class. A rule reading a second root runs at every declared slot of `P` when its iteration space is at most five, a
missing instance reading empty, and at its first slot and occupied ones beyond that, as any other axis does; without
that read it runs at the instances the document creates, a created-empty one included. Lean's ungated rule walks
its declared space from the empty stem, the root's axis as any other. The `KR…U` controls force an instance
holding content from `Q`, or a rule of `P` that fires without one, each rule but `ZOff` ending
`And FieldNotFilled(/Q/Z)` or `And FieldNotFilled(Z)`. -/

private def dispatchCaptures : List (String × Capture) := [
  capture "RNumQ" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/RNumQ.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-RNumQ.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-RNumQ.json"),
  capture "RNumAlone" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/RNumAlone.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-RNumAlone.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-RNumAlone.json"),
  capture "KRAndU" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/KRAndU.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-KRAndU.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-KRAndU.json"),
  capture "KRAndU-without-J" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/KRAndU-without-J.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-KRAndU-without-J.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-KRAndU-without-J.json"),
  capture "KRAndU-without-NeedV" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/KRAndU-without-NeedV.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-KRAndU-without-NeedV.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-KRAndU-without-NeedV.json"),
  capture "KRAndU-without-PinO" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/KRAndU-without-PinO.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-KRAndU-without-PinO.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-KRAndU-without-PinO.json"),
  capture "KRAndU-without-ZOff" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/KRAndU-without-ZOff.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-KRAndU-without-ZOff.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-KRAndU-without-ZOff.json"),
  capture "KRCountU" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/KRCountU.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-KRCountU.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-KRCountU.json"),
  capture "KRCountU-without-J" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/KRCountU-without-J.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-KRCountU-without-J.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-KRCountU-without-J.json"),
  capture "KRCountU-without-NeedV" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/KRCountU-without-NeedV.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-KRCountU-without-NeedV.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-KRCountU-without-NeedV.json"),
  capture "KRCountU-without-PinW" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/KRCountU-without-PinW.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-KRCountU-without-PinW.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-KRCountU-without-PinW.json"),
  capture "KRCountU-without-ZOff" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/KRCountU-without-ZOff.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-KRCountU-without-ZOff.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-KRCountU-without-ZOff.json"),
  capture "KRNegU" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/KRNegU.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-KRNegU.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-KRNegU.json"),
  capture "KRNegU-without-J" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/KRNegU-without-J.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-KRNegU-without-J.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-KRNegU-without-J.json"),
  capture "KRNegU-without-NeedW" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/KRNegU-without-NeedW.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-KRNegU-without-NeedW.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-KRNegU-without-NeedW.json"),
  capture "KRNegU-without-PinV" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/KRNegU-without-PinV.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-KRNegU-without-PinV.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-KRNegU-without-PinV.json"),
  capture "KRNegU-without-ZOff" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/KRNegU-without-ZOff.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-KRNegU-without-ZOff.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-KRNegU-without-ZOff.json"),
  capture "KRNeU" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/KRNeU.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-KRNeU.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-KRNeU.json"),
  capture "KRNeU-without-J" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/KRNeU-without-J.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-KRNeU-without-J.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-KRNeU-without-J.json"),
  capture "KRNeU-without-NeedV" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/KRNeU-without-NeedV.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-KRNeU-without-NeedV.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-KRNeU-without-NeedV.json"),
  capture "KRNeU-without-PinO" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/KRNeU-without-PinO.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-KRNeU-without-PinO.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-KRNeU-without-PinO.json"),
  capture "KRNeU-without-PinV" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/KRNeU-without-PinV.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-KRNeU-without-PinV.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-KRNeU-without-PinV.json"),
  capture "KRNeU-without-ZOff" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/KRNeU-without-ZOff.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-KRNeU-without-ZOff.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-KRNeU-without-ZOff.json"),
  capture "KRNumU" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/KRNumU.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-KRNumU.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-KRNumU.json"),
  capture "KRNumU-without-J" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/KRNumU-without-J.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-KRNumU-without-J.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-KRNumU-without-J.json"),
  capture "KRNumU-without-NeedV" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/KRNumU-without-NeedV.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-KRNumU-without-NeedV.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-KRNumU-without-NeedV.json"),
  capture "KRNumU-without-PinO" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/KRNumU-without-PinO.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-KRNumU-without-PinO.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-KRNumU-without-PinO.json"),
  capture "KRNumU-without-ZOff" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/KRNumU-without-ZOff.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-KRNumU-without-ZOff.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-KRNumU-without-ZOff.json"),
  capture "RNumQ3" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/RNumQ3.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-RNumQ3.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-RNumQ3.json"),
  capture "RNumQ7" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/RNumQ7.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-RNumQ7.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-RNumQ7.json"),
  capture "RAnd3" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/RAnd3.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-RAnd3.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-RAnd3.json"),
  capture "RAnd7" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/RAnd7.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-RAnd7.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-RAnd7.json"),
  capture "KRNumNU" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/KRNumNU.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-KRNumNU.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-KRNumNU.json"),
  capture "KRNumNU-without-J" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/KRNumNU-without-J.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-KRNumNU-without-J.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-KRNumNU-without-J.json"),
  capture "KRNumNU-without-PinO" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/KRNumNU-without-PinO.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-KRNumNU-without-PinO.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-KRNumNU-without-PinO.json"),
  capture "KRNumNU-without-PinN" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/KRNumNU-without-PinN.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-KRNumNU-without-PinN.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-KRNumNU-without-PinN.json"),
  capture "KRNumNU-without-ZOff" (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/KRNumNU-without-ZOff.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/request-KRNumNU-without-ZOff.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/artifact-KRNumNU-without-ZOff.json")]

private def dispatchModels : List (String × String) :=
  dispatchCaptures.map (fun entry => (entry.1, entry.2.model)) ++ [
  ("RLiftQ", include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/RLiftQ.json"),
  ("RNotQ", include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/RNotQ.json"),
  ("RInvN", include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/RInvN.json"),
  ("RInvNQ", include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/RInvNQ.json")]

private def dispatchCheck : String :=
  include_str "../../../evidence/kernel-31.3.1/captures/root-iteration-dispatch-2026-12-04/model-check.json"

/-- Lean's codes equal the Kernel's on every row of the dispatch capture. -/
example : dispatchCaptures.all (fun entry => (codeRows entry.2).any (·.all fun row => row.2.1 == row.2.2)) := by
  native_decide

/-- How many messages each runtime model's rows draw: a second root's read dispatches the rule at every declared
slot of a root of two or three, a created-empty one and a missing one alike, and of a root of seven at its first slot
and its occupied ones; without that read only the instances the document creates fire, and beside a positive presence
only those holding it. -/
example : (dispatchCaptures.filter fun entry => ["RNumQ", "RNumAlone", "RNumQ3", "RNumQ7", "RAnd3", "RAnd7"].contains entry.1).mapM
    (fun entry => (codeRows entry.2).map fun rows => (entry.1, rows.map fun row => (row.1, row.2.1.length))) =
  some [
    ("RNumQ", [("nothing", 0), ("none", 2), ("empty", 2), ("emptyTwo", 2), ("v", 2), ("n1", 2), ("n7", 1), ("emptyV", 2), ("vLow", 0)]),
    ("RNumAlone", [("nothing", 0), ("none", 0), ("empty", 1), ("emptyTwo", 2), ("v", 1), ("n1", 1), ("n7", 0), ("emptyV", 2), ("vLow", 1)]),
    ("RNumQ3", [("none", 3), ("v", 3), ("two", 3), ("n7", 2), ("low", 0)]),
    ("RNumQ7", [("none", 1), ("v", 1), ("two", 2), ("n7", 0), ("low", 0)]),
    ("RAnd3", [("none", 0), ("v", 1), ("two", 2), ("n7", 0), ("low", 0)]),
    ("RAnd7", [("none", 0), ("v", 1), ("two", 2), ("n7", 0), ("low", 0)])] := by
  native_decide

/-- Whether `name`'s rows all fire by the Kernel's codes. -/
private def firesEverywhere (name : String) : Bool :=
  ((dispatchCaptures.lookup name).bind codeRows).any (·.all fun entry => !entry.2.1.isEmpty)

/-- Whether the Kernel accepts `name`'s row `row`. -/
private def acceptsRow (name row : String) : Bool :=
  ((dispatchCaptures.lookup name).bind codeRows).any (·.any fun entry => entry.1 == row && entry.2.1.isEmpty)

/-- `control` fires on every row, so no document it holds is accepted, while each model without one of its rules
accepts the row named for that rule, so every rule is needed. -/
private def controlHolds (control : String) : Bool :=
  let dropped := (dispatchCaptures.map (·.1)).filterMap fun name =>
    (name.dropPrefix? (control ++ "-without-")).map (·.toString)
  !dropped.isEmpty && firesEverywhere control &&
    dropped.all fun rule => acceptsRow (control ++ "-without-" ++ rule) ("for" ++ rule)

/-- Every contradiction control holds. `KRNumNU` covers `KRNumU`'s `J` by `PinN`, every instance's `N` at least
five, rather than by `NeedV`, no instance holding `V`: there `J` already fires at both missing slots. -/
example : ["KRAndU", "KRCountU", "KRNegU", "KRNeU", "KRNumNU"].all controlHolds := by
  native_decide

/-- `KRNumU` without `NeedV` still rejects `NeedV`'s row, `J` firing at both declared slots of `P` with no instance. -/
example : !acceptsRow "KRNumU-without-NeedV" "forNeedV" && !controlHolds "KRNumU" := by
  native_decide

/-- Full validation agrees with `sampleAcceptance` on every row. -/
example : dispatchCaptures.all fun entry => (SampleAcceptanceCapture.agreed entry.2.model entry.2.request
    entry.2.artifact).isSome := by
  native_decide

/-- Lean's reader gives every model the model check's classes: `RLiftQ`, `RNotQ`, `RInvN` and `RInvNQ` draw the
negative-iteration class, `Invalid` being able to hold over an empty month, the 37 others none. -/
example : CheckOnlyClasses.classesAgree dispatchCheck dispatchModels = some (41, true) := by
  native_decide

end A12Kernel.Dm.RootIterationLocks
