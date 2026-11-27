module

public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes
public import A12Kernel.Reference.Dm.Validate
public meta import A12Kernel.Reference.Dm.Validate

@[expose] public section

/-! # A rule iterating a repeatable root runs only at instances holding the content it reads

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

Every condition that could hold over an instance without content is refused, so over a document lacking `P`, or
holding one or two instances created empty, no admitted rule fires; each fires only at an instance holding the
field its positive conjunct reads, and `[V] != "x"` holds over no empty `V`. -/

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

end A12Kernel.Dm.RootIterationLocks
