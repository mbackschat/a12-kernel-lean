module

public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes
public import A12Kernel.Reference.Dm.Validate
public meta import A12Kernel.Reference.Dm.Validate

@[expose] public section

/-! # A keyed value read guards no row it selects, and compared with zero none of the rule's rows

The [capture](../../../evidence/kernel-31.3.1/captures/keyed-guard-scope-2026-11-24/MANIFEST.sha256) holds 11
one-rule models. From a repeatable `Par` over a `Rows` indexed by `Id`, reporting on `Par`'s `Anchor`,
`FieldFilled(Anchor) Or [Rows/N For Key] == 0` draws the negative-condition class in either order and with a
literal key, as `FieldNotFilled(Rows/N For Key)`, a keyed String length and a keyed `Abs` compared with zero
do, while the `> 0` twins and the conjunction with `FieldFilled(Anchor)` are admitted (`KZ…`, `KNFOr`,
`KS…`, `KAbsZOr`, `KPosOr`). From `Slots` below a `Bins` indexed by `BinCode`, reporting on `Note`,
`FieldFilled(Note) Or [Qty For "b"]` compared with `0` draws it whether `== 0` or `> 0`, the keyed read not
guarding the `Bins` row it selects (`BK…Or`). Lean's static classes agree with the 31.3.1 model check on
every model. -/

namespace A12Kernel.Dm.KeyedGuardScopeLocks

open Lean CaptureCodes

private def models : List (String × String) := [
  ("KZOr", include_str "../../../evidence/kernel-31.3.1/captures/keyed-guard-scope-2026-11-24/KZOr.json"),
  ("KZOrRev", include_str "../../../evidence/kernel-31.3.1/captures/keyed-guard-scope-2026-11-24/KZOrRev.json"),
  ("KLitZOr", include_str "../../../evidence/kernel-31.3.1/captures/keyed-guard-scope-2026-11-24/KLitZOr.json"),
  ("KNFOr", include_str "../../../evidence/kernel-31.3.1/captures/keyed-guard-scope-2026-11-24/KNFOr.json"),
  ("KPosOr", include_str "../../../evidence/kernel-31.3.1/captures/keyed-guard-scope-2026-11-24/KPosOr.json"),
  ("KZAnd", include_str "../../../evidence/kernel-31.3.1/captures/keyed-guard-scope-2026-11-24/KZAnd.json"),
  ("KSLenZOr", include_str "../../../evidence/kernel-31.3.1/captures/keyed-guard-scope-2026-11-24/KSLenZOr.json"),
  ("KSLenPosOr", include_str "../../../evidence/kernel-31.3.1/captures/keyed-guard-scope-2026-11-24/KSLenPosOr.json"),
  ("KAbsZOr", include_str "../../../evidence/kernel-31.3.1/captures/keyed-guard-scope-2026-11-24/KAbsZOr.json"),
  ("BKZOr", include_str "../../../evidence/kernel-31.3.1/captures/keyed-guard-scope-2026-11-24/BKZOr.json"),
  ("BKPosOr", include_str "../../../evidence/kernel-31.3.1/captures/keyed-guard-scope-2026-11-24/BKPosOr.json")]

private def modelCheck : String := include_str "../../../evidence/kernel-31.3.1/captures/keyed-guard-scope-2026-11-24/model-check.json"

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

/-- Every model has the model check's classes. -/
example : (do
    let kernel ← kernelClasses
    let lean ← leanClasses
    pure (kernel.length, (kernel.zip lean).all fun ((k, kc), (l, lc)) => k == l && kc == lc)) =
    some (11, true) := by
  native_decide

end A12Kernel.Dm.KeyedGuardScopeLocks
