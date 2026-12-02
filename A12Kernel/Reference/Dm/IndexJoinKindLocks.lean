module

public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes
public import A12Kernel.Reference.Dm.Validate
public meta import A12Kernel.Reference.Dm.Validate

@[expose] public section

/-! # Which two key kinds a join pairs, and Confirm and custom keys at runtime

The [capture](../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/MANIFEST.sha256) joins two indexed repeatable siblings `R1` and `R2` of a non-repeatable
root `P` through `FieldFilled(V) And FieldFilled(/P/R2/V)` declared in `R1`, as the
[leaf capture](../../../evidence/kernel-31.3.1/captures/fc3c-join-leaves-2026-11-20/MANIFEST.sha256)'s `JK`
models do. The 121 `JX` models key `R1` and then `R2` by each ordered pair of eleven kinds, one
configuration each: String, Number, Enumeration, Boolean, Confirm, Date, DateTime, Time, date fragment,
date range and a custom type over String. The model check admits a pair exactly when its kinds share
`FieldKind.indexTypeGate`'s class and draws the index-type class for every other; Lean's static classes
agree on every model. `JKConf` and `JKCust` run the join under Confirm and custom keys. -/

namespace A12Kernel.Dm.IndexJoinKindLocks

open Lean CaptureCodes

private def modelCheck : String := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/model-check.json"

/-- The 31.3.1 model check's codes per `JX` model. -/
private def kernelClasses : Option (List (String × List String)) := do
  let checks ← ((Json.parse modelCheck).toOption >>= (·.getObjValAs? (Array Json) "checks" |>.toOption))
  let classes ← checks.toList.mapM fun check => do
    let model ← (check.getObjValAs? String "model").toOption
    let codes ← (check.getObjValAs? (Array String) "codes").toOption
    pure ((model.dropEnd 5).toString, codes.toList)
  pure (classes.filter (·.1.startsWith "JX"))

private def models : List (String × String) := [
  ("JXS_S", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXS_S.json"),
  ("JXS_N", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXS_N.json"),
  ("JXS_E", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXS_E.json"),
  ("JXS_B", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXS_B.json"),
  ("JXS_C", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXS_C.json"),
  ("JXS_D", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXS_D.json"),
  ("JXS_DT", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXS_DT.json"),
  ("JXS_T", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXS_T.json"),
  ("JXS_F", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXS_F.json"),
  ("JXS_R", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXS_R.json"),
  ("JXS_X", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXS_X.json"),
  ("JXN_S", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXN_S.json"),
  ("JXN_N", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXN_N.json"),
  ("JXN_E", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXN_E.json"),
  ("JXN_B", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXN_B.json"),
  ("JXN_C", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXN_C.json"),
  ("JXN_D", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXN_D.json"),
  ("JXN_DT", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXN_DT.json"),
  ("JXN_T", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXN_T.json"),
  ("JXN_F", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXN_F.json"),
  ("JXN_R", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXN_R.json"),
  ("JXN_X", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXN_X.json"),
  ("JXE_S", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXE_S.json"),
  ("JXE_N", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXE_N.json"),
  ("JXE_E", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXE_E.json"),
  ("JXE_B", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXE_B.json"),
  ("JXE_C", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXE_C.json"),
  ("JXE_D", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXE_D.json"),
  ("JXE_DT", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXE_DT.json"),
  ("JXE_T", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXE_T.json"),
  ("JXE_F", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXE_F.json"),
  ("JXE_R", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXE_R.json"),
  ("JXE_X", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXE_X.json"),
  ("JXB_S", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXB_S.json"),
  ("JXB_N", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXB_N.json"),
  ("JXB_E", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXB_E.json"),
  ("JXB_B", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXB_B.json"),
  ("JXB_C", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXB_C.json"),
  ("JXB_D", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXB_D.json"),
  ("JXB_DT", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXB_DT.json"),
  ("JXB_T", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXB_T.json"),
  ("JXB_F", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXB_F.json"),
  ("JXB_R", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXB_R.json"),
  ("JXB_X", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXB_X.json"),
  ("JXC_S", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXC_S.json"),
  ("JXC_N", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXC_N.json"),
  ("JXC_E", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXC_E.json"),
  ("JXC_B", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXC_B.json"),
  ("JXC_C", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXC_C.json"),
  ("JXC_D", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXC_D.json"),
  ("JXC_DT", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXC_DT.json"),
  ("JXC_T", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXC_T.json"),
  ("JXC_F", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXC_F.json"),
  ("JXC_R", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXC_R.json"),
  ("JXC_X", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXC_X.json"),
  ("JXD_S", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXD_S.json"),
  ("JXD_N", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXD_N.json"),
  ("JXD_E", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXD_E.json"),
  ("JXD_B", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXD_B.json"),
  ("JXD_C", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXD_C.json"),
  ("JXD_D", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXD_D.json"),
  ("JXD_DT", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXD_DT.json"),
  ("JXD_T", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXD_T.json"),
  ("JXD_F", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXD_F.json"),
  ("JXD_R", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXD_R.json"),
  ("JXD_X", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXD_X.json"),
  ("JXDT_S", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXDT_S.json"),
  ("JXDT_N", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXDT_N.json"),
  ("JXDT_E", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXDT_E.json"),
  ("JXDT_B", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXDT_B.json"),
  ("JXDT_C", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXDT_C.json"),
  ("JXDT_D", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXDT_D.json"),
  ("JXDT_DT", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXDT_DT.json"),
  ("JXDT_T", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXDT_T.json"),
  ("JXDT_F", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXDT_F.json"),
  ("JXDT_R", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXDT_R.json"),
  ("JXDT_X", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXDT_X.json"),
  ("JXT_S", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXT_S.json"),
  ("JXT_N", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXT_N.json"),
  ("JXT_E", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXT_E.json"),
  ("JXT_B", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXT_B.json"),
  ("JXT_C", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXT_C.json"),
  ("JXT_D", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXT_D.json"),
  ("JXT_DT", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXT_DT.json"),
  ("JXT_T", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXT_T.json"),
  ("JXT_F", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXT_F.json"),
  ("JXT_R", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXT_R.json"),
  ("JXT_X", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXT_X.json"),
  ("JXF_S", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXF_S.json"),
  ("JXF_N", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXF_N.json"),
  ("JXF_E", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXF_E.json"),
  ("JXF_B", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXF_B.json"),
  ("JXF_C", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXF_C.json"),
  ("JXF_D", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXF_D.json"),
  ("JXF_DT", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXF_DT.json"),
  ("JXF_T", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXF_T.json"),
  ("JXF_F", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXF_F.json"),
  ("JXF_R", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXF_R.json"),
  ("JXF_X", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXF_X.json"),
  ("JXR_S", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXR_S.json"),
  ("JXR_N", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXR_N.json"),
  ("JXR_E", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXR_E.json"),
  ("JXR_B", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXR_B.json"),
  ("JXR_C", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXR_C.json"),
  ("JXR_D", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXR_D.json"),
  ("JXR_DT", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXR_DT.json"),
  ("JXR_T", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXR_T.json"),
  ("JXR_F", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXR_F.json"),
  ("JXR_R", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXR_R.json"),
  ("JXR_X", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXR_X.json"),
  ("JXX_S", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXX_S.json"),
  ("JXX_N", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXX_N.json"),
  ("JXX_E", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXX_E.json"),
  ("JXX_B", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXX_B.json"),
  ("JXX_C", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXX_C.json"),
  ("JXX_D", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXX_D.json"),
  ("JXX_DT", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXX_DT.json"),
  ("JXX_T", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXX_T.json"),
  ("JXX_F", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXX_F.json"),
  ("JXX_R", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXX_R.json"),
  ("JXX_X", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JXX_X.json")]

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

/-- Every `JX` model has the model check's classes, 25 of the 121 admitted. -/
example : (do
    let kernel ← kernelClasses
    let lean ← leanClasses
    pure (kernel.length, (kernel.filter (·.2.isEmpty)).length,
      (kernel.zip lean).all fun ((k, kc), (l, lc)) => k == l && kc == lc)) =
    some (121, 25, true) := by
  native_decide

private def runs : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JKConf.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/request-JKConf.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/artifact-JKConf.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/JKCust.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/request-JKCust.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/artifact-JKCust.json" } ]

/-- Two Confirm keys pair, and so do two equal custom keys; a custom key its type rejects keeps only its
formal finding and keys no row, so neither side joins. -/
example : runs.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("pair", ["J"], true), ("lone", [], true)],
      [("pair", ["J"], true), ("other", [], true),
        ("invalid", ["customFieldType.pattern", "customFieldType.pattern"], true)]] := by
  native_decide

example : runs.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

/-- The [temporal capture](../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/MANIFEST.sha256) joins each ordered pair of two different
temporal kinds among Date, DateTime, Time and date fragment: the `JT` models at the configurations above, a row
holding the same day or midnight in each format, and the `JTCo` models with both keys declaring `yyyy-MM-dd`,
which every temporal kind admits, a row holding one text on both sides and a row holding two. -/
private def temporal : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/JTD_DT.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/request-JTD_DT.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/artifact-JTD_DT.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/JTCoD_DT.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/request-JTCoD_DT.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/artifact-JTCoD_DT.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/JTD_T.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/request-JTD_T.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/artifact-JTD_T.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/JTCoD_T.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/request-JTCoD_T.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/artifact-JTCoD_T.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/JTD_F.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/request-JTD_F.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/artifact-JTD_F.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/JTCoD_F.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/request-JTCoD_F.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/artifact-JTCoD_F.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/JTDT_D.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/request-JTDT_D.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/artifact-JTDT_D.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/JTCoDT_D.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/request-JTCoDT_D.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/artifact-JTCoDT_D.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/JTDT_T.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/request-JTDT_T.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/artifact-JTDT_T.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/JTCoDT_T.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/request-JTCoDT_T.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/artifact-JTCoDT_T.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/JTDT_F.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/request-JTDT_F.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/artifact-JTDT_F.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/JTCoDT_F.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/request-JTCoDT_F.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/artifact-JTCoDT_F.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/JTT_D.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/request-JTT_D.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/artifact-JTT_D.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/JTCoT_D.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/request-JTCoT_D.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/artifact-JTCoT_D.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/JTT_DT.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/request-JTT_DT.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/artifact-JTT_DT.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/JTCoT_DT.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/request-JTCoT_DT.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/artifact-JTCoT_DT.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/JTT_F.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/request-JTT_F.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/artifact-JTT_F.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/JTCoT_F.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/request-JTCoT_F.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/artifact-JTCoT_F.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/JTF_D.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/request-JTF_D.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/artifact-JTF_D.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/JTCoF_D.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/request-JTCoF_D.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/artifact-JTCoF_D.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/JTF_DT.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/request-JTF_DT.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/artifact-JTF_DT.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/JTCoF_DT.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/request-JTCoF_DT.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/artifact-JTCoF_DT.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/JTF_T.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/request-JTF_T.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/artifact-JTF_T.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/JTCoF_T.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/request-JTCoF_T.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/artifact-JTCoF_T.json" } ]

/-- Two temporal keys of different kinds pair exactly when their stored texts are equal: never under their
own formats, whose texts differ, and on `2020-01-02` under one shared format. -/
example : temporal.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("near", [], true)],
      [("same", ["J"], true), ("other", [], true)],
      [("near", [], true)],
      [("same", ["J"], true), ("other", [], true)],
      [("near", [], true)],
      [("same", ["J"], true), ("other", [], true)],
      [("near", [], true)],
      [("same", ["J"], true), ("other", [], true)],
      [("near", [], true)],
      [("same", ["J"], true), ("other", [], true)],
      [("near", [], true)],
      [("same", ["J"], true), ("other", [], true)],
      [("near", [], true)],
      [("same", ["J"], true), ("other", [], true)],
      [("near", [], true)],
      [("same", ["J"], true), ("other", [], true)],
      [("near", [], true)],
      [("same", ["J"], true), ("other", [], true)],
      [("near", [], true)],
      [("same", ["J"], true), ("other", [], true)],
      [("near", [], true)],
      [("same", ["J"], true), ("other", [], true)],
      [("near", [], true)],
      [("same", ["J"], true), ("other", [], true)]] := by
  native_decide

example : temporal.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

end A12Kernel.Dm.IndexJoinKindLocks
