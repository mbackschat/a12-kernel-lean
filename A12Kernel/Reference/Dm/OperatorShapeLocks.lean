module

public import A12Kernel.Reference.Dm.TemporalDomainLocks
public meta import A12Kernel.Reference.Dm.TemporalDomainLocks

@[expose] public section

/-! # Operator shapes the test data generator still refuses (FC7)

The [operator-shape capture](../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/MANIFEST.sha256)
measures, over a root `P` with a capacity-three `Rows` holding Numbers, a categorized Enumeration and a fixed
`Seal`, the cells Q2's profile left `not stated`:

| Model | Shape | Kernel |
|---|---|---|
| S_GNFstar, S_GFseal, S_GNFseal | `GroupNotFilled(Rows*)`, `GroupFilled(Rows*/Seal)`, `GroupNotFilled(Rows*/Seal)` | refused `MVK_NO_WILDCARDS_ALLOWED` |
| S_FVNstar, S_RUVstar | `FieldValueAsNumber(Rows*/RStr)`, `RoundUpValue(Rows*/Amt, 2)` | refused `MVK_NO_WILDCARDS_ALLOWED` |
| S_NGFfilt, S_ALOfilt, E_filt, E_plain | `NoGroupFilled` and `AtLeastOneGroupFilled` over a starred field, filtered or not | admitted, and equal to `NoFieldFilled` and `AtLeastOneFieldFilled` over it in codes, types and both pointer lists |
| `R_SOT` | `SumOfTerms(Rows*, …)`, filtered and not | the instantiated rows: one row with `Y` 0 sums 1, not three |
| `R_SOP` | `SumOfProducts(Rows*/Amt, Rows*/Qty)` | the instantiated rows' products |
| `R_CAT` | the starred category read `Rows*/Grade -> Tier` under the value-list quantifiers and `FirstFilledValue` | per cell, an empty row unfilled |
| `R_DR` | `DateRange(S, E)` against a stored range | an empty endpoint leaves both polarities silent |
| `R_VAD` | `ValueAsDate(PD, FirstDay)` | an empty source leaves the comparisons silent and the day difference fillable |

Every condition opens with `FieldFilled(T)`, the rule's error field, which the model check requires the
condition to read. Every row of the admitted models agrees with the Kernel on its codes through the Lean
document route, both strategies agreeing. -/

namespace A12Kernel.Dm.OperatorShapeLocks

open Lean TemporalDomainLocks

private def admitted : List (String × Capture) := [
  ("S_NGFfilt",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/S_NGFfilt.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/request-S_NGFfilt.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/artifact-S_NGFfilt.json" }),
  ("S_ALOfilt",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/S_ALOfilt.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/request-S_ALOfilt.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/artifact-S_ALOfilt.json" }),
  ("R_SOT",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/R_SOT.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/request-R_SOT.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/artifact-R_SOT.json" }),
  ("R_SOP",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/R_SOP.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/request-R_SOP.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/artifact-R_SOP.json" }),
  ("R_CAT",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/R_CAT.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/request-R_CAT.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/artifact-R_CAT.json" }),
  ("R_DR",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/R_DR.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/request-R_DR.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/artifact-R_DR.json" }),
  ("R_VAD",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/R_VAD.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/request-R_VAD.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/artifact-R_VAD.json" }),
  ("E_filt",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/E_filt.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/request-E_filt.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/artifact-E_filt.json" }),
  ("E_plain",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/E_plain.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/request-E_plain.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/artifact-E_plain.json" })]

private def allRows : Option (List (String × List (String × String × List String × List String))) :=
  admitted.mapM fun (name, capture) => (rows capture).map (name, ·)

/-- Every one of the 47 rows has the Kernel's codes on the Lean document route. -/
example : (allRows.map fun ms => (ms.map (·.2.length), ms.all (·.2.all fun (_, _, k, l) => k == l))) =
    some ([5, 5, 5, 4, 5, 5, 4, 7, 7], true) := by
  native_decide

/-- The codes of the named rows of one model. -/
private def pick (model : String) (names : List String) : Option (List (List String)) := do
  let (_, rs) ← (← allRows).find? (·.1 == model)
  names.mapM fun name => (rs.find? (·.1 == name)).map (·.2.2.1)

/-- `SumOfTerms` walks the instantiated rows, filtered or not: one row with `Y` 0 sums 1 and stays silent,
where a walk of the three declared slots would sum 3; two rows sum 2 and fire. -/
example : pick "R_SOT" ["oneY0", "twoY0"] = some [[], ["SotF", "SotU"]] := by native_decide

/-- The group-list pair over a starred field fires exactly where the field-fill quantifier does, a filtered
row with `Y` 0 or no `Y` counting as unfilled. -/
example : pick "E_filt" ["xY1", "xY0", "xNoY", "row2X"] =
    some [["ALOF", "ALOG"], ["NFF", "NGF"], ["NFF", "NGF"], ["ALOF", "ALOG"]] := by native_decide

private def refused : List (String × String × String) := [
  ("S_GNFstar", include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/S_GNFstar.json", include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/request-S_GNFstar.json"),
  ("S_GFseal", include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/S_GFseal.json", include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/request-S_GFseal.json"),
  ("S_GNFseal", include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/S_GNFseal.json", include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/request-S_GNFseal.json"),
  ("S_FVNstar", include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/S_FVNstar.json", include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/request-S_FVNstar.json"),
  ("S_RUVstar", include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/S_RUVstar.json", include_str "../../../evidence/kernel-31.3.1/captures/fc7-operator-shapes-2026-11-14/request-S_RUVstar.json")]

/-- Whether Lean's rule check admits a model's `Probe` rule; `none` where the model does not read. -/
private def leanAdmits (model request : String) : Option Bool := do
  let dm ← ((parseModelJson model).bind (readModel ·)).toOption
  let world := SampleAcceptanceCapture.requestWorld (← (Json.parse request).toOption)
  let language ← Language.ofCode? dm.conditionLanguage
  let rule ← dm.rules.find? (·.name == "Probe")
  pure (match checkValidationRule dm language rule world with | .ok _ => true | .error _ => false)

/-- Lean's rule check refuses each starred form the Kernel's model check refuses. -/
example : refused.all (fun (_, model, request) => leanAdmits model request == some false) := by
  native_decide

end A12Kernel.Dm.OperatorShapeLocks
