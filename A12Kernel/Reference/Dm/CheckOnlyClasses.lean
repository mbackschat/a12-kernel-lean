module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # Model-check classes of a capture's check-only models

A control capture's `model-check.json` lists the Kernel's classes for every model it checked, among them models that
only the model check reads, such as a control with its index declaration removed. These helpers compare those classes,
model by model and in rule order, with the classes Lean's reader gives the same models' rules. -/

namespace A12Kernel.Dm.CheckOnlyClasses

open Lean CaptureCodes

/-- The Kernel's model-check classes for the models `keep` names, in the capture's order. -/
def kernelClasses (modelCheck : String) (keep : String → Bool) : Option (List (String × List String)) := do
  let checks ← ((Json.parse modelCheck).toOption >>= (·.getObjValAs? (Array Json) "checks" |>.toOption))
  let classes ← checks.toList.mapM fun check => do
    let model ← (check.getObjValAs? String "model").toOption
    let codes ← (check.getObjValAs? (Array String) "codes").toOption
    pure ((model.dropEnd 5).toString, codes.toList)
  pure (classes.filter (keep ·.1))

/-- The classes Lean's reader gives a model's rules, in rule order. -/
def leanClasses (checkOnly : List (String × String)) : Option (List (String × List String)) :=
  checkOnly.mapM fun (name, text) => do
    let dm ← ((parseModelJson text).bind (readModel ·)).toOption
    let language ← Language.ofCode? dm.conditionLanguage
    pure (name, dm.rules.flatMap fun rule => match checkValidationRule dm language rule with
      | .ok _ => []
      | .error refusal => if refusal.kernelClasses.isEmpty then [refusal.detail] else refusal.kernelClasses)

/-- How many check-only models the Kernel lists, and whether Lean gives each the same classes. -/
def classesAgree (modelCheck : String) (checkOnly : List (String × String)) : Option (Nat × Bool) := do
  let kernel ← kernelClasses modelCheck fun name => checkOnly.any (·.1 == name)
  let lean ← leanClasses checkOnly
  pure (kernel.length, kernel.length == lean.length && (kernel.zip lean).all fun ((k, kc), (l, lc)) => k == l && kc == lc)

end A12Kernel.Dm.CheckOnlyClasses
