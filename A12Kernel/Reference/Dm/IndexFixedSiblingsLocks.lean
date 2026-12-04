module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # Keyed reads of a fixed-siblings pair's groups

The [capture](../../../evidence/kernel-31.3.1/captures/fc3c-fixed-siblings-2026-12-04/MANIFEST.sha256) holds an unindexed repeatable `U` of three slots below a
non-repeatable root `P`, with two fixed groups `F` and `B` inside it each nominating its own String key, read by rules
declared in `U` ([checkpoint](../../../docs/sources/fc3c-index-key-probes.md#src-fc3c-fixed-siblings)). Each held row
reads its own instance, and at a declared slot without a row the fixed group's column is empty, so `[F/FN For "a"] != 7`
fires there on the fillable `0` (`KFsRead`, and `KFsReadB` over `B`, predicted before its probe). Lean read such a slot's
index cell and failed with a missing row before `resolveIndexColumnAt` gave a fixed group under an absent row an empty
column.

The value control `KFsValU` comes with one model per removal of a rule; two check-only models hold reads the model check
refuses: the negative positions in `U` (`KFsNeg`) and every keyed read of a `nested` pair's fixed group from its
repeatable group (`KNfRead`). -/

namespace A12Kernel.Dm.IndexFixedSiblingsLocks

open Lean CaptureCodes

private def readers : List (String × Capture) := [
  ("KFsRead",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-fixed-siblings-2026-12-04/KFsRead.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-fixed-siblings-2026-12-04/request-KFsRead.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-fixed-siblings-2026-12-04/artifact-KFsRead.json" }),
  ("KFsReadB",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-fixed-siblings-2026-12-04/KFsReadB.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-fixed-siblings-2026-12-04/request-KFsReadB.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-fixed-siblings-2026-12-04/artifact-KFsReadB.json" })]

/-- Lean's codes equal the Kernel's on every reader row, the slots without a row included. -/
example : readers.all fun (_, c) => (codeRows c).any (·.all fun (_, kernel, lean) => kernel == lean) := by
  native_decide

private def controls : List (String × Capture) := [
  ("KFsValU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-fixed-siblings-2026-12-04/KFsValU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-fixed-siblings-2026-12-04/request-KFsValU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-fixed-siblings-2026-12-04/artifact-KFsValU.json" }),
  ("KFsValU-without-J",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-fixed-siblings-2026-12-04/KFsValU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-fixed-siblings-2026-12-04/request-KFsValU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-fixed-siblings-2026-12-04/artifact-KFsValU-without-J.json" }),
  ("KFsValU-without-NeedRow",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-fixed-siblings-2026-12-04/KFsValU-without-NeedRow.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-fixed-siblings-2026-12-04/request-KFsValU-without-NeedRow.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-fixed-siblings-2026-12-04/artifact-KFsValU-without-NeedRow.json" }),
  ("KFsValU-without-PinN",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-fixed-siblings-2026-12-04/KFsValU-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-fixed-siblings-2026-12-04/request-KFsValU-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-fixed-siblings-2026-12-04/artifact-KFsValU-without-PinN.json" }),
  ("KFsValU-without-ZOff",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-fixed-siblings-2026-12-04/KFsValU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-fixed-siblings-2026-12-04/request-KFsValU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-fixed-siblings-2026-12-04/artifact-KFsValU-without-ZOff.json" })]

private def accepted (name : String) : Option (List (String × Bool)) :=
  ((controls.lookup name).bind codeRows).map (·.map fun (row, kernel, _) => (row, kernel.isEmpty))

/-- Lean's codes equal the Kernel's on every control row. -/
example : controls.all fun (_, c) => (codeRows c).any (·.all fun (_, kernel, lean) => kernel == lean) := by
  native_decide

/-- The control rejects every row, and each removal accepts only its member's rows; `PinN`'s include `forPinN0`, three
rows without `F`, whose no-match reads the fillable `0`. Every witness fills all three slots, since a slot without a row
would fire `PinN` on that `0`. -/
example : controls.all fun (name, _) =>
    match name.splitOn "-without-" with
    | [_] => (accepted name).any (·.all fun (_, ok) => !ok)
    | [_, rule] => (accepted name).any (·.all fun (row, ok) => ok == row.startsWith s!"for{rule}")
    | _ => false := by
  native_decide

example : controls.all fun (_, c) => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

/-- The 31.3.1 model check's codes per check-only model. -/
private def modelCheck : String := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-fixed-siblings-2026-12-04/model-check.json"

private def kernelClasses : Option (List (String × List String)) := do
  let checks ← ((Json.parse modelCheck).toOption >>= (·.getObjValAs? (Array Json) "checks" |>.toOption))
  let classes ← checks.toList.mapM fun check => do
    let model ← (check.getObjValAs? String "model").toOption
    let codes ← (check.getObjValAs? (Array String) "codes").toOption
    pure ((model.dropEnd 5).toString, codes.toList)
  pure (classes.filter fun (model, _) => model == "KFsNeg" || model == "KNfRead")

private def checkOnly : List (String × String) := [
  ("KFsNeg", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-fixed-siblings-2026-12-04/KFsNeg.json"),
  ("KNfRead", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-fixed-siblings-2026-12-04/KNfRead.json")]

/-- The classes Lean's reader gives a model's rules, one per rule. -/
private def leanClasses : Option (List (String × List String)) :=
  checkOnly.mapM fun (name, text) => do
    let dm ← ((parseModelJson text).bind (readModel ·)).toOption
    let language ← Language.ofCode? dm.conditionLanguage
    let classes := dm.rules.flatMap fun rule => match checkValidationRule dm language rule with
      | .ok _ => []
      | .error refusal => if refusal.kernelClasses.isEmpty then [refusal.detail] else refusal.kernelClasses
    pure (name, classes)

/-- `FieldNotFilled` and `GroupNotFilled` of a keyed read in `U` draw `MVK_NEG_CONDITION_IN_ITERATION`, unguarded, and
each of `KNfRead`'s six readers `MVK_MULTIPLE_INDEX_FIELDS`, its chain crossing two nominations. -/
example : (do
    let kernel ← kernelClasses
    let lean ← leanClasses
    pure (kernel.length, kernel == lean)) = some (2, true) := by
  native_decide

end A12Kernel.Dm.IndexFixedSiblingsLocks
