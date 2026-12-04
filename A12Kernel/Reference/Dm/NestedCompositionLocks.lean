module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # Compositions in a nested model

The [capture](../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/MANIFEST.sha256) holds a non-repeatable root `P` with an unindexed repeatable `O` of two slots holding a
repeatable `I` of two, `I` nominating `IK` unless a model says otherwise
([checkpoint](../../../docs/sources/fc4b-nested-probes.md#src-fc4b-compositions)). Each reader composes one construct the
earlier nested profiles keep refused with nesting: a keyed value read, a keyed read in a computation, a filter in a
computation, a filter, `$`, `CurrentRepetition` or `@From` beside a nomination, parent-relative requiredness beside one, a
keyed join of two nominated siblings below one row of `O`, an outer nomination read by key from the root, a keyed group
presence, a Date key, a fixed group or a third repetition level below a nominated level, and a repeatable root above a
nominated repeatable group. Every reading follows the nested binding the earlier nested locks fix, a key selecting among
the rows below the firing row of `O`: Lean needed no change. Every outcome was predicted before its probe except the extra
`Ne7` that `O`'s rules fire at its declared slot without a row, which spec/07 §1.3's slot walk explains.

The two controls `NCxKeyU` and `NCxJoinU` are contradictions only a per-row key explains: each row of `O` holding `T`
needs its own keyed row's `V`, two such rows are needed, and at most one `V` is allowed. Four check-only models hold what
the model check refuses: a keyed read crossing two nominations (`NCxTwoIn`) and each control's index removals. -/

namespace A12Kernel.Dm.NestedCompositionLocks

open Lean CaptureCodes

private def readers : List (String × Capture) := [
  ("NCxVal",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/NCxVal.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/request-NCxVal.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/artifact-NCxVal.json" }),
  ("NCxCmp",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/NCxCmp.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/request-NCxCmp.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/artifact-NCxCmp.json" }),
  ("NCxFSum",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/NCxFSum.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/request-NCxFSum.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/artifact-NCxFSum.json" }),
  ("NCxHav",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/NCxHav.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/request-NCxHav.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/artifact-NCxHav.json" }),
  ("NCxFrom",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/NCxFrom.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/request-NCxFrom.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/artifact-NCxFrom.json" }),
  ("NCxRep",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/NCxRep.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/request-NCxRep.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/artifact-NCxRep.json" }),
  ("NCxReq",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/NCxReq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/request-NCxReq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/artifact-NCxReq.json" }),
  ("NCxJoin",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/NCxJoin.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/request-NCxJoin.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/artifact-NCxJoin.json" }),
  ("NCxJoinK",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/NCxJoinK.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/request-NCxJoinK.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/artifact-NCxJoinK.json" }),
  ("NCxCorr",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/NCxCorr.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/request-NCxCorr.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/artifact-NCxCorr.json" }),
  ("NCxSum",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/NCxSum.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/request-NCxSum.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/artifact-NCxSum.json" }),
  ("NCxOut",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/NCxOut.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/request-NCxOut.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/artifact-NCxOut.json" }),
  ("NCxTwoOut",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/NCxTwoOut.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/request-NCxTwoOut.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/artifact-NCxTwoOut.json" }),
  ("NCxGrp",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/NCxGrp.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/request-NCxGrp.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/artifact-NCxGrp.json" }),
  ("NCxDate",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/NCxDate.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/request-NCxDate.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/artifact-NCxDate.json" }),
  ("NCxDeepReq",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/NCxDeepReq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/request-NCxDeepReq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/artifact-NCxDeepReq.json" }),
  ("NCxThree",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/NCxThree.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/request-NCxThree.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/artifact-NCxThree.json" }),
  ("NCxRoot",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/NCxRoot.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/request-NCxRoot.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/artifact-NCxRoot.json" })]

/-- Lean's codes equal the Kernel's on every reader row. -/
example : readers.all fun (_, c) => (codeRows c).any (·.all fun (_, kernel, lean) => kernel == lean) := by
  native_decide

/-- The reader documents Lean accepts and rejects are the Kernel's. -/
example : readers.all fun (_, c) => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

private def controls : List (String × Capture) := [
  ("NCxKeyU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/NCxKeyU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/request-NCxKeyU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/artifact-NCxKeyU.json" }),
  ("NCxKeyU-without-A",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/NCxKeyU-without-A.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/request-NCxKeyU-without-A.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/artifact-NCxKeyU-without-A.json" }),
  ("NCxKeyU-without-Two",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/NCxKeyU-without-Two.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/request-NCxKeyU-without-Two.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/artifact-NCxKeyU-without-Two.json" }),
  ("NCxKeyU-without-OneV",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/NCxKeyU-without-OneV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/request-NCxKeyU-without-OneV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/artifact-NCxKeyU-without-OneV.json" }),
  ("NCxJoinU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/NCxJoinU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/request-NCxJoinU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/artifact-NCxJoinU.json" }),
  ("NCxJoinU-without-NoJ",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/NCxJoinU-without-NoJ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/request-NCxJoinU-without-NoJ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/artifact-NCxJoinU-without-NoJ.json" }),
  ("NCxJoinU-without-NeedV",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/NCxJoinU-without-NeedV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/request-NCxJoinU-without-NeedV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/artifact-NCxJoinU-without-NeedV.json" }),
  ("NCxJoinU-without-Two",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/NCxJoinU-without-Two.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/request-NCxJoinU-without-Two.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/artifact-NCxJoinU-without-Two.json" }),
  ("NCxJoinU-without-OneJ",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/NCxJoinU-without-OneJ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/request-NCxJoinU-without-OneJ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/artifact-NCxJoinU-without-OneJ.json" })]

private def accepted (name : String) : Option (List (String × Bool)) :=
  ((controls.lookup name).bind codeRows).map (·.map fun (row, kernel, _) => (row, kernel.isEmpty))

/-- Lean's codes equal the Kernel's on every control row. -/
example : controls.all fun (_, c) => (codeRows c).any (·.all fun (_, kernel, lean) => kernel == lean) := by
  native_decide

/-- Each control rejects every row, and each removal accepts exactly its member's row. -/
example : controls.all fun (name, _) =>
    match name.splitOn "-without-" with
    | [_] => (accepted name).any (·.all fun (_, ok) => !ok)
    | [_, rule] => (accepted name).any (·.all fun (row, ok) => ok == (row == s!"for{rule}"))
    | _ => false := by
  native_decide

example : controls.all fun (_, c) => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

/-- The 31.3.1 model check's codes per check-only model. -/
private def modelCheck : String := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/model-check.json"

private def checkOnlyNames : List String := ["NCxTwoIn", "NCxKeyU-without-IIdx", "NCxJoinU-without-IIdx", "NCxJoinU-without-JIdx"]

private def kernelClasses : Option (List (String × List String)) := do
  let checks ← ((Json.parse modelCheck).toOption >>= (·.getObjValAs? (Array Json) "checks" |>.toOption))
  let classes ← checks.toList.mapM fun check => do
    let model ← (check.getObjValAs? String "model").toOption
    let codes ← (check.getObjValAs? (Array String) "codes").toOption
    pure ((model.dropEnd 5).toString, codes.toList)
  pure (classes.filter fun (model, _) => checkOnlyNames.contains model)

private def checkOnly : List (String × String) := [
  ("NCxTwoIn", include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/NCxTwoIn.json"),
  ("NCxKeyU-without-IIdx", include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/NCxKeyU-without-IIdx.json"),
  ("NCxJoinU-without-IIdx", include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/NCxJoinU-without-IIdx.json"),
  ("NCxJoinU-without-JIdx", include_str "../../../evidence/kernel-31.3.1/captures/fc4b-compositions-2026-12-04/NCxJoinU-without-JIdx.json")]

/-- The classes Lean's reader gives a model's rules, one per refused rule. -/
private def leanClasses : Option (List (String × List String)) :=
  checkOnly.mapM fun (name, text) => do
    let dm ← ((parseModelJson text).bind (readModel ·)).toOption
    let language ← Language.ofCode? dm.conditionLanguage
    let classes := dm.rules.flatMap fun rule => match checkValidationRule dm language rule with
      | .ok _ => []
      | .error refusal => if refusal.kernelClasses.isEmpty then [refusal.detail] else refusal.kernelClasses
    pure (name, classes)

/-- `NCxTwoIn`'s keyed read of `I` from `O`, both nominated, draws `MVK_MULTIPLE_INDEX_FIELDS`. Without `I`'s index,
`NCxKeyU`'s keyed read draws `MVK_NO_INDEX_FIELD` and `NCxJoinU`'s join `MVK_ERROR_FIELD_NO_INDEX`; without `J`'s, the join
draws `MVK_NO_WILDCARD`. So every index declaration is fixed by admission. -/
example : (do
    let kernel ← kernelClasses
    let lean ← leanClasses
    pure (kernel.length, kernel == lean)) = some (4, true) := by
  native_decide

end A12Kernel.Dm.NestedCompositionLocks
