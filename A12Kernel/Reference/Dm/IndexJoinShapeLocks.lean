module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # A keyed join at depth and beside a further nomination

The [capture](../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/MANIFEST.sha256) places a
String-keyed presence join `J` of `R1`'s `V` with `R2`'s below a non-repeatable root `P` in four shapes: `Deep`,
`R1` inside a fixed `F` and `R2` directly in `P`, as `PJoinDeep` of the
[depth capture](../../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/MANIFEST.sha256) does; `DeepBoth`,
each inside its own fixed group; `BesideR`, a sibling pair beside a third indexed repeatable `R3`; and `BesideF`, a
sibling pair beside a fixed `N` nominating its own `K`. `JDeepBoth`, `JBesideR` and `JBesideF` read `match`,
`noMatch` and `extraKey` rows, the last keying the further nomination's row like `R1`'s.

Each shape's control `J…U` adds `PinK1` and `PinK2` holding each side's key at `a` and, in `P`, `NeedV1` and
`NeedV2` asking a filled `V` on each side, each reporting on a String `Z` and ending `Or FieldFilled(Z)`, so
the two rows pair and `J` fires. Each control comes with one model per removal of a rule, probed over the
same rows, one of which only that rule rejects, and check-only models removing one index declaration. Each
row's Kernel codes are compared with Lean's and its acceptance under both relations with
`sampleAcceptance`'s; each check-only model's classes with the ones Lean's reader gives its rules. -/

namespace A12Kernel.Dm.IndexJoinShapeLocks

open Lean CaptureCodes

private def controls : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JDeepU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/request-JDeepU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/artifact-JDeepU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JDeepU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/request-JDeepU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/artifact-JDeepU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JDeepU-without-PinK1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/request-JDeepU-without-PinK1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/artifact-JDeepU-without-PinK1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JDeepU-without-PinK2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/request-JDeepU-without-PinK2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/artifact-JDeepU-without-PinK2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JDeepU-without-NeedV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/request-JDeepU-without-NeedV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/artifact-JDeepU-without-NeedV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JDeepU-without-NeedV2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/request-JDeepU-without-NeedV2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/artifact-JDeepU-without-NeedV2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JDeepBoth.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/request-JDeepBoth.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/artifact-JDeepBoth.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JDeepBothU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/request-JDeepBothU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/artifact-JDeepBothU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JDeepBothU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/request-JDeepBothU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/artifact-JDeepBothU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JDeepBothU-without-PinK1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/request-JDeepBothU-without-PinK1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/artifact-JDeepBothU-without-PinK1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JDeepBothU-without-PinK2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/request-JDeepBothU-without-PinK2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/artifact-JDeepBothU-without-PinK2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JDeepBothU-without-NeedV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/request-JDeepBothU-without-NeedV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/artifact-JDeepBothU-without-NeedV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JDeepBothU-without-NeedV2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/request-JDeepBothU-without-NeedV2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/artifact-JDeepBothU-without-NeedV2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JBesideR.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/request-JBesideR.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/artifact-JBesideR.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JBesideRU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/request-JBesideRU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/artifact-JBesideRU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JBesideRU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/request-JBesideRU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/artifact-JBesideRU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JBesideRU-without-PinK1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/request-JBesideRU-without-PinK1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/artifact-JBesideRU-without-PinK1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JBesideRU-without-PinK2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/request-JBesideRU-without-PinK2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/artifact-JBesideRU-without-PinK2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JBesideRU-without-NeedV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/request-JBesideRU-without-NeedV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/artifact-JBesideRU-without-NeedV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JBesideRU-without-NeedV2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/request-JBesideRU-without-NeedV2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/artifact-JBesideRU-without-NeedV2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JBesideF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/request-JBesideF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/artifact-JBesideF.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JBesideFU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/request-JBesideFU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/artifact-JBesideFU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JBesideFU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/request-JBesideFU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/artifact-JBesideFU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JBesideFU-without-PinK1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/request-JBesideFU-without-PinK1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/artifact-JBesideFU-without-PinK1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JBesideFU-without-PinK2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/request-JBesideFU-without-PinK2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/artifact-JBesideFU-without-PinK2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JBesideFU-without-NeedV1.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/request-JBesideFU-without-NeedV1.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/artifact-JBesideFU-without-NeedV1.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JBesideFU-without-NeedV2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/request-JBesideFU-without-NeedV2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/artifact-JBesideFU-without-NeedV2.json" } ]

/-- A join pairs by key wherever its sides lie, a further nomination beside the pair leaving it unchanged:
each control rejects every row, and each removal of one rule accepts exactly the row only that rule
rejects. -/
example : controls.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", [], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", [], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", [], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", [], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV1"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", [], true)],
      [("match", ["J"], true), ("noMatch", [], true), ("extraKey", [], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", [], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", [], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", [], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", [], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV1"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", [], true)],
      [("match", ["J"], true), ("noMatch", [], true), ("extraKey", [], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", [], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", [], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", [], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", [], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV1"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", [], true)],
      [("match", ["J"], true), ("noMatch", [], true), ("extraKey", [], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", [], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", [], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV1", "NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", [], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV2"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", [], true), ("forNeedV2", ["NeedV2"], true)],
      [("empty", ["NeedV1"], true), ("forJ", ["J"], true), ("forPinK1", ["PinK1"], true), ("forPinK2", ["PinK2"], true), ("forNeedV1", ["NeedV1"], true), ("forNeedV2", [], true)]] := by
  native_decide

example : controls.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

/-- The 31.3.1 model check's codes per check-only model. -/
private def modelCheck : String := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/model-check.json"

private def kernelClasses : Option (List (String × List String)) := do
  let checks ← ((Json.parse modelCheck).toOption >>= (·.getObjValAs? (Array Json) "checks" |>.toOption))
  let classes ← checks.toList.mapM fun check => do
    let model ← (check.getObjValAs? String "model").toOption
    let codes ← (check.getObjValAs? (Array String) "codes").toOption
    pure ((model.dropEnd 5).toString, codes.toList)
  pure (classes.filter (·.1.endsWith "Idx"))

private def checkOnly : List (String × String) := [
  ("JDeepU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JDeepU-without-R1Idx.json"),
  ("JDeepU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JDeepU-without-R2Idx.json"),
  ("JDeepBothU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JDeepBothU-without-R1Idx.json"),
  ("JDeepBothU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JDeepBothU-without-R2Idx.json"),
  ("JBesideRU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JBesideRU-without-R1Idx.json"),
  ("JBesideRU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JBesideRU-without-R2Idx.json"),
  ("JBesideRU-without-R3Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JBesideRU-without-R3Idx.json"),
  ("JBesideFU-without-R1Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JBesideFU-without-R1Idx.json"),
  ("JBesideFU-without-R2Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JBesideFU-without-R2Idx.json"),
  ("JBesideFU-without-NIdx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/JBesideFU-without-NIdx.json")]

/-- The classes Lean's reader gives a model's rules, each once, in first-refusal order. -/
private def leanClasses : Option (List (String × List String)) :=
  checkOnly.mapM fun (name, text) => do
    let dm ← ((parseModelJson text).bind (readModel ·)).toOption
    let language ← Language.ofCode? dm.conditionLanguage
    let classes := dm.rules.flatMap fun rule => match checkValidationRule dm language rule with
      | .ok _ => []
      | .error refusal => if refusal.kernelClasses.isEmpty then [refusal.detail] else refusal.kernelClasses
    pure (name, classes.eraseDups)

/-- Removing the error side's index draws `MVK_ERROR_FIELD_NO_INDEX`, and the partner's `MVK_NO_WILDCARD`,
in every shape, and removing the further nomination draws nothing. -/
example : (do
    let kernel ← kernelClasses
    let lean ← leanClasses
    pure (kernel.length, (kernel.zip lean).all fun ((k, kc), (l, lc)) => k == l && kc == lc)) =
    some (10, true) := by
  native_decide

end A12Kernel.Dm.IndexJoinShapeLocks
