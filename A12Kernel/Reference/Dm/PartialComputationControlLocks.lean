module

public import A12Kernel.Reference.Dm.PartialMessageCapture
public meta import A12Kernel.Reference.Dm.PartialMessageCapture

@[expose] public section

/-! # Generated computation rules under a partial call against kernel 31.3.1

The [partial computation controls](../../../evidence/kernel-31.3.1/captures/fc10b-partial-computations-2026-11-25/MANIFEST.sha256) run one computation per model over a fixed root `P`
holding Numbers `A`, `B` and `T` and a repeatable `R` of capacity three holding Numbers `X`, `Y` and `Z`, through
`validateFull` and `validatePart` with one relevant set per row
([checkpoint](../../../docs/sources/fc10b-partial-probes.md#src-fc10b-partial-computations)). A computation's
generated rule answers a partial call as an authored rule over its target and operands:

| Control | Computation | Silent under the partial call |
|---|---|---|
| CScalar | `T = [A] + [B]` | the target alone or beside one operand, the operands alone, and an empty target |
| CRow | `Z = [X] + [Y]` per row | the target column alone, and row 2's target, whose row agrees, beside the operand columns |
| CSum | `T = Sum(R*/X)` | the target alone, and both rows' `X` named concretely |
| CPre | `[A] + [B]` where `[B] > 0` | without the precondition's operand |
| CAlt | `[A]` where `[A] > 5`, else `[B]` | without the deciding precondition's operand or the selected alternative's |
| CRowRoot | `Z = [X] + [../A]` per row | without the root operand, and row 2, whose row agrees |
-/

namespace A12Kernel.Dm.PartialComputationControlLocks

open CaptureCodes PartialMessageCapture

private def controls : List (String × Capture) := [
  ("CScalar",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-computations-2026-11-25/CScalar.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-computations-2026-11-25/request-CScalar.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-computations-2026-11-25/artifact-CScalar.json" }),
  ("CRow",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-computations-2026-11-25/CRow.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-computations-2026-11-25/request-CRow.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-computations-2026-11-25/artifact-CRow.json" }),
  ("CSum",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-computations-2026-11-25/CSum.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-computations-2026-11-25/request-CSum.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-computations-2026-11-25/artifact-CSum.json" }),
  ("CPre",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-computations-2026-11-25/CPre.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-computations-2026-11-25/request-CPre.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-computations-2026-11-25/artifact-CPre.json" }),
  ("CAlt",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-computations-2026-11-25/CAlt.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-computations-2026-11-25/request-CAlt.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-computations-2026-11-25/artifact-CAlt.json" }),
  ("CRowRoot",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-computations-2026-11-25/CRowRoot.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-computations-2026-11-25/request-CRowRoot.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-computations-2026-11-25/artifact-CRowRoot.json" })]

/-- Lean's partial acceptance agrees with the Kernel's on every row, and full validation's too. -/
example : controls.map (fun (name, c) => (name, acceptedPartial c.model c.request c.artifact)) = [
    ("CScalar", some ["T", "TA", "AB", "emptyT", "emptyT-all"]), ("CRow", some ["Z", "Z2"]),
    ("CSum", some ["T", "rows"]), ("CPre", some ["noB"]),
    ("CAlt", some ["noA", "noB", "hit-all", "hit-noB", "hit-noA"]), ("CRowRoot", some ["noA", "row2"])] ∧
    controls.all (fun (_, c) => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome) := by
  native_decide

/-- Every row's partial messages agree by code, error pointer and type, and some row of each control fires. -/
example : controls.all fun (_, c) => (partialMessages c.model c.request c.artifact).any fun rows =>
    rows.all (fun (_, lean, kernel) => lean == kernel) && rows.any (fun (_, _, kernel) => !kernel.isEmpty) := by
  native_decide

end A12Kernel.Dm.PartialComputationControlLocks
