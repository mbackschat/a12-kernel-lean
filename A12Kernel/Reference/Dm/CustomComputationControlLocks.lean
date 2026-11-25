module

public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # Generated rules over Custom fields and registered types against kernel 31.3.1

The [capture](../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/MANIFEST.sha256) runs
the controls that let FC9b's Q2 request admit a computation whose generated validation rule reads or writes a
Custom field, or whose precondition holds `Valid` or `Invalid` naming a type. Each model is a root `P` over some
of a String `S` or `ST` (maximum 5), Custom fields `C` and `CT` of the type `Code` (pattern `[a-z]+`, maximum 3)
the request registers, and Numbers `N`, `M` and `K`, with a requiredness rule on every field and one computation;
each request holds the cross product of its own fields' values.

Full validation runs no computation: each computation acts as its generated rule `FieldFilled(F) And precondition
And [F] != operation` ([spec/09 §6](../../../spec/09-computations.md#6-the-implicit-validation-rule-precisely))
and is one removable constraint, named by its computation element path. A Custom target or operand is judged by
its registered type, which draws its own finding on a stored text outside the pattern, and a generated rule that
reaches a precondition naming an unregistered type aborts, reporting the computation's code once as VALUE. A
control's accepted rows are those with no message, which Lean finds from the model and request alone and the
Kernel's run confirms:

| Control | Mechanism | Accepted |
|---|---|---|
| CbCopy | `CT` computed as `[S]`, both required | `S=ab,CT=ab`, the one pair where `CT` equals `S` and meets the type |
| CbCopyU | CbCopy beside `RU`, which rejects an `S` outside `[A-Z]+` | none; the one `S` it keeps, `AB`, is rejected by the lower-case type as a `CT` |
| CbRead | `ST` computed as `[C]`, both required | `C=ab,ST=ab`; an `AB` operand draws the type's finding and leaves `ST` cleared |
| CbReadU | CbRead beside `RU`, which rejects an `ST` outside `[A-Z]+` | none; the one `ST` it keeps, `AB`, needs the operand `AB`, which the type rejects |
| CbValid | `N` computed 1 when `Valid(S, "Code")`, beside `R2` rejecting a filled `N` other than 2 | `N=2` with `S` of `AB` or `abcd`, where the precondition fails |
| CbValidU | CbValid beside `RL`, which rejects an `S` outside `[a-z]` | none; the one `S` it keeps, `a`, is valid, so the generated rule wants `N` 1 and `R2` wants 2 |
| CbInvalid | `M` computed 1 when `Invalid(S, "Code")`, beside `R2` rejecting a filled `M` other than 2 | `M=2` with `S` of `ab` or `a`, where the precondition fails |
| CbInvalidU | CbInvalid beside `RU`, which rejects an `S` outside `[A-Z]+` | none; the one `S` it keeps, `AB`, is invalid, so the generated rule wants `M` 1 and `R2` wants 2 |
| CbUnreg | `K` computed 1 when `Valid(S, "Nope")`, a type the request does not register | none; a filled `S` beside a filled `K` aborts the generated rule, which reports its code |

A removal model drops one requiredness rule, rule or computation of a `…U` control or of `CbUnreg`; each accepts a
listed document, so every dropped member belongs to its control's explanation. -/

namespace A12Kernel.Dm.CustomComputationControlLocks

open CaptureCodes

private def controls : List (String × Capture) := [
  ("CbCopy",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/CbCopy.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/request-CbCopy.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/artifact-CbCopy.json" }),
  ("CbCopyU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/CbCopyU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/request-CbCopyU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/artifact-CbCopyU.json" }),
  ("CbRead",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/CbRead.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/request-CbRead.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/artifact-CbRead.json" }),
  ("CbReadU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/CbReadU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/request-CbReadU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/artifact-CbReadU.json" }),
  ("CbValid",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/CbValid.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/request-CbValid.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/artifact-CbValid.json" }),
  ("CbValidU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/CbValidU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/request-CbValidU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/artifact-CbValidU.json" }),
  ("CbInvalid",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/CbInvalid.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/request-CbInvalid.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/artifact-CbInvalid.json" }),
  ("CbInvalidU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/CbInvalidU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/request-CbInvalidU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/artifact-CbInvalidU.json" }),
  ("CbUnreg",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/CbUnreg.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/request-CbUnreg.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/artifact-CbUnreg.json" }),
  ("CbCopyU-noReqS",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/CbCopyU-noReqS.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/request-CbCopyU-noReqS.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/artifact-CbCopyU-noReqS.json" }),
  ("CbCopyU-noReqCT",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/CbCopyU-noReqCT.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/request-CbCopyU-noReqCT.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/artifact-CbCopyU-noReqCT.json" }),
  ("CbCopyU-noCTc",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/CbCopyU-noCTc.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/request-CbCopyU-noCTc.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/artifact-CbCopyU-noCTc.json" }),
  ("CbCopyU-noRU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/CbCopyU-noRU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/request-CbCopyU-noRU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/artifact-CbCopyU-noRU.json" }),
  ("CbReadU-noReqC",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/CbReadU-noReqC.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/request-CbReadU-noReqC.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/artifact-CbReadU-noReqC.json" }),
  ("CbReadU-noReqST",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/CbReadU-noReqST.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/request-CbReadU-noReqST.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/artifact-CbReadU-noReqST.json" }),
  ("CbReadU-noSTc",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/CbReadU-noSTc.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/request-CbReadU-noSTc.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/artifact-CbReadU-noSTc.json" }),
  ("CbReadU-noRU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/CbReadU-noRU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/request-CbReadU-noRU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/artifact-CbReadU-noRU.json" }),
  ("CbValidU-noReqS",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/CbValidU-noReqS.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/request-CbValidU-noReqS.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/artifact-CbValidU-noReqS.json" }),
  ("CbValidU-noReqN",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/CbValidU-noReqN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/request-CbValidU-noReqN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/artifact-CbValidU-noReqN.json" }),
  ("CbValidU-noR2",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/CbValidU-noR2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/request-CbValidU-noR2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/artifact-CbValidU-noR2.json" }),
  ("CbValidU-noNv",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/CbValidU-noNv.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/request-CbValidU-noNv.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/artifact-CbValidU-noNv.json" }),
  ("CbValidU-noRL",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/CbValidU-noRL.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/request-CbValidU-noRL.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/artifact-CbValidU-noRL.json" }),
  ("CbInvalidU-noReqS",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/CbInvalidU-noReqS.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/request-CbInvalidU-noReqS.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/artifact-CbInvalidU-noReqS.json" }),
  ("CbInvalidU-noReqM",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/CbInvalidU-noReqM.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/request-CbInvalidU-noReqM.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/artifact-CbInvalidU-noReqM.json" }),
  ("CbInvalidU-noR2",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/CbInvalidU-noR2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/request-CbInvalidU-noR2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/artifact-CbInvalidU-noR2.json" }),
  ("CbInvalidU-noMi",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/CbInvalidU-noMi.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/request-CbInvalidU-noMi.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/artifact-CbInvalidU-noMi.json" }),
  ("CbInvalidU-noRU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/CbInvalidU-noRU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/request-CbInvalidU-noRU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/artifact-CbInvalidU-noRU.json" }),
  ("CbUnreg-noReqS",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/CbUnreg-noReqS.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/request-CbUnreg-noReqS.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/artifact-CbUnreg-noReqS.json" }),
  ("CbUnreg-noReqK",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/CbUnreg-noReqK.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/request-CbUnreg-noReqK.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/artifact-CbUnreg-noReqK.json" }),
  ("CbUnreg-noKu",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/CbUnreg-noKu.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/request-CbUnreg-noKu.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25/artifact-CbUnreg-noKu.json" })]

/-- Per control, the rows whose Kernel run reports no message, `none` where Lean's codes differ from the
Kernel's on any row. -/
private def accepted (c : Capture) : Option (List String) := do
  let rows ← codeRows c
  if !rows.all fun (_, kernel, lean) => kernel == lean then none
  pure (rows.filterMap fun (name, kernel, _) => if kernel.isEmpty then some name else none)

/-- Lean's validation codes equal the Kernel's on every row of every control, and the rows accepted are the
measured ones. A generated rule that reaches the undeclared type, as under `CbUnreg`, aborts and reports its own
code, which Lean reaches as well. -/
example : controls.map (fun (name, c) => (name, accepted c)) = [
    ("CbCopy", ["S=ab,CT=ab"]),
    ("CbCopyU", []),
    ("CbRead", ["C=ab,ST=ab"]),
    ("CbReadU", []),
    ("CbValid", ["S=AB,N=2", "S=abcd,N=2"]),
    ("CbValidU", []),
    ("CbInvalid", ["S=ab,M=2", "S=a,M=2"]),
    ("CbInvalidU", []),
    ("CbUnreg", []),
    ("CbCopyU-noReqS", ["CT=ab", "CT=cd"]),
    ("CbCopyU-noReqCT", ["S=AB"]),
    ("CbCopyU-noCTc", ["S=AB,CT=ab", "S=AB,CT=cd"]),
    ("CbCopyU-noRU", ["S=ab,CT=ab"]),
    ("CbReadU-noReqC", ["ST=AB"]),
    ("CbReadU-noReqST", ["C=ab", "C=cd"]),
    ("CbReadU-noSTc", ["C=ab,ST=AB", "C=cd,ST=AB"]),
    ("CbReadU-noRU", ["C=ab,ST=ab"]),
    ("CbValidU-noReqS", ["N=2"]),
    ("CbValidU-noReqN", ["S=a"]),
    ("CbValidU-noR2", ["S=a,N=1"]),
    ("CbValidU-noNv", ["S=a,N=2"]),
    ("CbValidU-noRL", ["S=AB,N=2", "S=abcd,N=2"]),
    ("CbInvalidU-noReqS", ["M=2"]),
    ("CbInvalidU-noReqM", ["S=AB"]),
    ("CbInvalidU-noR2", ["S=AB,M=1"]),
    ("CbInvalidU-noMi", ["S=AB,M=2"]),
    ("CbInvalidU-noRU", ["S=ab,M=2", "S=a,M=2"]),
    ("CbUnreg-noReqS", ["K=1", "K=2"]),
    ("CbUnreg-noReqK", ["S=ab", "S=AB", "S=abcd", "S=a"]),
    ("CbUnreg-noKu", ["S=ab,K=1", "S=ab,K=2", "S=AB,K=1", "S=AB,K=2",
      "S=abcd,K=1", "S=abcd,K=2", "S=a,K=1", "S=a,K=2"])].map fun (name, rows) => (name, some rows) := by
  native_decide

/-- Lean's computed outcomes and formal-error channel equal the Kernel's on every row of every control. -/
example : controls.all fun (_, c) => ComputeCapture.agreed c.model c.request c.artifact := by
  native_decide

end A12Kernel.Dm.CustomComputationControlLocks
