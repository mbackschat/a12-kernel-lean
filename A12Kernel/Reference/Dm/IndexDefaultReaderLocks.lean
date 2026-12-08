module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes
public import A12Kernel.Reference.Dm.ComputeCapture
public meta import A12Kernel.Reference.Dm.ComputeCapture
public import A12Kernel.Reference.Dm.FieldTypeDeclarationRead
public meta import A12Kernel.Reference.Dm.FieldTypeDeclarationRead

@[expose] public section

/-! # Readers of an untypeable index default

The [untypeable-default capture](../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/MANIFEST.sha256) gives an Enumeration index of a
non-repeatable `N` and of a two-slot repeatable `R` an `sValue` that no document can type, a declared value padded
with ASCII spaces or a tab, or a single space, and reads it with `[K] == "A"`, `[K] != "A"`, `FieldFilled`,
`FieldNotFilled`, a starred `NumberOfFilledFields`, a computation copying the key and, over the values `1` and `2`,
`FieldValueAsNumber` ([checkpoint](../../../docs/sources/fc3b-index-default-probes.md#src-fc3d-untypeable-default)).
The staged text is the `sValue` as written: it fills the key, equals no typed value and is copied unchanged, while
`FieldValueAsNumber` reaching ` 1`, `1 `, `\t1` or ` 1 ` raises, which fires its rule as a runtime failure. Beside it, twelve
models classify `sValue`s: one that trims to a declared value or to nothing builds, `A\n` and a lone LF included; an
undeclared or case-variant value draws `MVK_S_VALUE_INVALID`; and one that still holds a CR or LF once trimmed draws
the codeless line-break class instead. -/

namespace A12Kernel.Dm.IndexDefaultReaderLocks

open Lean CaptureCodes

private def readers : List (String × Capture) := [
  ("RBlank",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/RBlank.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/request-RBlank.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/artifact-RBlank.json" }),
  ("RNum",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/RNum.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/request-RNum.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/artifact-RNum.json" }),
  ("RNumB",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/RNumB.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/request-RNumB.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/artifact-RNumB.json" }),
  ("RNumR",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/RNumR.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/request-RNumR.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/artifact-RNumR.json" }),
  ("RNumT",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/RNumT.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/request-RNumT.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/artifact-RNumT.json" }),
  ("RPadB",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/RPadB.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/request-RPadB.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/artifact-RPadB.json" }),
  ("RPadL",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/RPadL.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/request-RPadL.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/artifact-RPadL.json" }),
  ("RPadR",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/RPadR.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/request-RPadR.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/artifact-RPadR.json" }),
  ("RTab",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/RTab.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/request-RTab.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/artifact-RTab.json" })]

/-- Lean's computed outcomes and formal-error channel agree with the Kernel's on every row. -/
example : readers.all fun (_, c) => ComputeCapture.agreed c.model c.request c.artifact := by
  native_decide

/-- Lean's full-validation codes agree with the Kernel's on every row. -/
example : readers.all fun (_, c) => (codeRows c).any (·.all fun (_, kernel, lean) => kernel == lean) := by
  native_decide

/-! The [line-break capture](../../../docs/sources/fc3b-index-default-probes.md#src-fc3d-line-break-default)
stages a lone LF, `A\n` or a lone CR as `RPadL`'s default, and the
[copies capture](../../../docs/sources/fc3b-index-default-probes.md#src-fc3d-line-break-copies) repeats each model with
`Echo` permitting line breaks. Validation reads each default as `RPadL` reads its padded one. In `rLone`, the lone `R`
row holding only `V`, the copy holds the raw default: errored where its String target forbids a line break, a value
where the target permits one, so the target's line-break check alone errs it. -/
private def lineBreaks : List (String × Capture) := [
  ("RBreakLF",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-line-break-default-2026-12-07/RBreakLF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-line-break-default-2026-12-07/request-RBreakLF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-line-break-default-2026-12-07/artifact-RBreakLF.json" }),
  ("RBreakLFLB",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-line-break-copies-2026-12-08/RBreakLFLB.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-line-break-copies-2026-12-08/request-RBreakLFLB.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-line-break-copies-2026-12-08/artifact-RBreakLFLB.json" }),
  ("RBreakCR",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-line-break-default-2026-12-07/RBreakCR.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-line-break-default-2026-12-07/request-RBreakCR.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-line-break-default-2026-12-07/artifact-RBreakCR.json" }),
  ("RBreakCRLB",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-line-break-copies-2026-12-08/RBreakCRLB.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-line-break-copies-2026-12-08/request-RBreakCRLB.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-line-break-copies-2026-12-08/artifact-RBreakCRLB.json" }),
  ("RBreakT",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-line-break-default-2026-12-07/RBreakT.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-line-break-default-2026-12-07/request-RBreakT.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-line-break-default-2026-12-07/artifact-RBreakT.json" }),
  ("RBreakTLB",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-line-break-copies-2026-12-08/RBreakTLB.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-line-break-copies-2026-12-08/request-RBreakTLB.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-line-break-copies-2026-12-08/artifact-RBreakTLB.json" })]

/-- Lean's full-validation codes agree with the Kernel's on every row of both line-break captures. -/
example : lineBreaks.all fun (_, c) => (codeRows c).any (·.all fun (_, kernel, lean) => kernel == lean) := by
  native_decide

/-- `rLone`'s computed outcomes, when Lean's outcomes and formal-error channel agree with the Kernel's on every row. -/
private def loneCopy (name : String) : Option (List ComputedOutcome) := do
  let c ← lineBreaks.lookup name
  (← ComputeCapture.agreedOutcomes c.model c.request c.artifact)[2]?

/-- Every row agrees, and `rLone`'s copy is errored with the raw default exactly where `Echo` forbids line breaks. -/
example : ["LF", "CR", "T"].map (fun s => (loneCopy s!"RBreak{s}", loneCopy s!"RBreak{s}LB")) ==
    ["\n", "\r", "A\n"].map fun raw =>
      (some [{ pointer := "P/R/Echo", outcome := s!"errored {raw}" }],
        some [{ pointer := "P/R/Echo", outcome := s!"value {raw}" }]) := by
  native_decide

/-! The [conversion capture](../../../docs/sources/fc3b-index-default-probes.md#src-fc3d-number-conversion) reads
an index default staged as ` 1`, `1 ` or tab and `1`, and a typed control, with both `FieldValueAsNumber(K) == 1` and
`== 2`. A padded default fails the conversion, so both comparisons' rules fire as runtime failures; reading it as 1
would fire `== 1` alone. -/
private def conversions : List Capture := [
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-number-conversion-2026-12-07/NumLead.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-number-conversion-2026-12-07/request-NumLead.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-number-conversion-2026-12-07/artifact-NumLead.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-number-conversion-2026-12-07/NumTrail.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-number-conversion-2026-12-07/request-NumTrail.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-number-conversion-2026-12-07/artifact-NumTrail.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-number-conversion-2026-12-07/NumTab.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-number-conversion-2026-12-07/request-NumTab.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-number-conversion-2026-12-07/artifact-NumTab.json" },
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-number-conversion-2026-12-07/NumTyped.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-number-conversion-2026-12-07/request-NumTyped.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-number-conversion-2026-12-07/artifact-NumTyped.json" }]

/-- Lean's full-validation codes agree with the Kernel's on every row of the conversion capture. -/
example : conversions.all fun c => (codeRows c).any (·.all fun (_, kernel, lean) => kernel == lean) := by
  native_decide

private def classified : List (String × String) := [
  ("UBlank", include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/UBlank.json"),
  ("UBreak", include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/UBreak.json"),
  ("UBreakCR", include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/UBreakCR.json"),
  ("UBreakOnly", include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/UBreakOnly.json"),
  ("UBreakT", include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/UBreakT.json"),
  ("UCase", include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/UCase.json"),
  ("UNum", include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/UNum.json"),
  ("UPadB", include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/UPadB.json"),
  ("UPadL", include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/UPadL.json"),
  ("UPadR", include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/UPadR.json"),
  ("UTab", include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/UTab.json"),
  ("UUndecl", include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/UUndecl.json")]

/-- The 31.3.1 model check's codes per classified model, a codeless diagnostic as `none`. -/
private def kernelCodes : Option (List (String × List (Option String))) := do
  let checks ← ((Json.parse (include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/model-check.json")).toOption >>=
    (·.getObjValAs? (Array Json) "checks" |>.toOption))
  let all ← checks.toList.mapM fun check => do
    let model ← (check.getObjValAs? String "model").toOption
    let codes ← (check.getObjValAs? (Array Json) "codes").toOption
    pure ((model.dropEnd 5).toString, codes.toList.map (·.getStr?.toOption))
  pure (all.filter fun (name, _) => classified.any (·.1 == name))

/-- Lean's declaration labels per classified model, a codeless class as `none`. -/
private def leanCodes : Option (List (String × List (Option String))) :=
  classified.mapM fun (name, text) => do
    let json ← (Json.parse text).toOption
    let labels ← (fieldTypeDeclarationNotifications json fun _ => .compiled fun _ => true).toOption
    pure (name, labels.map fun (label, _) => if label.startsWith "codeless:" then none else some label)

/-- Every classified model has the model check's codes, in multiplicity. -/
example : (do
    let kernel ← kernelCodes
    let lean ← leanCodes
    pure (kernel.length, (kernel.zip lean).all fun ((k, kc), (l, lc)) => k == l && kc == lc)) =
    some (12, true) := by
  native_decide

/-! Two forcing controls make the default's reading decide a contradiction in a non-repeatable `N` whose `V` is
required (`VFill`). `FPadU`'s index of `A` and `B` defaults to ` A`, beside `NotA`, `NotB` and `NotOther`, a filled key
that is neither; `FNumU`'s of `1` and `2` defaults to ` 1`, beside `NotOne`, `NotTwo` and `IsOne`,
`FieldValueAsNumber(K) == 1`. Each rejects every row; each removal of a member, the index included, accepts the
row named for it. `NotOne` is no member: a typed `1` fires `IsOne` too, so its removal still rejects every row.
`FBreakU`, from the line-break capture, is `FPadU` with the default `A\n`, and its removals answer as `FPadU`'s do. -/

private def controls : List (String × Capture) := [
  ("FPadU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/FPadU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/request-FPadU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/artifact-FPadU.json" }),
  ("FPadU-without-NotA",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/FPadU-without-NotA.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/request-FPadU-without-NotA.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/artifact-FPadU-without-NotA.json" }),
  ("FPadU-without-NotB",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/FPadU-without-NotB.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/request-FPadU-without-NotB.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/artifact-FPadU-without-NotB.json" }),
  ("FPadU-without-NotOther",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/FPadU-without-NotOther.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/request-FPadU-without-NotOther.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/artifact-FPadU-without-NotOther.json" }),
  ("FPadU-without-VFill",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/FPadU-without-VFill.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/request-FPadU-without-VFill.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/artifact-FPadU-without-VFill.json" }),
  ("FPadU-without-Index",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/FPadU-without-Index.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/request-FPadU-without-Index.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/artifact-FPadU-without-Index.json" }),
  ("FNumU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/FNumU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/request-FNumU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/artifact-FNumU.json" }),
  ("FNumU-without-NotOne",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/FNumU-without-NotOne.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/request-FNumU-without-NotOne.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/artifact-FNumU-without-NotOne.json" }),
  ("FNumU-without-NotTwo",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/FNumU-without-NotTwo.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/request-FNumU-without-NotTwo.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/artifact-FNumU-without-NotTwo.json" }),
  ("FNumU-without-IsOne",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/FNumU-without-IsOne.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/request-FNumU-without-IsOne.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/artifact-FNumU-without-IsOne.json" }),
  ("FNumU-without-VFill",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/FNumU-without-VFill.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/request-FNumU-without-VFill.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/artifact-FNumU-without-VFill.json" }),
  ("FNumU-without-Index",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/FNumU-without-Index.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/request-FNumU-without-Index.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/artifact-FNumU-without-Index.json" }),
  ("FBreakU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-line-break-default-2026-12-07/FBreakU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-line-break-default-2026-12-07/request-FBreakU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-line-break-default-2026-12-07/artifact-FBreakU.json" }),
  ("FBreakU-without-NotA",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-line-break-default-2026-12-07/FBreakU-without-NotA.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-line-break-default-2026-12-07/request-FBreakU-without-NotA.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-line-break-default-2026-12-07/artifact-FBreakU-without-NotA.json" }),
  ("FBreakU-without-NotB",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-line-break-default-2026-12-07/FBreakU-without-NotB.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-line-break-default-2026-12-07/request-FBreakU-without-NotB.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-line-break-default-2026-12-07/artifact-FBreakU-without-NotB.json" }),
  ("FBreakU-without-NotOther",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-line-break-default-2026-12-07/FBreakU-without-NotOther.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-line-break-default-2026-12-07/request-FBreakU-without-NotOther.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-line-break-default-2026-12-07/artifact-FBreakU-without-NotOther.json" }),
  ("FBreakU-without-VFill",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-line-break-default-2026-12-07/FBreakU-without-VFill.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-line-break-default-2026-12-07/request-FBreakU-without-VFill.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-line-break-default-2026-12-07/artifact-FBreakU-without-VFill.json" }),
  ("FBreakU-without-Index",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-line-break-default-2026-12-07/FBreakU-without-Index.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-line-break-default-2026-12-07/request-FBreakU-without-Index.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3d-line-break-default-2026-12-07/artifact-FBreakU-without-Index.json" })]

private def rejectsAll (name : String) : Bool :=
  ((controls.lookup name).bind codeRows).any (·.all fun entry => !entry.2.1.isEmpty)

private def acceptsRow (name row : String) : Bool :=
  ((controls.lookup name).bind codeRows).any (·.any fun entry => entry.1 == row && entry.2.1.isEmpty)

/-- Lean's codes equal the Kernel's on every control row. -/
example : controls.all fun (_, c) => (codeRows c).any (·.all fun (_, kernel, lean) => kernel == lean) := by
  native_decide

/-- Each control rejects every row, each member's removal accepts that member's row, and `NotOne`'s removal
accepts none. -/
example : rejectsAll "FPadU" && rejectsAll "FBreakU" && rejectsAll "FNumU" && rejectsAll "FNumU-without-NotOne" &&
    ["FPadU", "FBreakU"].all (fun c => ["NotA", "NotB", "NotOther", "VFill", "Index"].all
      fun m => acceptsRow s!"{c}-without-{m}" s!"for{m}") &&
    ["NotTwo", "IsOne", "VFill", "Index"].all (fun m => acceptsRow s!"FNumU-without-{m}" s!"for{m}") := by
  native_decide

/-- Full validation agrees with `sampleAcceptance` on every control row. -/
example : controls.all fun (_, c) => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

end A12Kernel.Dm.IndexDefaultReaderLocks
