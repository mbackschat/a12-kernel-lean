module

public import A12Kernel.Reference.Dm.PartialMessageCapture
public meta import A12Kernel.Reference.Dm.PartialMessageCapture

@[expose] public section

/-! # Custom conditions and a custom field type under a partial call against kernel 31.3.1

The [partial custom controls](../../../evidence/kernel-31.3.1/captures/fc10b-partial-custom-2026-11-25/MANIFEST.sha256) declare the host's callbacks in each request and run
`validateFull` and `validatePart` with one relevant set per row
([checkpoint](../../../docs/sources/fc10b-partial-probes.md#src-fc10b-partial-custom)):

| Control | Mechanism | Silent under the partial call |
|---|---|---|
| UCond | `Always`, `Never` and `WhenW`, answering whether `W` is filled, beside `FieldFilled(V)` on `V` | `W` alone, where the error field is not covered; `WhenW` answers from `W` with only `V` covered |
| URows | `When2`, answering whether row 2's `V` is filled, on each row of a repeatable `R` | only the one-row document, `When2` answering false; each named row of two fires, its callback reading row 2 |
| UType | a String type `Code` of pattern `[A-Z]+` on `S`, and `FieldFilled(V) And FieldNotFilled(S)` on `V` | the rejection outside the call's cells, and the rule where `S` is uncovered; no row covers an empty `S` |
-/

namespace A12Kernel.Dm.PartialCustomControlLocks

open CaptureCodes PartialMessageCapture

private def controls : List (String × Capture) := [
  ("UCond",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-custom-2026-11-25/UCond.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-custom-2026-11-25/request-UCond.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-custom-2026-11-25/artifact-UCond.json" }),
  ("URows",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-custom-2026-11-25/URows.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-custom-2026-11-25/request-URows.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-custom-2026-11-25/artifact-URows.json" }),
  ("UType",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-custom-2026-11-25/UType.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-custom-2026-11-25/request-UType.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-custom-2026-11-25/artifact-UType.json" })]

/-- Lean's partial acceptance agrees with the Kernel's on every row, and full validation's too; in `UType` it
also places the type's rejection, the one formal finding, on exactly the rows covering `S`. -/
example : controls.map (fun (name, c) => (name, acceptedPartial c.model c.request c.artifact)) = [
    ("UCond", some ["W"]), ("URows", some ["one-all"]),
    ("UType", some ["bad-V", "good-V", "empty-V"])] ∧
    controls.all (fun (_, c) => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome) := by
  native_decide

/-- Every row's rule messages agree by code, error pointer and type, and some row of `UCond` and of `URows` fires
one; `UType`'s rule fires on no captured partial row, only under full validation on `empty-V`. -/
example : controls.all (fun (_, c) => (partialMessages c.model c.request c.artifact).any
      (·.all fun (_, lean, kernel) => lean == kernel)) &&
    ["UCond", "URows"].all fun name => ((controls.lookup name).bind fun c =>
      partialMessages c.model c.request c.artifact).any (·.any fun (_, _, kernel) => !kernel.isEmpty) := by
  native_decide

/-! The [custom forcing controls](../../../evidence/kernel-31.3.1/captures/fc10b-custom-forcing-2026-11-30/MANIFEST.sha256) require `V` filled beside a rule on `V` holding
a custom condition: `PUAlways`'s answers true, so a set covering `V` rejects every document; `PUWhenW`'s answers
whether `W` is filled, read whether covered or not, beside `ReqW` requiring `W`, so `V` alone accepts only a
document without `W` ([checkpoint](../../../docs/sources/fc10b-partial-probes.md#src-fc10b-custom-forcing)). -/

private def customForcing : List (String × Capture) := [
  ("PUAlways",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-custom-forcing-2026-11-30/PUAlways.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-custom-forcing-2026-11-30/request-PUAlways.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-custom-forcing-2026-11-30/artifact-PUAlways.json" }),
  ("PUWhenW",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-custom-forcing-2026-11-30/PUWhenW.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-custom-forcing-2026-11-30/request-PUWhenW.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-custom-forcing-2026-11-30/artifact-PUWhenW.json" })]

/-- Lean's partial acceptance agrees with the Kernel's on every forcing row, and exactly these rows pass. -/
example : customForcing.map (fun (name, c) => (name, acceptedPartial c.model c.request c.artifact)) = [
    ("PUAlways", ["none-w", "v-w", "vw-w", "w-w"]),
    ("PUWhenW", ["v-v", "vw-w", "w-w"])].map
    (fun (name, rows) => (name, some rows)) := by
  native_decide

end A12Kernel.Dm.PartialCustomControlLocks
