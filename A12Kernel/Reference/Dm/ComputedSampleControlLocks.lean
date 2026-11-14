module

public import A12Kernel.Reference.Dm.SampleAcceptanceCapture
public meta import A12Kernel.Reference.Dm.SampleAcceptanceCapture

@[expose] public section

/-! # Accepted samples of models with computations (FC1) against retained Kernel rows

Full validation runs no computation: each computation acts there as the rule it generates
([spec/09 §6](../../../spec/09-computations.md#6-the-implicit-validation-rule-precisely)), which fires
when its computed field is filled and some alternative whose precondition holds disagrees with the stored
value. A computed field is therefore an ordinary cell of a sample, left unfilled or holding a value every
holding alternative agrees with; [`sampleAcceptance`](SampleAcceptance.lean) runs the generated rules
beside the authored ones.

The [capture](../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/MANIFEST.sha256)
holds five models, each over every cell class of its fields, the root missing included:

| Model | Computation | Rules besides | Accepted |
|---|---|---|---|
| `CUnsat` | `T` = `[A] + 1`, `A` 0 to 9 | `T` filled, `A` at most 3, `T` at least 5 | none: an account ignoring the generated rule accepts `A` 0 with `T` 5 |
| `COverlap` | `U` = 1 under `[A] > 0`, 2 under `[A] > 4` | `U` filled, `A` at least 5 | none: computation's first-selected account accepts `U` 1 |
| `CBand` | `V` = `[A]` within `DiffersWithToleranceRange1` | `V` filled, `V` = `A` + 1 | `V` = `A` + 1 for every `A`, an unfilled `A` reading 0 |
| `CFirst` | `W` = `FirstFilledValue(S1, S2)`, Strings | `W` filled, `S2` filled, `W` = `"b"` | where the first filled of `S1`, `S2` is `"b"` |
| `CRows` | `Y` = `[X] * 2` in the repeatable `Rows` of 2 | per row `Y` filled once `X` is, `Y` ≠ 4 | per row `Y` = 2`X`, `X` ≠ 2, or `X` and `Y` unfilled, no row included |

`CUnsat`'s four single-removal models, each without one of `TComp`, `TFilled`, `ASmall` and `TLarge`,
each accept a document, so the four form an irreducible contradiction explanation with the computation
among them: an explanation drawn from authored rules alone cannot remove its generated rule. So do
`COverlap`'s three, without `UComp`, `UFilled` and `ALarge`. Every row
agrees with the Kernel on both relations, both strategies agreeing, and each model's answer is
then judged by Lean alone over the listed documents. -/

namespace A12Kernel.Dm.ComputedSampleControlLocks

open SampleAcceptanceCapture

/-- Whether some listed document is accepted message-free, every row agreeing with the Kernel; `none` when a
row disagrees or is undecided. -/
private def accepts (modelText requestText artifactText : String) : Option Bool :=
  (agreed modelText requestText artifactText).map (·.any (·.1))

private def capture (file : String) : String := match file with
  | "CUnsat-noTComp" => include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/CUnsat-noTComp.json"
  | "CUnsat-noTFilled" => include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/CUnsat-noTFilled.json"
  | "CUnsat-noASmall" => include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/CUnsat-noASmall.json"
  | "CUnsat-noTLarge" => include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/CUnsat-noTLarge.json"
  | "COverlap-noUComp" => include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/COverlap-noUComp.json"
  | "COverlap-noUFilled" => include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/COverlap-noUFilled.json"
  | "COverlap-noALarge" => include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/COverlap-noALarge.json"
  | "request-CUnsat-noTComp" => include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/request-CUnsat-noTComp.json"
  | "request-CUnsat-noTFilled" => include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/request-CUnsat-noTFilled.json"
  | "request-CUnsat-noASmall" => include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/request-CUnsat-noASmall.json"
  | "request-CUnsat-noTLarge" => include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/request-CUnsat-noTLarge.json"
  | "request-COverlap-noUComp" => include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/request-COverlap-noUComp.json"
  | "request-COverlap-noUFilled" => include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/request-COverlap-noUFilled.json"
  | "request-COverlap-noALarge" => include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/request-COverlap-noALarge.json"
  | "artifact-CUnsat-noTComp" => include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/artifact-CUnsat-noTComp.json"
  | "artifact-CUnsat-noTFilled" => include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/artifact-CUnsat-noTFilled.json"
  | "artifact-CUnsat-noASmall" => include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/artifact-CUnsat-noASmall.json"
  | "artifact-CUnsat-noTLarge" => include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/artifact-CUnsat-noTLarge.json"
  | "artifact-COverlap-noUComp" => include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/artifact-COverlap-noUComp.json"
  | "artifact-COverlap-noUFilled" => include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/artifact-COverlap-noUFilled.json"
  | _ => include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/artifact-COverlap-noALarge.json"

/-- Whether the removal model `name` accepts some listed document, every row agreeing with the Kernel. -/
private def removalAccepts (name : String) : Option Bool :=
  accepts (capture name) (capture s!"request-{name}") (capture s!"artifact-{name}")

example : accepts
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/CUnsat.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/request-CUnsat.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/artifact-CUnsat.json") =
    some false := by native_decide

example : accepts
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/COverlap.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/request-COverlap.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/artifact-COverlap.json") =
    some false := by native_decide

example : accepts
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/CBand.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/request-CBand.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/artifact-CBand.json") =
    some true := by native_decide

example : accepts
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/CFirst.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/request-CFirst.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/artifact-CFirst.json") =
    some true := by native_decide

example : accepts
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/CRows.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/request-CRows.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/artifact-CRows.json") =
    some true := by native_decide

/-- Each single removal from `CUnsat` and from `COverlap` admits a document, over the same listed documents. -/
example : ["CUnsat-noTComp", "CUnsat-noTFilled", "CUnsat-noASmall", "CUnsat-noTLarge", "COverlap-noUComp",
    "COverlap-noUFilled", "COverlap-noALarge"].all (removalAccepts · == some true) = true := by
  native_decide

/-- `CRows`' `Y` is fillable: some accepted listed document fills it in a row, so its per-row generated rule
is met there rather than skipped. -/
example : (do
    let modelText := include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/CRows.json"
    let requestText := include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/request-CRows.json"
    let rows ← agreed modelText requestText
      (include_str "../../../evidence/kernel-31.3.1/captures/fc1-computed-samples-2026-11-13/artifact-CRows.json")
    let documents ← requestDocuments requestText
    pure ((rows.zip documents).any fun ((messageFree, _), document) =>
      messageFree && (document.compress.splitOn "\"Y\"").length > 1)) == some true := by
  native_decide

end A12Kernel.Dm.ComputedSampleControlLocks
