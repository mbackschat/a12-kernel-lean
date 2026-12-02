module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # FC3c's keyed reads in further positions and over further key kinds

The [keyed-kind leaf capture](../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/MANIFEST.sha256) reads a repeatable `R`, indexed by each key kind
`FC3c kinds` covers, in value comparisons, both field-presence polarities and both group-presence polarities, by a
literal key and by a root field key `Q`, and pairs an `MMdd` index with a `ddMM` key and a Time index
with a clock-format Date key, whose spellings coincide.

Each row's Kernel codes are compared with Lean's formal findings, the index preliminary's generated
findings and the authored rules' messages, and its acceptance under both relations with
`sampleAcceptance`'s. Later sections lock the keyed value read under orderings, inside list functions and over further field kinds, and each
control's index removal by its model-check classes. -/

namespace A12Kernel.Dm.IndexKeyedKindLeafLocks

open Lean CaptureCodes

private def captures : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/KLBool.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/request-KLBool.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/artifact-KLBool.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/KLCoDate.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/request-KLCoDate.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/artifact-KLCoDate.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/KLCoKind.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/request-KLCoKind.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/artifact-KLCoKind.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/KLConfirm.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/request-KLConfirm.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/artifact-KLConfirm.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/KLCustom.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/request-KLCustom.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/artifact-KLCustom.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/KLDate.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/request-KLDate.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/artifact-KLDate.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/KLDateDots.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/request-KLDateDots.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/artifact-KLDateDots.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/KLDateTime.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/request-KLDateTime.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/artifact-KLDateTime.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/KLFrag.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/request-KLFrag.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/artifact-KLFrag.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/KLNumLZ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/request-KLNumLZ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/artifact-KLNumLZ.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/KLRange.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/request-KLRange.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/artifact-KLRange.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/KLTime.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/request-KLTime.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/artifact-KLTime.json" } ]

/-- A selected row reads its cells and a row holding only its key is a filled group; a key no row carries, an empty
`Q` and no `R` read as a clean no-match for the reads they key, so `VNe` and those negations fire there; `KLNumLZ`'s
`"007"` and `07` select the row stored `7`; a stored custom key its pattern rejects, as `R`'s only row, compromises the
column and silences every keyed read, the sound field key's included (`rejectedKey`); and a
coinciding spelling selects by text, `KLCoDate`'s `0102` at `ddMM` the `MMdd` row `0102` though they name two days. -/
example : captures.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("hit5", ["GF", "GFq", "NNum", "VEq", "VFq"], true), ("hit7", ["GF", "GFq", "NNot", "NNum", "VNe"], true), ("bare", ["GF", "GFq", "NNot", "NNumNot", "VNe"], true), ("none", ["GN", "GNq", "NNot", "NNumNot", "VNe"], true), ("qempty", ["GF", "GNq", "NNum", "VEq"], true), ("miss", ["GN", "GNq", "NNot", "NNumNot", "VNe"], true), ("qmiss", ["GF", "GNq", "NNum", "VEq"], true)],
      [("same-text", ["FFq", "GFq", "VFq"], true), ("same-date", ["GNq"], true)],
      [("same-text", ["FFq", "GFq", "VFq"], true), ("other", ["GNq"], true)],
      [("hit5", ["GF", "GFq", "NNum", "VEq", "VFq"], true), ("hit7", ["GF", "GFq", "NNot", "NNum", "VNe"], true), ("bare", ["GF", "GFq", "NNot", "NNumNot", "VNe"], true), ("none", ["GN", "GNq", "NNot", "NNumNot", "VNe"], true), ("qempty", ["GF", "GNq", "NNum", "VEq"], true)],
      [("hit5", ["GF", "GFq", "NNum", "VEq", "VFq"], true), ("hit7", ["GF", "GFq", "NNot", "NNum", "VNe"], true), ("bare", ["GF", "GFq", "NNot", "NNumNot", "VNe"], true), ("none", ["GN", "GNq", "NNot", "NNumNot", "VNe"], true), ("qempty", ["GF", "GNq", "NNum", "VEq"], true), ("miss", ["GN", "GNq", "NNot", "NNumNot", "VNe"], true), ("qmiss", ["GF", "GNq", "NNum", "VEq"], true), ("rejected", ["customFieldType.pattern", "customFieldType.pattern"], true), ("rejectedKey", ["customFieldType.pattern"], true)],
      [("hit5", ["GF", "GFq", "NNum", "VEq", "VFq"], true), ("hit7", ["GF", "GFq", "NNot", "NNum", "VNe"], true), ("bare", ["GF", "GFq", "NNot", "NNumNot", "VNe"], true), ("none", ["GN", "GNq", "NNot", "NNumNot", "VNe"], true), ("qempty", ["GF", "GNq", "NNum", "VEq"], true), ("miss", ["GN", "GNq", "NNot", "NNumNot", "VNe"], true), ("qmiss", ["GF", "GNq", "NNum", "VEq"], true)],
      [("hit5", ["GF", "GFq", "NNum", "VEq", "VFq"], true), ("hit7", ["GF", "GFq", "NNot", "NNum", "VNe"], true), ("bare", ["GF", "GFq", "NNot", "NNumNot", "VNe"], true), ("none", ["GN", "GNq", "NNot", "NNumNot", "VNe"], true), ("qempty", ["GF", "GNq", "NNum", "VEq"], true), ("miss", ["GN", "GNq", "NNot", "NNumNot", "VNe"], true), ("qmiss", ["GF", "GNq", "NNum", "VEq"], true)],
      [("hit5", ["GF", "GFq", "NNum", "VEq", "VFq"], true), ("hit7", ["GF", "GFq", "NNot", "NNum", "VNe"], true), ("bare", ["GF", "GFq", "NNot", "NNumNot", "VNe"], true), ("none", ["GN", "GNq", "NNot", "NNumNot", "VNe"], true), ("qempty", ["GF", "GNq", "NNum", "VEq"], true), ("miss", ["GN", "GNq", "NNot", "NNumNot", "VNe"], true), ("qmiss", ["GF", "GNq", "NNum", "VEq"], true)],
      [("hit5", ["GF", "GFq", "NNum", "VEq", "VFq"], true), ("hit7", ["GF", "GFq", "NNot", "NNum", "VNe"], true), ("bare", ["GF", "GFq", "NNot", "NNumNot", "VNe"], true), ("none", ["GN", "GNq", "NNot", "NNumNot", "VNe"], true), ("qempty", ["GF", "GNq", "NNum", "VEq"], true), ("miss", ["GN", "GNq", "NNot", "NNumNot", "VNe"], true), ("qmiss", ["GF", "GNq", "NNum", "VEq"], true)],
      [("hit5", ["GF", "GFq", "NNum", "VEq", "VFq"], true), ("hit7", ["GF", "GFq", "NNot", "NNum", "VNe"], true), ("bare", ["GF", "GFq", "NNot", "NNumNot", "VNe"], true), ("none", ["GN", "GNq", "NNot", "NNumNot", "VNe"], true), ("qempty", ["GF", "GNq", "NNum", "VEq"], true), ("miss", ["GN", "GNq", "NNot", "NNumNot", "VNe"], true), ("qmiss", ["GF", "GNq", "NNum", "VEq"], true)],
      [("hit5", ["GF", "GFq", "NNum", "VEq", "VFq"], true), ("hit7", ["GF", "GFq", "NNot", "NNum", "VNe"], true), ("bare", ["GF", "GFq", "NNot", "NNumNot", "VNe"], true), ("none", ["GN", "GNq", "NNot", "NNumNot", "VNe"], true), ("qempty", ["GF", "GNq", "NNum", "VEq"], true), ("miss", ["GN", "GNq", "NNot", "NNumNot", "VNe"], true), ("qmiss", ["GF", "GNq", "NNum", "VEq"], true)],
      [("hit5", ["GF", "GFq", "NNum", "VEq", "VFq"], true), ("hit7", ["GF", "GFq", "NNot", "NNum", "VNe"], true), ("bare", ["GF", "GFq", "NNot", "NNumNot", "VNe"], true), ("none", ["GN", "GNq", "NNot", "NNumNot", "VNe"], true), ("qempty", ["GF", "GNq", "NNum", "VEq"], true), ("miss", ["GN", "GNq", "NNot", "NNumNot", "VNe"], true), ("qmiss", ["GF", "GNq", "NNum", "VEq"], true)]] := by
  native_decide

example : captures.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

private def converse : Capture :=
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-coinciding-2026-11-20/KLCoDateRev.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-coinciding-2026-11-20/request-KLCoDateRev.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-coinciding-2026-11-20/artifact-KLCoDateRev.json" }

/-- The [converse capture](../../../evidence/kernel-31.3.1/captures/fc3c-keyed-coinciding-2026-11-20/MANIFEST.sha256) swaps `KLCoDate`'s formats: over a `ddMM` index an `MMdd` key `0102`,
the second of January, selects the row `0102`, the first of February, and the same day spelled `0201` selects nothing. -/
example : (codeRows converse).map (·.map fun (n, k, l) => (n, k, k == l)) =
    some [("same-text", ["FFq", "GFq", "VFq"], true), ("same-date", ["GNq"], true)] := by
  native_decide

example : (SampleAcceptanceCapture.agreed converse.model converse.request converse.artifact).isSome := by
  native_decide

/-! ## Ordering comparisons over a keyed value

The [orderings capture](../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/MANIFEST.sha256) reads `[/P/R/N For "a"]` of a String-keyed repeatable `R` below a
non-repeatable root `P` under `>`, `>=`, `<`, `<=` and `>= 0`, reversed as `5 < …`, and by the root field key `Q` against
the root Number `M`, each rule in `P` reporting on a String `Z`. Its controls force each comparison with `PinN`, a `!=`
read of the same cell, beside `C`, `FieldNotFilled` of it, or force a no-match's `0` with `NoR`, the keyed group's
presence, beside `NeedM`; `ZOff` forbids `Z`. Each control comes with one model per removal of a rule and one check-only
model removing the index declaration. -/

private def orderings : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOGt.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOGt.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOGt.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOGe.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOGe.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOGe.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOLt.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOLt.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOLt.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOLe.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOLe.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOLe.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KORev.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KORev.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KORev.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOFld.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOFld.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOFld.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOGe0.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOGe0.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOGe0.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOGeU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOGeU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOGeU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOGeU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOGeU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOGeU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOGeU-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOGeU-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOGeU-without-PinN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOGeU-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOGeU-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOGeU-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOGeU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOGeU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOGeU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOLeU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOLeU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOLeU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOLeU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOLeU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOLeU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOLeU-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOLeU-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOLeU-without-PinN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOLeU-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOLeU-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOLeU-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOLeU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOLeU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOLeU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOGtU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOGtU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOGtU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOGtU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOGtU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOGtU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOGtU-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOGtU-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOGtU-without-PinN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOGtU-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOGtU-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOGtU-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOGtU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOGtU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOGtU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOLtU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOLtU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOLtU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOLtU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOLtU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOLtU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOLtU-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOLtU-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOLtU-without-PinN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOLtU-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOLtU-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOLtU-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOLtU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOLtU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOLtU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KORevU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KORevU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KORevU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KORevU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KORevU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KORevU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KORevU-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KORevU-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KORevU-without-PinN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KORevU-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KORevU-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KORevU-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KORevU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KORevU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KORevU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOZeroU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOZeroU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOZeroU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOZeroU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOZeroU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOZeroU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOZeroU-without-NoR.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOZeroU-without-NoR.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOZeroU-without-NoR.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOZeroU-without-NeedM.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOZeroU-without-NeedM.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOZeroU-without-NeedM.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOZeroU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOZeroU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOZeroU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOFldU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOFldU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOFldU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOFldU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOFldU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOFldU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOFldU-without-PinQ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOFldU-without-PinQ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOFldU-without-PinQ.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOFldU-without-PinM.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOFldU-without-PinM.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOFldU-without-PinM.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOFldU-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOFldU-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOFldU-without-PinN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOFldU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/request-KOFldU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/artifact-KOFldU-without-ZOff.json" } ]

/-- A selected cell compares by its value and an empty one, a key no row carries, an empty `Q` and an absent `R` as the
fillable `0`, so `< 5`, `<= 5` and `>= 0` fire there, while a duplicated key draws only its `uniqueIndex` findings and
a value comparison stays silent in a `P` holding nothing; each control rejects every row, and each removal accepts
exactly the row only that rule rejects. -/
example : orderings.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("empty", [], true), ("a7", ["J"], true), ("a5", [], true), ("a3", [], true), ("a0", [], true), ("aNeg", [], true), ("aEmpty", [], true), ("noMatch", [], true), ("noGroup", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("qEmpty", ["J"], true), ("qOther", ["J"], true), ("mEmpty", ["J"], true), ("m9", ["J"], true)],
      [("empty", [], true), ("a7", ["J"], true), ("a5", ["J"], true), ("a3", [], true), ("a0", [], true), ("aNeg", [], true), ("aEmpty", [], true), ("noMatch", [], true), ("noGroup", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("qEmpty", ["J"], true), ("qOther", ["J"], true), ("mEmpty", ["J"], true), ("m9", ["J"], true)],
      [("empty", [], true), ("a7", [], true), ("a5", [], true), ("a3", ["J"], true), ("a0", ["J"], true), ("aNeg", ["J"], true), ("aEmpty", ["J"], true), ("noMatch", ["J"], true), ("noGroup", ["J"], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("qEmpty", [], true), ("qOther", [], true), ("mEmpty", [], true), ("m9", [], true)],
      [("empty", [], true), ("a7", [], true), ("a5", ["J"], true), ("a3", ["J"], true), ("a0", ["J"], true), ("aNeg", ["J"], true), ("aEmpty", ["J"], true), ("noMatch", ["J"], true), ("noGroup", ["J"], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("qEmpty", [], true), ("qOther", [], true), ("mEmpty", [], true), ("m9", [], true)],
      [("empty", [], true), ("a7", ["J"], true), ("a5", [], true), ("a3", [], true), ("a0", [], true), ("aNeg", [], true), ("aEmpty", [], true), ("noMatch", [], true), ("noGroup", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("qEmpty", ["J"], true), ("qOther", ["J"], true), ("mEmpty", ["J"], true), ("m9", ["J"], true)],
      [("empty", [], true), ("a7", ["J"], true), ("a5", [], true), ("a3", [], true), ("a0", [], true), ("aNeg", [], true), ("aEmpty", [], true), ("noMatch", [], true), ("noGroup", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("qEmpty", [], true), ("qOther", [], true), ("mEmpty", ["J"], true), ("m9", [], true)],
      [("empty", [], true), ("a7", ["J"], true), ("a5", ["J"], true), ("a3", ["J"], true), ("a0", ["J"], true), ("aNeg", [], true), ("aEmpty", ["J"], true), ("noMatch", ["J"], true), ("noGroup", ["J"], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("qEmpty", ["J"], true), ("qOther", ["J"], true), ("mEmpty", ["J"], true), ("m9", ["J"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", [], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinN", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", [], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", [], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinN", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", [], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", [], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinN", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", [], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", [], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinN", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", [], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", [], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinN", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", [], true)],
      [("empty", ["NeedM"], true), ("forJ", ["J"], true), ("forNoR", ["NoR"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["NeedM"], true), ("forJ", [], true), ("forNoR", ["NoR"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["NeedM"], true), ("forJ", ["J"], true), ("forNoR", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forNoR", ["NoR"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["NeedM"], true), ("forJ", ["J"], true), ("forNoR", ["NoR"], true), ("forZOff", [], true)],
      [("empty", ["PinM", "PinQ"], true), ("forJ", ["J"], true), ("forPinQ", ["PinQ"], true), ("forPinM", ["PinM"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["PinM", "PinQ"], true), ("forJ", [], true), ("forPinQ", ["PinQ"], true), ("forPinM", ["PinM"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["PinM"], true), ("forJ", ["J"], true), ("forPinQ", [], true), ("forPinM", ["PinM"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["PinQ"], true), ("forJ", ["J"], true), ("forPinQ", ["PinQ"], true), ("forPinM", [], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["PinM", "PinQ"], true), ("forJ", ["J"], true), ("forPinQ", ["PinQ"], true), ("forPinM", ["PinM"], true), ("forPinN", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["PinM", "PinQ"], true), ("forJ", ["J"], true), ("forPinQ", ["PinQ"], true), ("forPinM", ["PinM"], true), ("forPinN", ["PinN"], true), ("forZOff", [], true)]] := by
  native_decide

example : orderings.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

private def orderingModelCheck : String := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/model-check.json"

private def orderingCheckOnly : List (String × String) := [
  ("KOGeU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOGeU-without-Idx.json"),
  ("KOLeU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOLeU-without-Idx.json"),
  ("KOGtU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOGtU-without-Idx.json"),
  ("KOLtU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOLtU-without-Idx.json"),
  ("KORevU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KORevU-without-Idx.json"),
  ("KOZeroU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOZeroU-without-Idx.json"),
  ("KOFldU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-orderings-2026-12-02/KOFldU-without-Idx.json")]

/-- The Kernel's model-check classes for the models `keep` names, in the capture's order. -/
private def kernelClasses (modelCheck : String) (keep : String → Bool) : Option (List (String × List String)) := do
  let checks ← ((Json.parse modelCheck).toOption >>= (·.getObjValAs? (Array Json) "checks" |>.toOption))
  let classes ← checks.toList.mapM fun check => do
    let model ← (check.getObjValAs? String "model").toOption
    let codes ← (check.getObjValAs? (Array String) "codes").toOption
    pure ((model.dropEnd 5).toString, codes.toList)
  pure (classes.filter (keep ·.1))

/-- The classes Lean's reader gives a model's rules, in rule order. -/
private def leanClasses (checkOnly : List (String × String)) : Option (List (String × List String)) :=
  checkOnly.mapM fun (name, text) => do
    let dm ← ((parseModelJson text).bind (readModel ·)).toOption
    let language ← Language.ofCode? dm.conditionLanguage
    pure (name, dm.rules.flatMap fun rule => match checkValidationRule dm language rule with
      | .ok _ => []
      | .error refusal => if refusal.kernelClasses.isEmpty then [refusal.detail] else refusal.kernelClasses)

/-- How many check-only models the Kernel lists, and whether Lean gives each the same classes. -/
private def classesAgree (modelCheck : String) (checkOnly : List (String × String)) : Option (Nat × Bool) := do
  let kernel ← kernelClasses modelCheck fun name => checkOnly.any (·.1 == name)
  let lean ← leanClasses checkOnly
  pure (kernel.length, kernel.length == lean.length && (kernel.zip lean).all fun ((k, kc), (l, lc)) => k == l && kc == lc)

/-- Removing the index declaration draws `MVK_NO_INDEX_FIELD` once per rule holding a keyed read. -/
example : classesAgree orderingModelCheck orderingCheckOnly = some (7, true) := by
  native_decide

/-! ## A keyed value inside a list function

The [list-operand capture](../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/MANIFEST.sha256) reads the same `[/P/R/N For "a"]` as an operand of `Sum`,
`FirstFilledValue`, `NumberOfFilledFields`, `MinValue` and `MaxValue` beside the root Number `M`, and of `Sum` by the
root field key `Q`. Its controls force each function with `PinN`, a `!=` read of the cell, or `NoR`, the keyed group's
presence, beside `PinM` or `NeedM` on `M`, `C`, `FieldNotFilled` of the cell, or `PinQ` on the key; `ZOff` forbids `Z`. -/

private def listOperands : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFSum.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFSum.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFSum.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFFfv.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFFfv.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFFfv.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFCnt.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFCnt.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFCnt.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFMin.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFMin.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFMin.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFMax.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFMax.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFMax.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFSumFld.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFSumFld.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFSumFld.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFSumU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFSumU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFSumU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFSumU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFSumU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFSumU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFSumU-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFSumU-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFSumU-without-PinN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFSumU-without-PinM.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFSumU-without-PinM.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFSumU-without-PinM.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFSumU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFSumU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFSumU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFFfvU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFFfvU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFFfvU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFFfvU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFFfvU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFFfvU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFFfvU-without-NoR.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFFfvU-without-NoR.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFFfvU-without-NoR.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFFfvU-without-PinM.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFFfvU-without-PinM.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFFfvU-without-PinM.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFFfvU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFFfvU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFFfvU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFCntU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFCntU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFCntU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFCntU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFCntU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFCntU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFCntU-without-NoR.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFCntU-without-NoR.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFCntU-without-NoR.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFCntU-without-NeedM.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFCntU-without-NeedM.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFCntU-without-NeedM.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFCntU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFCntU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFCntU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFMinU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFMinU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFMinU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFMinU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFMinU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFMinU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFMinU-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFMinU-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFMinU-without-PinN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFMinU-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFMinU-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFMinU-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFMinU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFMinU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFMinU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFMaxU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFMaxU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFMaxU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFMaxU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFMaxU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFMaxU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFMaxU-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFMaxU-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFMaxU-without-PinN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFMaxU-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFMaxU-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFMaxU-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFMaxU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFMaxU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFMaxU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFSumFldU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFSumFldU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFSumFldU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFSumFldU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFSumFldU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFSumFldU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFSumFldU-without-PinQ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFSumFldU-without-PinQ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFSumFldU-without-PinQ.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFSumFldU-without-PinM.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFSumFldU-without-PinM.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFSumFldU-without-PinM.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFSumFldU-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFSumFldU-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFSumFldU-without-PinN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFSumFldU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/request-KFSumFldU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/artifact-KFSumFldU-without-ZOff.json" } ]

/-- The functions skip an empty cell, a key no row carries and an empty `Q` as an absent operand, so `FirstFilledValue`
falls through to `M`, `NumberOfFilledFields` counts only `M`, and `MinValue` over two empty operands folds to `0`; each
control rejects every row, and each removal accepts the rows only that rule rejects. -/
example : listOperands.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("empty", [], true), ("a7m5", ["J"], true), ("a7", ["J"], true), ("a2m5", ["J"], true), ("aEmptyM5", [], true), ("noMatchM5", [], true), ("noGroupM5", [], true), ("onlyQ", [], true), ("dupM5", ["uniqueIndex", "uniqueIndex"], true), ("qEmpty", ["J"], true), ("qOther", ["J"], true), ("a0m0", [], true), ("a3m3", ["J"], true)],
      [("empty", [], true), ("a7m5", [], true), ("a7", [], true), ("a2m5", [], true), ("aEmptyM5", ["J"], true), ("noMatchM5", ["J"], true), ("noGroupM5", ["J"], true), ("onlyQ", [], true), ("dupM5", ["uniqueIndex", "uniqueIndex"], true), ("qEmpty", [], true), ("qOther", [], true), ("a0m0", [], true), ("a3m3", [], true)],
      [("empty", [], true), ("a7m5", [], true), ("a7", ["J"], true), ("a2m5", [], true), ("aEmptyM5", ["J"], true), ("noMatchM5", ["J"], true), ("noGroupM5", ["J"], true), ("onlyQ", [], true), ("dupM5", ["uniqueIndex", "uniqueIndex"], true), ("qEmpty", [], true), ("qOther", [], true), ("a0m0", [], true), ("a3m3", [], true)],
      [("empty", [], true), ("a7m5", [], true), ("a7", [], true), ("a2m5", ["J"], true), ("aEmptyM5", [], true), ("noMatchM5", [], true), ("noGroupM5", [], true), ("onlyQ", ["J"], true), ("dupM5", ["uniqueIndex", "uniqueIndex"], true), ("qEmpty", [], true), ("qOther", [], true), ("a0m0", ["J"], true), ("a3m3", [], true)],
      [("empty", [], true), ("a7m5", ["J"], true), ("a7", ["J"], true), ("a2m5", [], true), ("aEmptyM5", [], true), ("noMatchM5", [], true), ("noGroupM5", [], true), ("onlyQ", [], true), ("dupM5", ["uniqueIndex", "uniqueIndex"], true), ("qEmpty", ["J"], true), ("qOther", ["J"], true), ("a0m0", [], true), ("a3m3", [], true)],
      [("empty", [], true), ("a7m5", ["J"], true), ("a7", ["J"], true), ("a2m5", ["J"], true), ("aEmptyM5", [], true), ("noMatchM5", [], true), ("noGroupM5", [], true), ("onlyQ", [], true), ("dupM5", ["uniqueIndex", "uniqueIndex"], true), ("qEmpty", [], true), ("qOther", [], true), ("a0m0", [], true), ("a3m3", ["J"], true)],
      [("empty", ["PinM"], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forPinM", ["PinM"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["PinM"], true), ("forJ", [], true), ("forPinN", ["PinN"], true), ("forPinM", ["PinM"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["PinM"], true), ("forJ", ["J"], true), ("forPinN", [], true), ("forPinM", ["PinM"], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forPinM", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["PinM"], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forPinM", ["PinM"], true), ("forZOff", [], true)],
      [("empty", ["PinM"], true), ("forJ", ["J"], true), ("forNoR", ["NoR"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["PinM"], true), ("forJ", [], true), ("forNoR", ["NoR"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["PinM"], true), ("forJ", ["J"], true), ("forNoR", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forNoR", ["NoR"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["PinM"], true), ("forJ", ["J"], true), ("forNoR", ["NoR"], true), ("forZOff", [], true)],
      [("empty", ["NeedM"], true), ("forJ", ["J"], true), ("forNoR", ["NoR"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["NeedM"], true), ("forJ", [], true), ("forNoR", ["NoR"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["NeedM"], true), ("forJ", ["J"], true), ("forNoR", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forNoR", ["NoR"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["NeedM"], true), ("forJ", ["J"], true), ("forNoR", ["NoR"], true), ("forZOff", [], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", [], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinN", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", [], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", [], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinN", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", [], true)],
      [("empty", ["PinM", "PinQ"], true), ("forJ", ["J"], true), ("forPinQ", ["PinQ"], true), ("forPinM", ["PinM"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["PinM", "PinQ"], true), ("forJ", [], true), ("forPinQ", ["PinQ"], true), ("forPinM", ["PinM"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["PinM"], true), ("forJ", ["J"], true), ("forPinQ", [], true), ("forPinM", ["PinM"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["PinQ"], true), ("forJ", ["J"], true), ("forPinQ", ["PinQ"], true), ("forPinM", [], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["PinM", "PinQ"], true), ("forJ", ["J"], true), ("forPinQ", ["PinQ"], true), ("forPinM", ["PinM"], true), ("forPinN", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["PinM", "PinQ"], true), ("forJ", ["J"], true), ("forPinQ", ["PinQ"], true), ("forPinM", ["PinM"], true), ("forPinN", ["PinN"], true), ("forZOff", [], true)]] := by
  native_decide

example : listOperands.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

private def listModelCheck : String := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/model-check.json"

private def listCheckOnly : List (String × String) := [
  ("KFSumU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFSumU-without-Idx.json"),
  ("KFFfvU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFFfvU-without-Idx.json"),
  ("KFCntU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFCntU-without-Idx.json"),
  ("KFMinU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFMinU-without-Idx.json"),
  ("KFMaxU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFMaxU-without-Idx.json"),
  ("KFSumFldU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFSumFldU-without-Idx.json"),
  ("KFSum0", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-list-operands-2026-12-02/KFSum0.json")]

/-- Removing the index declaration draws `MVK_NO_INDEX_FIELD` once per keyed rule, and `Sum` over the keyed cell alone
draws its operand-count class `MVK_PARAMSIZE_INVALIDN`. -/
example : classesAgree listModelCheck listCheckOnly = some (7, true) := by
  native_decide

/-! ## A keyed value of further field kinds

The [field-kind capture](../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/MANIFEST.sha256) reads a String `V`, an Enumeration `E`, a Boolean `B` and a Date `D`
of the same String-keyed `R`: `V` under `==` and `!=`, by the literal key and by `Q`, under `Length` and in a value
list, `E` under `==` and `!=`, `B` under `== True`, and `D` under `<` against a literal and `==` against the root Date
`W`. Its controls force each leaf with `Pin…`, a comparison of the same cell, beside `C`, `FieldNotFilled` of it, and
`PinQ` or `PinW` on the root operand; `ZOff` forbids `Z`. -/

private def fieldKinds : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKStrEq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKStrEq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKStrEq.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKStrNe.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKStrNe.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKStrNe.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKEnEq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKEnEq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKEnEq.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKEnNe.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKEnNe.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKEnNe.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKBoEq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKBoEq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKBoEq.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKDaLt.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKDaLt.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKDaLt.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKDaEqW.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKDaEqW.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKDaEqW.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKLen.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKLen.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKLen.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKLen0.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKLen0.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKLen0.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKList.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKList.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKList.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKStrQ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKStrQ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKStrQ.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKStrEqU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKStrEqU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKStrEqU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKStrEqU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKStrEqU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKStrEqU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKStrEqU-without-PinV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKStrEqU-without-PinV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKStrEqU-without-PinV.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKStrEqU-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKStrEqU-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKStrEqU-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKStrEqU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKStrEqU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKStrEqU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKStrNeU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKStrNeU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKStrNeU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKStrNeU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKStrNeU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKStrNeU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKStrNeU-without-PinX.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKStrNeU-without-PinX.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKStrNeU-without-PinX.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKStrNeU-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKStrNeU-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKStrNeU-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKStrNeU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKStrNeU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKStrNeU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKEnEqU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKEnEqU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKEnEqU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKEnEqU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKEnEqU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKEnEqU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKEnEqU-without-PinE.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKEnEqU-without-PinE.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKEnEqU-without-PinE.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKEnEqU-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKEnEqU-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKEnEqU-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKEnEqU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKEnEqU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKEnEqU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKEnNeU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKEnNeU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKEnNeU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKEnNeU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKEnNeU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKEnNeU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKEnNeU-without-PinA.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKEnNeU-without-PinA.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKEnNeU-without-PinA.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKEnNeU-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKEnNeU-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKEnNeU-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKEnNeU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKEnNeU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKEnNeU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKBoEqU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKBoEqU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKBoEqU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKBoEqU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKBoEqU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKBoEqU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKBoEqU-without-PinB.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKBoEqU-without-PinB.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKBoEqU-without-PinB.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKBoEqU-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKBoEqU-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKBoEqU-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKBoEqU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKBoEqU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKBoEqU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKDaLtU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKDaLtU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKDaLtU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKDaLtU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKDaLtU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKDaLtU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKDaLtU-without-PinD.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKDaLtU-without-PinD.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKDaLtU-without-PinD.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKDaLtU-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKDaLtU-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKDaLtU-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKDaLtU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKDaLtU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKDaLtU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKDaEqWU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKDaEqWU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKDaEqWU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKDaEqWU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKDaEqWU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKDaEqWU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKDaEqWU-without-PinW.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKDaEqWU-without-PinW.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKDaEqWU-without-PinW.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKDaEqWU-without-PinD.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKDaEqWU-without-PinD.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKDaEqWU-without-PinD.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKDaEqWU-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKDaEqWU-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKDaEqWU-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKDaEqWU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKDaEqWU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKDaEqWU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKLenU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKLenU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKLenU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKLenU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKLenU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKLenU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKLenU-without-PinV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKLenU-without-PinV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKLenU-without-PinV.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKLenU-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKLenU-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKLenU-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKLenU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKLenU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKLenU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKListU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKListU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKListU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKListU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKListU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKListU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKListU-without-PinV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKListU-without-PinV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKListU-without-PinV.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKListU-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKListU-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKListU-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKListU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKListU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKListU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKStrQU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKStrQU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKStrQU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKStrQU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKStrQU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKStrQU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKStrQU-without-PinQ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKStrQU-without-PinQ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKStrQU-without-PinQ.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKStrQU-without-PinV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKStrQU-without-PinV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKStrQU-without-PinV.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKStrQU-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKStrQU-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKStrQU-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKStrQU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/request-KKStrQU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/artifact-KKStrQU-without-ZOff.json" } ]

/-- An empty cell, a key no row carries, an empty `Q` and an absent `R` are not given, so no comparison of these kinds
fires on them, `!=` included, while their `Length` reads `0`; each control rejects every row, and each removal accepts
exactly the row only that rule rejects. -/
example : fieldKinds.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("empty", [], true), ("full", ["J"], true), ("other", [], true), ("aEmpty", [], true), ("noMatch", [], true), ("noGroup", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("qEmpty", ["J"], true), ("qOther", ["J"], true), ("wEmpty", ["J"], true), ("wOther", ["J"], true)],
      [("empty", [], true), ("full", [], true), ("other", ["J"], true), ("aEmpty", [], true), ("noMatch", [], true), ("noGroup", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("qEmpty", [], true), ("qOther", [], true), ("wEmpty", [], true), ("wOther", [], true)],
      [("empty", [], true), ("full", ["J"], true), ("other", [], true), ("aEmpty", [], true), ("noMatch", [], true), ("noGroup", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("qEmpty", ["J"], true), ("qOther", ["J"], true), ("wEmpty", ["J"], true), ("wOther", ["J"], true)],
      [("empty", [], true), ("full", [], true), ("other", ["J"], true), ("aEmpty", [], true), ("noMatch", [], true), ("noGroup", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("qEmpty", [], true), ("qOther", [], true), ("wEmpty", [], true), ("wOther", [], true)],
      [("empty", [], true), ("full", ["J"], true), ("other", [], true), ("aEmpty", [], true), ("noMatch", [], true), ("noGroup", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("qEmpty", ["J"], true), ("qOther", ["J"], true), ("wEmpty", ["J"], true), ("wOther", ["J"], true)],
      [("empty", [], true), ("full", ["J"], true), ("other", [], true), ("aEmpty", [], true), ("noMatch", [], true), ("noGroup", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("qEmpty", ["J"], true), ("qOther", ["J"], true), ("wEmpty", ["J"], true), ("wOther", ["J"], true)],
      [("empty", [], true), ("full", ["J"], true), ("other", [], true), ("aEmpty", [], true), ("noMatch", [], true), ("noGroup", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("qEmpty", ["J"], true), ("qOther", ["J"], true), ("wEmpty", [], true), ("wOther", [], true)],
      [("empty", [], true), ("full", [], true), ("other", ["J"], true), ("aEmpty", [], true), ("noMatch", [], true), ("noGroup", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("qEmpty", [], true), ("qOther", [], true), ("wEmpty", [], true), ("wOther", [], true)],
      [("empty", [], true), ("full", [], true), ("other", [], true), ("aEmpty", ["J"], true), ("noMatch", ["J"], true), ("noGroup", ["J"], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("qEmpty", [], true), ("qOther", [], true), ("wEmpty", [], true), ("wOther", [], true)],
      [("empty", [], true), ("full", ["J"], true), ("other", [], true), ("aEmpty", [], true), ("noMatch", [], true), ("noGroup", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("qEmpty", ["J"], true), ("qOther", ["J"], true), ("wEmpty", ["J"], true), ("wOther", ["J"], true)],
      [("empty", [], true), ("full", ["J"], true), ("other", [], true), ("aEmpty", [], true), ("noMatch", [], true), ("noGroup", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("qEmpty", [], true), ("qOther", [], true), ("wEmpty", ["J"], true), ("wOther", ["J"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinV", ["PinV"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", [], true), ("forPinV", ["PinV"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinV", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forPinV", ["PinV"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinV", ["PinV"], true), ("forZOff", [], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinX", ["PinX"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", [], true), ("forPinX", ["PinX"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinX", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forPinX", ["PinX"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinX", ["PinX"], true), ("forZOff", [], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinE", ["PinE"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", [], true), ("forPinE", ["PinE"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinE", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forPinE", ["PinE"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinE", ["PinE"], true), ("forZOff", [], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinA", ["PinA"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", [], true), ("forPinA", ["PinA"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinA", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forPinA", ["PinA"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinA", ["PinA"], true), ("forZOff", [], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinB", ["PinB"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", [], true), ("forPinB", ["PinB"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinB", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forPinB", ["PinB"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinB", ["PinB"], true), ("forZOff", [], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinD", ["PinD"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", [], true), ("forPinD", ["PinD"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinD", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forPinD", ["PinD"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinD", ["PinD"], true), ("forZOff", [], true)],
      [("empty", ["C", "PinW"], true), ("forJ", ["J"], true), ("forPinW", ["PinW"], true), ("forPinD", ["PinD"], true), ("forC", ["C"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C", "PinW"], true), ("forJ", [], true), ("forPinW", ["PinW"], true), ("forPinD", ["PinD"], true), ("forC", ["C"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinW", [], true), ("forPinD", ["PinD"], true), ("forC", ["C"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C", "PinW"], true), ("forJ", ["J"], true), ("forPinW", ["PinW"], true), ("forPinD", [], true), ("forC", ["C"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["PinW"], true), ("forJ", ["J"], true), ("forPinW", ["PinW"], true), ("forPinD", ["PinD"], true), ("forC", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C", "PinW"], true), ("forJ", ["J"], true), ("forPinW", ["PinW"], true), ("forPinD", ["PinD"], true), ("forC", ["C"], true), ("forZOff", [], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinV", ["PinV"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", [], true), ("forPinV", ["PinV"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinV", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forPinV", ["PinV"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinV", ["PinV"], true), ("forZOff", [], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinV", ["PinV"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", [], true), ("forPinV", ["PinV"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinV", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forPinV", ["PinV"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinV", ["PinV"], true), ("forZOff", [], true)],
      [("empty", ["C", "PinQ"], true), ("forJ", ["J"], true), ("forPinQ", ["PinQ"], true), ("forPinV", ["PinV"], true), ("forC", ["C"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C", "PinQ"], true), ("forJ", [], true), ("forPinQ", ["PinQ"], true), ("forPinV", ["PinV"], true), ("forC", ["C"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forPinQ", [], true), ("forPinV", ["PinV"], true), ("forC", ["C"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C", "PinQ"], true), ("forJ", ["J"], true), ("forPinQ", ["PinQ"], true), ("forPinV", [], true), ("forC", ["C"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["PinQ"], true), ("forJ", ["J"], true), ("forPinQ", ["PinQ"], true), ("forPinV", ["PinV"], true), ("forC", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C", "PinQ"], true), ("forJ", ["J"], true), ("forPinQ", ["PinQ"], true), ("forPinV", ["PinV"], true), ("forC", ["C"], true), ("forZOff", [], true)]] := by
  native_decide

example : fieldKinds.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

private def kindModelCheck : String := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/model-check.json"

private def kindCheckOnly : List (String × String) := [
  ("KKStrEqU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKStrEqU-without-Idx.json"),
  ("KKStrNeU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKStrNeU-without-Idx.json"),
  ("KKEnEqU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKEnEqU-without-Idx.json"),
  ("KKEnNeU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKEnNeU-without-Idx.json"),
  ("KKBoEqU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKBoEqU-without-Idx.json"),
  ("KKDaLtU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKDaLtU-without-Idx.json"),
  ("KKDaEqWU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKDaEqWU-without-Idx.json"),
  ("KKLenU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKLenU-without-Idx.json"),
  ("KKListU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKListU-without-Idx.json"),
  ("KKStrQU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-field-kinds-2026-12-02/KKStrQU-without-Idx.json")]

example : classesAgree kindModelCheck kindCheckOnly = some (10, true) := by
  native_decide

end A12Kernel.Dm.IndexKeyedKindLeafLocks
