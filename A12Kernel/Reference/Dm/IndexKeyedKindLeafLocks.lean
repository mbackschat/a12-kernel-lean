module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # FC3c's keyed value comparisons and group presences over further key kinds

The [keyed-kind leaf capture](../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/MANIFEST.sha256) reads a repeatable `R`, indexed by each key kind
`FC3c kinds` covers, in value comparisons, both field-presence polarities and both group-presence polarities, by a
literal key and by a root field key `Q`, and pairs an `MMdd` index with a `ddMM` key and a Time index
with a clock-format Date key, whose spellings coincide.

Each row's Kernel codes are compared with Lean's formal findings, the index preliminary's generated
findings and the authored rules' messages, and its acceptance under both relations with
`sampleAcceptance`'s. -/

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

private def kernelClasses : Option (List (String × List String)) := do
  let checks ← ((Json.parse orderingModelCheck).toOption >>= (·.getObjValAs? (Array Json) "checks" |>.toOption))
  let classes ← checks.toList.mapM fun check => do
    let model ← (check.getObjValAs? String "model").toOption
    let codes ← (check.getObjValAs? (Array String) "codes").toOption
    pure ((model.dropEnd 5).toString, codes.toList)
  pure (classes.filter (·.1.endsWith "Idx"))

/-- The classes Lean's reader gives a model's rules, in rule order. -/
private def leanClasses : Option (List (String × List String)) :=
  orderingCheckOnly.mapM fun (name, text) => do
    let dm ← ((parseModelJson text).bind (readModel ·)).toOption
    let language ← Language.ofCode? dm.conditionLanguage
    pure (name, dm.rules.flatMap fun rule => match checkValidationRule dm language rule with
      | .ok _ => []
      | .error refusal => if refusal.kernelClasses.isEmpty then [refusal.detail] else refusal.kernelClasses)

/-- Removing the index declaration draws `MVK_NO_INDEX_FIELD` once per rule holding a keyed read. -/
example : (do
    let kernel ← kernelClasses
    let lean ← leanClasses
    pure (kernel.length, (kernel.zip lean).all fun ((k, kc), (l, lc)) => k == l && kc == lc)) =
    some (7, true) := by
  native_decide

end A12Kernel.Dm.IndexKeyedKindLeafLocks
