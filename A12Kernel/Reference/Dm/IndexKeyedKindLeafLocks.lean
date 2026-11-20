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

end A12Kernel.Dm.IndexKeyedKindLeafLocks
