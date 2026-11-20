module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # FC3c's index key kinds under the uniqueness check

The [kinds capture](../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/MANIFEST.sha256) nominates, in a repeatable `R` of three slots below a
non-repeatable root `P`, a key of each kind FC3's fragment excludes: a Date in two formats, a Time, a
DateTime, a date range, a date fragment, a Boolean, a Confirm, a Number allowing leading zeros at scale `0`
and at scale `2`, and a custom-typed key whose registered validator asks two capitals and a digit, once
alone and once read by a rule `Readable`, `FieldFilled(K)`, reporting on the key. Each row writes two rows
of `R`.

Each row's Kernel codes are compared with Lean's formal findings, the index preliminary's generated
findings and the authored rules' messages, and its acceptance under both relations with
`sampleAcceptance`'s. -/

namespace A12Kernel.Dm.IndexKindLocks

open Lean CaptureCodes

private def kinds : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/KDate.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/request-KDate.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/artifact-KDate.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/KDateDots.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/request-KDateDots.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/artifact-KDateDots.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/KTime.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/request-KTime.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/artifact-KTime.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/KDateTime.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/request-KDateTime.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/artifact-KDateTime.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/KRange.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/request-KRange.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/artifact-KRange.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/KFrag.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/request-KFrag.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/artifact-KFrag.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/KBool.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/request-KBool.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/artifact-KBool.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/KConfirm.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/request-KConfirm.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/artifact-KConfirm.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/KNumLZ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/request-KNumLZ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/artifact-KNumLZ.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/KNumLZ2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/request-KNumLZ2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/artifact-KNumLZ2.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/KCustom.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/request-KCustom.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/artifact-KCustom.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/KCustomRead.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/request-KCustomRead.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kinds-2026-11-20/artifact-KCustomRead.json" } ]

/-- Equal keys draw `uniqueIndex` on both rows in every kind: a temporal, Boolean or Confirm key by its
stored text, a Boolean `"true"` beside a JSON `true` included, and a leading-zero Number by its value, so
`007` beside `7` and `07` beside `7.00` collide. A key its format or its registered validator rejects meets
no uniqueness check: equal rejected custom keys draw only the rejection, read by a rule or not, and a
Confirm `false` only its formal finding. Codes and acceptance agree. -/
example : kinds.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("same", ["uniqueIndex", "uniqueIndex"], true), ("other", [], true), ("bad", ["datumFormatFalsch", "datumFormatFalsch"], true)],
      [("same", ["uniqueIndex", "uniqueIndex"], true), ("other", [], true)],
      [("same", ["uniqueIndex", "uniqueIndex"], true), ("other", [], true)],
      [("same", ["uniqueIndex", "uniqueIndex"], true), ("other", [], true)],
      [("same", ["uniqueIndex", "uniqueIndex"], true), ("other", [], true)],
      [("same", ["uniqueIndex", "uniqueIndex"], true), ("other", [], true)],
      [("same", ["uniqueIndex", "uniqueIndex"], true), ("other", [], true), ("falses", ["uniqueIndex", "uniqueIndex"], true), ("strTrue", ["uniqueIndex", "uniqueIndex"], true)],
      [("same", ["uniqueIndex", "uniqueIndex"], true), ("oneEmpty", ["mandatoryField"], true), ("falses", ["feldJaFalsch", "feldJaFalsch"], true)],
      [("lzPlain", ["uniqueIndex", "uniqueIndex"], true), ("lzLz", ["uniqueIndex", "uniqueIndex"], true), ("lzOther", ["uniqueIndex", "uniqueIndex"], true), ("plain", ["uniqueIndex", "uniqueIndex"], true), ("zeros", ["uniqueIndex", "uniqueIndex"], true)],
      [("scale", ["uniqueIndex", "uniqueIndex"], true), ("lzPlain", ["uniqueIndex", "uniqueIndex"], true), ("lzScale", ["uniqueIndex", "uniqueIndex"], true), ("lzFrac", ["uniqueIndex", "uniqueIndex"], true)],
      [("same", ["uniqueIndex", "uniqueIndex"], true), ("other", [], true), ("rejected", ["customFieldType.pattern", "customFieldType.pattern"], true), ("short", ["customFieldType.pattern", "customFieldType.pattern"], true), ("mixed", ["customFieldType.pattern"], true)],
      [("same", ["uniqueIndex", "uniqueIndex"], true), ("rejected", ["customFieldType.pattern", "customFieldType.pattern"], true), ("mixed", ["Readable", "customFieldType.pattern"], true)]] := by
  native_decide

example : kinds.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

end A12Kernel.Dm.IndexKindLocks
