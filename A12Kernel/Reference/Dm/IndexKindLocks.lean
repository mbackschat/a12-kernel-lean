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
`007` beside `7` and `07` beside `7.00` collide. A key its formal check or its registered validator rejects meets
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

/-- The [control capture](../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/MANIFEST.sha256) gives each kind a contradiction control: `R`'s
index beside `Two` or, for the Boolean's three slots, `Three`, asking that many rows of `R`, and for a
temporal, leading-zero Number or custom key a rule `Pin` in `R` holding the key at one value (`2020-01-02`,
`10:00:00`, both at once, a range of that day, `2020-01`, `7`, or the validator's only accepted `A`). Each
control rejects every row and each single removal accepts one; `CKLz`'s `007` satisfies `Pin` and collides
with `7`. `CKBoolS` accepts two Boolean rows keyed apart. Codes and acceptance agree. -/
private def controls : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKBool-without-Idx.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/request-CKBool-without-Idx.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/artifact-CKBool-without-Idx.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKBool-without-Three.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/request-CKBool-without-Three.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/artifact-CKBool-without-Three.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKBool.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/request-CKBool.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/artifact-CKBool.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKBoolS.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/request-CKBoolS.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/artifact-CKBoolS.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKConfirm-without-Idx.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/request-CKConfirm-without-Idx.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/artifact-CKConfirm-without-Idx.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKConfirm-without-Two.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/request-CKConfirm-without-Two.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/artifact-CKConfirm-without-Two.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKConfirm.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/request-CKConfirm.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/artifact-CKConfirm.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKCustom-without-Idx.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/request-CKCustom-without-Idx.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/artifact-CKCustom-without-Idx.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKCustom-without-Two.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/request-CKCustom-without-Two.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/artifact-CKCustom-without-Two.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKCustom.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/request-CKCustom.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/artifact-CKCustom.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKDate-without-Idx.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/request-CKDate-without-Idx.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/artifact-CKDate-without-Idx.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKDate-without-Pin.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/request-CKDate-without-Pin.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/artifact-CKDate-without-Pin.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKDate-without-Two.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/request-CKDate-without-Two.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/artifact-CKDate-without-Two.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKDate.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/request-CKDate.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/artifact-CKDate.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKDateTime-without-Idx.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/request-CKDateTime-without-Idx.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/artifact-CKDateTime-without-Idx.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKDateTime-without-Pin.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/request-CKDateTime-without-Pin.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/artifact-CKDateTime-without-Pin.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKDateTime-without-Two.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/request-CKDateTime-without-Two.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/artifact-CKDateTime-without-Two.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKDateTime.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/request-CKDateTime.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/artifact-CKDateTime.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKFrag-without-Idx.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/request-CKFrag-without-Idx.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/artifact-CKFrag-without-Idx.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKFrag-without-Pin.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/request-CKFrag-without-Pin.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/artifact-CKFrag-without-Pin.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKFrag-without-Two.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/request-CKFrag-without-Two.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/artifact-CKFrag-without-Two.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKFrag.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/request-CKFrag.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/artifact-CKFrag.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKLz-without-Idx.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/request-CKLz-without-Idx.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/artifact-CKLz-without-Idx.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKLz-without-Pin.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/request-CKLz-without-Pin.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/artifact-CKLz-without-Pin.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKLz-without-Two.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/request-CKLz-without-Two.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/artifact-CKLz-without-Two.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKLz.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/request-CKLz.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/artifact-CKLz.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKRange-without-Idx.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/request-CKRange-without-Idx.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/artifact-CKRange-without-Idx.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKRange-without-Pin.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/request-CKRange-without-Pin.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/artifact-CKRange-without-Pin.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKRange-without-Two.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/request-CKRange-without-Two.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/artifact-CKRange-without-Two.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKRange.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/request-CKRange.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/artifact-CKRange.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKTime-without-Idx.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/request-CKTime-without-Idx.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/artifact-CKTime-without-Idx.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKTime-without-Pin.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/request-CKTime-without-Pin.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/artifact-CKTime-without-Pin.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKTime-without-Two.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/request-CKTime-without-Two.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/artifact-CKTime-without-Two.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/CKTime.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/request-CKTime.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-kind-controls-2026-11-20/artifact-CKTime.json" } ]

example : controls.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("empty", ["Three"], true), ("three", [], true)],
      [("empty", [], true), ("three", ["uniqueIndex", "uniqueIndex"], true)],
      [("empty", ["Three"], true), ("three", ["uniqueIndex", "uniqueIndex"], true)],
      [("empty", ["Two"], true), ("two", [], true)],
      [("empty", ["Two"], true), ("same", [], true)],
      [("empty", [], true), ("same", ["uniqueIndex", "uniqueIndex"], true)],
      [("empty", ["Two"], true), ("same", ["uniqueIndex", "uniqueIndex"], true)],
      [("empty", ["Two"], true), ("same", [], true), ("other", ["customFieldType.pattern"], true)],
      [("empty", [], true), ("same", ["uniqueIndex", "uniqueIndex"], true), ("other", ["customFieldType.pattern"], true)],
      [("empty", ["Two"], true), ("same", ["uniqueIndex", "uniqueIndex"], true), ("other", ["customFieldType.pattern"], true)],
      [("empty", ["Two"], true), ("same", [], true), ("other", ["Pin"], true)],
      [("empty", ["Two"], true), ("same", ["uniqueIndex", "uniqueIndex"], true), ("other", [], true)],
      [("empty", [], true), ("same", ["uniqueIndex", "uniqueIndex"], true), ("other", ["Pin"], true)],
      [("empty", ["Two"], true), ("same", ["uniqueIndex", "uniqueIndex"], true), ("other", ["Pin"], true)],
      [("empty", ["Two"], true), ("same", [], true), ("other", ["Pin"], true)],
      [("empty", ["Two"], true), ("same", ["uniqueIndex", "uniqueIndex"], true), ("other", [], true)],
      [("empty", [], true), ("same", ["uniqueIndex", "uniqueIndex"], true), ("other", ["Pin"], true)],
      [("empty", ["Two"], true), ("same", ["uniqueIndex", "uniqueIndex"], true), ("other", ["Pin"], true)],
      [("empty", ["Two"], true), ("same", [], true), ("other", ["Pin"], true)],
      [("empty", ["Two"], true), ("same", ["uniqueIndex", "uniqueIndex"], true), ("other", [], true)],
      [("empty", [], true), ("same", ["uniqueIndex", "uniqueIndex"], true), ("other", ["Pin"], true)],
      [("empty", ["Two"], true), ("same", ["uniqueIndex", "uniqueIndex"], true), ("other", ["Pin"], true)],
      [("empty", ["Two"], true), ("same", [], true), ("lzPair", [], true), ("other", ["Pin"], true)],
      [("empty", ["Two"], true), ("same", ["uniqueIndex", "uniqueIndex"], true), ("lzPair", ["uniqueIndex", "uniqueIndex"], true), ("other", [], true)],
      [("empty", [], true), ("same", ["uniqueIndex", "uniqueIndex"], true), ("lzPair", ["uniqueIndex", "uniqueIndex"], true), ("other", ["Pin"], true)],
      [("empty", ["Two"], true), ("same", ["uniqueIndex", "uniqueIndex"], true), ("lzPair", ["uniqueIndex", "uniqueIndex"], true), ("other", ["Pin"], true)],
      [("empty", ["Two"], true), ("same", [], true), ("other", ["Pin"], true)],
      [("empty", ["Two"], true), ("same", ["uniqueIndex", "uniqueIndex"], true), ("other", [], true)],
      [("empty", [], true), ("same", ["uniqueIndex", "uniqueIndex"], true), ("other", ["Pin"], true)],
      [("empty", ["Two"], true), ("same", ["uniqueIndex", "uniqueIndex"], true), ("other", ["Pin"], true)],
      [("empty", ["Two"], true), ("same", [], true), ("other", ["Pin"], true)],
      [("empty", ["Two"], true), ("same", ["uniqueIndex", "uniqueIndex"], true), ("other", [], true)],
      [("empty", [], true), ("same", ["uniqueIndex", "uniqueIndex"], true), ("other", ["Pin"], true)],
      [("empty", ["Two"], true), ("same", ["uniqueIndex", "uniqueIndex"], true), ("other", ["Pin"], true)]] := by
  native_decide

example : controls.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

end A12Kernel.Dm.IndexKindLocks
