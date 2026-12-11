module

public import A12Kernel.Reference.Dm.PartialMessageCapture
public meta import A12Kernel.Reference.Dm.PartialMessageCapture

@[expose] public section

/-! # Keyed reads through temporal keys and under the temporal extractors, under a partial call against kernel 31.3.1

Each [control](../../../evidence/kernel-31.3.1/captures/fc10b-keyed-temporal-2026-12-11/MANIFEST.sha256) holds keyed reads of a group of capacity two directly below the root
`P`, beside `ReqV` asking `P`'s `V` filled
([checkpoint](../../../docs/sources/fc10b-partial-probes.md#src-fc10b-keyed-temporal)). A key matches only a row
whose index stores the key's own text, so the six key controls split into three that can match and three that
never can.

| Control | Keyed read | What the rows show |
|---|---|---|
| TKDD, TKHH, TKHC | a `dd.MM.yyyy` Date index read by a Date key of that format, an `HH:mm:ss` Time index by a format-less Time key or by a Date key spelled `HH:mm:ss` | a match decided at the selected row once its key and target are covered, a miss under the group's wildcard |
| TKDI, TKDT, TKHS | the same indexes read by a `yyyy-MM-dd` Date key or a DateTime key | every document a miss, decided only under the group's wildcard |
| TK2 | a Date index read by a DateTime key and a Time index by a Date key spelled `HH:mm:ss`, each by its own rule | each nomination decided at its own segment, the Time match at its row coordinates beside the Date miss left undecided there |
| XDT, XDTq, XRg, XRgq | `DateFromDateTime` of a keyed DateTime, `StartOfDateRange` of a keyed Date Range, against a root Date, by a literal and by a String key field | the extractor decided exactly where the keyed read is |

The tautology `J` of the key controls fires wherever its read is decided, so their full calls fire on every
document; the extractor controls fire only on a match, a comparison over a miss staying silent, so they do not show
where a miss is decided.
-/

namespace A12Kernel.Dm.PartialKeyedTemporalLocks

open CaptureCodes PartialMessageCapture

private def controls : List (String × Capture) := [
  ("TKDD",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-temporal-2026-12-11/TKDD.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-temporal-2026-12-11/request-TKDD.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-temporal-2026-12-11/artifact-TKDD.json" }),
  ("TKHH",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-temporal-2026-12-11/TKHH.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-temporal-2026-12-11/request-TKHH.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-temporal-2026-12-11/artifact-TKHH.json" }),
  ("TKHC",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-temporal-2026-12-11/TKHC.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-temporal-2026-12-11/request-TKHC.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-temporal-2026-12-11/artifact-TKHC.json" }),
  ("TKDI",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-temporal-2026-12-11/TKDI.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-temporal-2026-12-11/request-TKDI.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-temporal-2026-12-11/artifact-TKDI.json" }),
  ("TKDT",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-temporal-2026-12-11/TKDT.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-temporal-2026-12-11/request-TKDT.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-temporal-2026-12-11/artifact-TKDT.json" }),
  ("TKHS",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-temporal-2026-12-11/TKHS.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-temporal-2026-12-11/request-TKHS.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-temporal-2026-12-11/artifact-TKHS.json" }),
  ("TK2",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-temporal-2026-12-11/TK2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-temporal-2026-12-11/request-TK2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-temporal-2026-12-11/artifact-TK2.json" }),
  ("XDT",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-temporal-2026-12-11/XDT.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-temporal-2026-12-11/request-XDT.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-temporal-2026-12-11/artifact-XDT.json" }),
  ("XDTq",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-temporal-2026-12-11/XDTq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-temporal-2026-12-11/request-XDTq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-temporal-2026-12-11/artifact-XDTq.json" }),
  ("XRg",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-temporal-2026-12-11/XRg.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-temporal-2026-12-11/request-XRg.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-temporal-2026-12-11/artifact-XRg.json" }),
  ("XRgq",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-temporal-2026-12-11/XRgq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-temporal-2026-12-11/request-XRgq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-temporal-2026-12-11/artifact-XRgq.json" })]

/-- Lean's partial acceptance agrees with the Kernel's on every row, and exactly these rows pass. -/
example : controls.map (fun (name, c) => (name, acceptedPartial c.model c.request c.artifact)) = [
    ("TKDD", ["m-v", "m-kn", "m-q", "m-qk", "m-qn", "m-qkn2", "b-v", "b-kn", "b-q", "b-qk", "b-qn", "b-qkn1",
      "b-qkn2", "bm-v", "bm-kn", "bm-q", "bm-qk", "bm-qn", "bm-qkn1", "none-v", "none-kn", "none-q", "none-qk",
      "none-qn", "none-qkn1", "none-qkn2", "qe-v", "qe-kn", "qe-q", "qe-qk", "qe-qn", "qe-qkn1", "qe-qkn2"]),
    ("TKHH", ["m-v", "m-kn", "m-q", "m-qk", "m-qn", "m-qkn2", "b-v", "b-kn", "b-q", "b-qk", "b-qn", "b-qkn1",
      "b-qkn2", "bm-v", "bm-kn", "bm-q", "bm-qk", "bm-qn", "bm-qkn1", "none-v", "none-kn", "none-q", "none-qk",
      "none-qn", "none-qkn1", "none-qkn2", "qe-v", "qe-kn", "qe-q", "qe-qk", "qe-qn", "qe-qkn1", "qe-qkn2"]),
    ("TKHC", ["m-v", "m-kn", "m-q", "m-qk", "m-qn", "m-qkn2", "b-v", "b-kn", "b-q", "b-qk", "b-qn", "b-qkn1",
      "b-qkn2", "bm-v", "bm-kn", "bm-q", "bm-qk", "bm-qn", "bm-qkn1", "none-v", "none-kn", "none-q", "none-qk",
      "none-qn", "none-qkn1", "none-qkn2", "qe-v", "qe-kn", "qe-q", "qe-qk", "qe-qn", "qe-qkn1", "qe-qkn2"]),
    ("TKDI", ["m-v", "m-kn", "m-q", "m-qk", "m-qn", "m-qkn1", "m-qkn2", "b-v", "b-kn", "b-q", "b-qk", "b-qn",
      "b-qkn1", "b-qkn2", "bm-v", "bm-kn", "bm-q", "bm-qk", "bm-qn", "bm-qkn1", "bm-qkn2", "none-v", "none-kn",
      "none-q", "none-qk", "none-qn", "none-qkn1", "none-qkn2", "qe-v", "qe-kn", "qe-q", "qe-qk", "qe-qn",
      "qe-qkn1", "qe-qkn2"]),
    ("TKDT", ["m-v", "m-kn", "m-q", "m-qk", "m-qn", "m-qkn1", "m-qkn2", "b-v", "b-kn", "b-q", "b-qk", "b-qn",
      "b-qkn1", "b-qkn2", "bm-v", "bm-kn", "bm-q", "bm-qk", "bm-qn", "bm-qkn1", "bm-qkn2", "none-v", "none-kn",
      "none-q", "none-qk", "none-qn", "none-qkn1", "none-qkn2", "qe-v", "qe-kn", "qe-q", "qe-qk", "qe-qn",
      "qe-qkn1", "qe-qkn2"]),
    ("TKHS", ["m-v", "m-kn", "m-q", "m-qk", "m-qn", "m-qkn1", "m-qkn2", "b-v", "b-kn", "b-q", "b-qk", "b-qn",
      "b-qkn1", "b-qkn2", "bm-v", "bm-kn", "bm-q", "bm-qk", "bm-qn", "bm-qkn1", "bm-qkn2", "none-v", "none-kn",
      "none-q", "none-qk", "none-qn", "none-qkn1", "none-qkn2", "qe-v", "qe-kn", "qe-q", "qe-qk", "qe-qn",
      "qe-qkn1", "qe-qkn2"]),
    ("TK2", ["m-q", "b-q", "b-r1h1", "none-q", "none-r1h1"]),
    ("XDT", ["a-v", "a-d", "a-dk", "a-dt", "a-dkt2", "a-kt", "a3-v", "a3-d", "a3-dk", "a3-dt", "a3-dkt", "a3-dkt1",
      "a3-dkt2", "a3-kt", "a3-dg", "aE-v", "aE-d", "aE-dk", "aE-dt", "aE-dkt", "aE-dkt1", "aE-dkt2", "aE-kt",
      "aE-dg", "ba-v", "ba-d", "ba-dk", "ba-dt", "ba-dkt1", "ba-kt", "b-v", "b-d", "b-dk", "b-dt", "b-dkt",
      "b-dkt1", "b-dkt2", "b-kt", "b-dg"]),
    ("XDTq", ["a-v", "a-d", "a-dk", "a-dt", "a-dkt2", "a-kt", "a-nq", "a3-v", "a3-d", "a3-dk", "a3-dt", "a3-dkt",
      "a3-dkt1", "a3-dkt2", "a3-kt", "a3-dg", "a3-nq", "aE-v", "aE-d", "aE-dk", "aE-dt", "aE-dkt", "aE-dkt1",
      "aE-dkt2", "aE-kt", "aE-dg", "aE-nq", "ba-v", "ba-d", "ba-dk", "ba-dt", "ba-dkt1", "ba-kt", "ba-nq", "b-v",
      "b-d", "b-dk", "b-dt", "b-dkt", "b-dkt1", "b-dkt2", "b-kt", "b-dg", "b-nq"]),
    ("XRg", ["a-v", "a-d", "a-dk", "a-dt", "a-dkt2", "a-kt", "a3-v", "a3-d", "a3-dk", "a3-dt", "a3-dkt", "a3-dkt1",
      "a3-dkt2", "a3-kt", "a3-dg", "aE-v", "aE-d", "aE-dk", "aE-dt", "aE-dkt", "aE-dkt1", "aE-dkt2", "aE-kt",
      "aE-dg", "ba-v", "ba-d", "ba-dk", "ba-dt", "ba-dkt1", "ba-kt", "b-v", "b-d", "b-dk", "b-dt", "b-dkt",
      "b-dkt1", "b-dkt2", "b-kt", "b-dg"]),
    ("XRgq", ["a-v", "a-d", "a-dk", "a-dt", "a-dkt2", "a-kt", "a-nq", "a3-v", "a3-d", "a3-dk", "a3-dt", "a3-dkt",
      "a3-dkt1", "a3-dkt2", "a3-kt", "a3-dg", "a3-nq", "aE-v", "aE-d", "aE-dk", "aE-dt", "aE-dkt", "aE-dkt1",
      "aE-dkt2", "aE-kt", "aE-dg", "aE-nq", "ba-v", "ba-d", "ba-dk", "ba-dt", "ba-dkt1", "ba-kt", "ba-nq", "b-v",
      "b-d", "b-dk", "b-dt", "b-dkt", "b-dkt1", "b-dkt2", "b-kt", "b-dg", "b-nq"])].map (fun (name, rows) => (name, some rows)) := by
  native_decide

/-- Full validation agrees with `sampleAcceptance` on every row. -/
example : controls.all fun (_, c) =>
    (SampleAcceptanceCapture.agreed c.model c.request c.artifact).any (·.all fun (lean, kernel) => lean == kernel) := by
  native_decide

/-- Every row's partial rule messages, pointers included, and generated findings agree with the Kernel's. -/
example : controls.all fun (_, c) =>
    (partialMessages c.model c.request c.artifact).any (·.all fun (_, lean, kernel) => lean == kernel) &&
    (partialGeneratedFindings c.model c.request c.artifact).any (·.all fun (_, lean, kernel) => lean == kernel) := by
  native_decide

end A12Kernel.Dm.PartialKeyedTemporalLocks
