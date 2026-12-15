module

public import A12Kernel.Reference.Dm.PartialMessageCapture
public meta import A12Kernel.Reference.Dm.PartialMessageCapture

@[expose] public section

/-! # Partial calls over nested repetition agree with kernel 31.3.1

Each [control](../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/MANIFEST.sha256) holds a repeatable `O` of
capacity two in a non-repeatable root `P`, and a repeatable `I` of capacity two in `O`, `NPTop` through a fixed group ([checkpoint](../../../docs/sources/fc10b-partial-probes.md#src-fc10b-nested-rows)).
No control holds an index nomination or a computation.

| Controls | What a partial call reads |
|---|---|
| `NPStar`, `NPBound` | stars over both levels from the root, and over `I` with `O`'s row bound |
| `NPNum`, `NPUniq` | `CurrentRepetition` at either level; uniqueness declared in `P`, `O` and `I`, with and without `@From` |
| `NPReq`, `NPFilt`, `NPGroup` | parent-relative requiredness at each level; rules a partial call skips, filtered or reporting on a repeatable group, beside twins it runs |
| `NPThree`, `NPTop` | a third level `J`; a fixed group between the levels, one inside `I`, and a sibling of `I` |
| `NF…` | one construct each beside a required `Z`, so that a message-free document exists only where the construct is undecided, skipped or uncovered |
-/

namespace A12Kernel.Dm.PartialNestedRowLocks

open CaptureCodes PartialMessageCapture

private def controls : List (String × Capture) := [
  ("NFBoundFF",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/NFBoundFF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/request-NFBoundFF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/artifact-NFBoundFF.json" }),
  ("NFBoundFG",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/NFBoundFG.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/request-NFBoundFG.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/artifact-NFBoundFG.json" }),
  ("NFCur",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/NFCur.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/request-NFCur.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/artifact-NFCur.json" }),
  ("NFFromI",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/NFFromI.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/request-NFFromI.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/artifact-NFFromI.json" }),
  ("NFFromO",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/NFFromO.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/request-NFFromO.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/artifact-NFFromO.json" }),
  ("NFHaving",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/NFHaving.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/request-NFHaving.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/artifact-NFHaving.json" }),
  ("NFRel",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/NFRel.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/request-NFRel.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/artifact-NFRel.json" }),
  ("NFRootFF",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/NFRootFF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/request-NFRootFF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/artifact-NFRootFF.json" }),
  ("NFRootFG",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/NFRootFG.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/request-NFRootFG.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/artifact-NFRootFG.json" }),
  ("NPBound",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/NPBound.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/request-NPBound.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/artifact-NPBound.json" }),
  ("NPFilt",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/NPFilt.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/request-NPFilt.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/artifact-NPFilt.json" }),
  ("NPGroup",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/NPGroup.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/request-NPGroup.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/artifact-NPGroup.json" }),
  ("NPNum",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/NPNum.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/request-NPNum.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/artifact-NPNum.json" }),
  ("NPReq",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/NPReq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/request-NPReq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/artifact-NPReq.json" }),
  ("NPStar",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/NPStar.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/request-NPStar.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/artifact-NPStar.json" }),
  ("NPThree",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/NPThree.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/request-NPThree.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/artifact-NPThree.json" }),
  ("NPTop",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/NPTop.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/request-NPTop.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/artifact-NPTop.json" }),
  ("NPUniq",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/NPUniq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/request-NPUniq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/artifact-NPUniq.json" })]

/-- Lean's partial acceptance agrees with the Kernel's on every row, and exactly these rows pass. -/
example : controls.map (fun (name, c) => (name, acceptedPartial c.model c.request c.artifact)) = [
    ("NFBoundFF", ["t2-z", "t2-zf", "t2-zf4", "t2-zf1s", "t2-zi", "t2-zi4", "t2-ztf1s", "t2-zti4", "t1-z", "t1-zf",
      "t1-zf4", "t1-zf1s", "t1-zi", "t1-zi4", "t1-zti4", "two-z", "two-zf", "two-zf4", "two-zf1s",
      "two-zi", "two-zi4", "split-z", "split-zf", "split-zf4", "split-zf1s", "split-zi", "split-zi4",
      "none-z", "none-zf", "none-zf4", "none-zf1s", "none-zi", "none-zi4"]),
    ("NFBoundFG", ["t2-z", "t2-zf", "t2-zf4", "t2-zf1s", "t2-zi", "t2-zi4", "t2-ztf", "t2-ztf1s", "t1-z", "t1-zf",
      "t1-zf4", "t1-zf1s", "t1-zi", "t1-zi4", "t1-ztf", "t1-ztf1s", "two-z", "two-zf", "two-zf4",
      "two-zf1s", "two-zi", "two-zi4", "split-z", "split-zf", "split-zf4", "split-zf1s", "split-zi",
      "split-zi4", "none-z", "none-zf", "none-zf4", "none-zf1s", "none-zi", "none-zi4"]),
    ("NFCur", ["t2-z", "t2-zf1s", "t2-ztf1s", "t1-z", "two-z", "split-z", "none-z", "none-zf4", "none-zf1s",
      "none-zi4", "none-ztf1s", "none-zti4"]),
    ("NFFromI", ["t2-z", "t2-zf4", "t2-zf1s", "t2-zi4", "t2-ztf1s", "t2-zti4", "t1-z", "t1-zf4", "t1-zf1s", "t1-zi4",
      "t1-ztf1s", "t1-zti4", "two-z", "split-z", "split-zf4", "split-zf1s", "split-zi4", "split-ztf1s",
      "split-zti4", "none-z", "none-zf4", "none-zf1s", "none-zi4", "none-ztf1s", "none-zti4"]),
    ("NFFromO", ["t2-z", "t2-zf4", "t2-zf1s", "t2-zi4", "t2-ztf1s", "t2-zti4", "t1-z", "t1-zf4", "t1-zf1s", "t1-zi4",
      "t1-ztf1s", "t1-zti4", "two-z", "split-z", "split-zf1s", "split-ztf1s", "none-z", "none-zf4",
      "none-zf1s", "none-zi4", "none-ztf1s", "none-zti4"]),
    ("NFHaving", ["t2-z", "t2-zf", "t2-zf4", "t2-zf1s", "t2-zi", "t2-zi4", "t2-ztf", "t2-ztf1s", "t2-zti", "t2-zti4",
      "t2-root", "t1-z", "t1-zf", "t1-zf4", "t1-zf1s", "t1-zi", "t1-zi4", "t1-ztf", "t1-ztf1s",
      "t1-zti", "t1-zti4", "t1-root", "two-z", "two-zf", "two-zf4", "two-zf1s", "two-zi", "two-zi4",
      "two-ztf", "two-ztf1s", "two-zti", "two-zti4", "two-root", "split-z", "split-zf", "split-zf4",
      "split-zf1s", "split-zi", "split-zi4", "split-ztf", "split-ztf1s", "split-zti", "split-zti4",
      "split-root", "none-z", "none-zf", "none-zf4", "none-zf1s", "none-zi", "none-zi4", "none-ztf",
      "none-ztf1s", "none-zti", "none-zti4", "none-root"]),
    ("NFRel", ["t2-z", "t2-zf", "t2-zf4", "t2-zf1s", "t2-ztf", "t2-ztf1s", "t2-zifv", "t1-z", "t1-zf", "t1-zf4",
      "t1-zf1s", "t1-ztf", "t1-ztf1s", "t1-zifv", "two-z", "two-zf", "two-zf4", "two-zf1s", "two-ztf",
      "two-ztf1s", "two-zifv", "split-z", "split-zf", "split-zf4", "split-zf1s", "split-ztf",
      "split-ztf1s", "split-zifv", "none-z", "none-zf", "none-zf4", "none-zf1s", "none-zi4",
      "none-ztf", "none-ztf1s", "none-zti4", "none-zib", "none-zifv"]),
    ("NFRootFF", ["t2-z", "t2-zf4", "t2-zf1s", "t2-zi4", "t2-ztf1s", "t2-zti4", "t1-z", "t1-zf4", "t1-zf1s", "t1-zi4",
      "t1-ztf1s", "t1-zti4", "two-z", "two-zf4", "two-zf1s", "two-zi4", "two-ztf1s", "two-zti4",
      "split-z", "split-zf4", "split-zf1s", "split-zi4", "split-ztf1s", "split-zti4", "none-z",
      "none-zf4", "none-zf1s", "none-zi4", "none-ztf1s", "none-zti4"]),
    ("NFRootFG", ["t2-z", "t2-zf", "t2-zf4", "t2-zf1s", "t2-zi4", "t2-ztf", "t2-ztf1s", "t2-zti4", "t1-z", "t1-zf",
      "t1-zf4", "t1-zf1s", "t1-zi4", "t1-ztf", "t1-ztf1s", "t1-zti4", "two-z", "two-zf", "two-zf4",
      "two-zf1s", "two-zi4", "two-ztf", "two-ztf1s", "two-zti4", "split-z", "split-zf", "split-zf4",
      "split-zf1s", "split-zi4", "split-ztf", "split-ztf1s", "split-zti4", "none-z", "none-zf",
      "none-zf4", "none-zf1s", "none-zi4", "none-ztf", "none-ztf1s", "none-zti4"]),
    ("NPBound", ["full-t", "full-t2f1s", "full-tf11", "full-tf112", "full-tfs1", "full-tfs1s2", "full-tf4", "full-tf3",
      "full-fOnly", "full-i11t", "last-t", "last-t2f", "last-t2f1s", "last-tf11", "last-tf112",
      "last-tfs1", "last-tfs1s2", "last-tf4", "last-tf3", "last-o2", "last-fOnly", "last-i11t",
      "outer-t", "outer-t2f1s", "outer-tf11", "outer-tf112", "outer-tfs1", "outer-tfs1s2", "outer-tf4",
      "outer-tf3", "outer-fOnly", "outer-i11t"]),
    ("NPFilt", ["same1-f11", "same1-f4", "same1-f112", "none-root", "none-zf", "none-ztf", "none-f", "none-f1s",
      "none-f11", "none-f4", "none-ztf1s", "none-i", "none-o1", "none-f112"]),
    ("NPGroup", ["none-root", "none-zt", "none-i", "none-o", "none-o12", "none-f", "none-i22", "none-o2"]),
    ("NPNum", ["full-v", "full-f11", "last-v", "last-f11", "last-f12", "last-f21", "last-f1s", "last-f11f12",
      "last-f11f21", "last-i12"]),
    ("NPReq", ["full-z", "full-r", "full-t", "full-f", "full-r11", "full-r22", "bare-z", "bare-r", "bare-rs",
      "bare-n", "bare-t", "bare-f", "bare-b11", "bare-b12", "bare-b1s", "bare-i11", "bare-i1s",
      "bare-r11", "bare-r22", "bare-r21s", "bare-n21", "second-z", "second-a", "second-r", "second-rs",
      "second-n", "second-t", "second-f", "second-at", "second-a1", "second-a2", "second-o1",
      "second-b11", "second-b12", "second-b1s", "second-bs1", "second-i11", "second-i1s", "second-r11",
      "second-r22", "second-r21s", "second-n21"]),
    ("NPStar", ["full-z", "full-f11", "full-f1s", "full-f1s2s", "full-fs1", "full-fs1s2", "full-f4", "full-f3",
      "full-i4", "full-i1s", "full-i1s2s", "full-is1", "full-o1", "full-t12", "last-z", "last-f11",
      "last-f1s", "last-f1s2s", "last-fs1", "last-fs1s2", "last-f4", "last-f3", "last-i4", "last-i1s",
      "last-i1s2s", "last-is1", "last-o1", "last-t12", "none-z", "none-f11", "none-f1s", "none-f1s2s",
      "none-fs1", "none-fs1s2", "none-f4", "none-f3", "none-i4", "none-i1s", "none-i1s2s", "none-is1",
      "none-o1", "none-t12"]),
    ("NPThree", ["ends-zE1ss", "ends-E111", "ends-E1ss", "ends-Ess1", "mid-E111", "mid-E111E222"]),
    ("NPTop", ["full-zt", "full-nIn", "full-s4", "bare-zt", "bare-n", "bare-h", "bare-u", "bare-s", "bare-nu",
      "bare-n1", "bare-nIn", "bare-nAll", "bare-s1", "bare-s4", "sib-zt", "sib-n", "sib-h", "sib-i",
      "sib-x", "sib-fn", "sib-x1", "sib-x12", "sib-n1", "sib-nIn", "sib-nAll", "sib-s4"]),
    ("NPUniq", ["same1-t", "same1-o2", "same1-t1", "same1-t12", "same1-f11", "same1-f12", "same1-f21", "same1-f22",
      "same1-f2s", "same1-fs1", "same1-fs2", "same1-f11f21", "same1-f11f22", "cross-t", "cross-o1",
      "cross-o2", "cross-t1", "cross-t12", "cross-f11", "cross-f12", "cross-f21", "cross-f22",
      "cross-f1s", "cross-f2s", "cross-fs2", "cross-f11f12", "cross-f11f22", "diag-o1", "diag-o2",
      "diag-t1", "diag-f11", "diag-f12", "diag-f21", "diag-f22", "diag-f1s", "diag-f2s", "diag-fs1",
      "diag-fs2", "diag-f11f12", "diag-f11f21", "diag-f3"])].map (fun (name, rows) => (name, some rows)) := by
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

end A12Kernel.Dm.PartialNestedRowLocks
