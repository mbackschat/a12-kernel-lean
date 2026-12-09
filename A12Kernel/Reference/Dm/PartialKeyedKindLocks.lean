module

public import A12Kernel.Reference.Dm.PartialMessageCapture
public meta import A12Kernel.Reference.Dm.PartialMessageCapture

@[expose] public section

/-! # Keyed reads over every index key kind and placement under a partial call against kernel 31.3.1

The [kinds forcing controls](../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/MANIFEST.sha256) each hold
`ReqV` and one rule `FieldFilled(V) And` a condition true wherever its keyed selection is decided, so full
validation rejects every document and a partial call accepts exactly the documents whose selection the call leaves
UNKNOWN ([checkpoint](../../../docs/sources/fc10b-partial-probes.md#src-fc10b-kinds-forcing)). Rows are named
`<document>-<set>`; a set names `V` (`v`), the key column's wildcard (`k`), the key's and target's wildcards
(`kq`), the group (`g`), one or both rows' key and target (`r1`, `r2`, `r12`), and for the placements their own
groups.

| Controls | Read | What the accepted rows show |
|---|---|---|
| FNum, FNumLz, FEnum, FDate, FTime, FDateTime, FRange, FFrag, FBool, FConfirm, FCustom | a keyed field presence over each key kind | every kind decides as the String account does: a match where the selected row's key and target are covered, a miss only under both wildcards or the group |
| FNumVal, FDateVal | a keyed value comparison | as the presence |
| FNumGrp, FDateGrp | a keyed group presence | the key column alone decides a match |
| `xa` documents | a malformed first key beside a matching second row | the uncovered malformed key leaves the covered match decided (`xa-r2` rejects) |
| FPath, FFixed, FRoot, FDeep | a path-spelled, fixed, repeatable-root and deeper nomination | each as its group's own key and target coverage decides |
| FTwo, FTwoBoth | a read beside a second nomination, and a read of each | each selection is judged alone, and a rule of two reads decides only where both do |
-/

namespace A12Kernel.Dm.PartialKeyedKindLocks

open CaptureCodes PartialMessageCapture

private def controls : List (String × Capture) := [
  ("FBool",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/FBool.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/request-FBool.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/artifact-FBool.json" }),
  ("FConfirm",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/FConfirm.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/request-FConfirm.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/artifact-FConfirm.json" }),
  ("FCustom",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/FCustom.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/request-FCustom.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/artifact-FCustom.json" }),
  ("FDate",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/FDate.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/request-FDate.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/artifact-FDate.json" }),
  ("FDateGrp",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/FDateGrp.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/request-FDateGrp.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/artifact-FDateGrp.json" }),
  ("FDateTime",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/FDateTime.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/request-FDateTime.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/artifact-FDateTime.json" }),
  ("FDateVal",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/FDateVal.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/request-FDateVal.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/artifact-FDateVal.json" }),
  ("FDeep",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/FDeep.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/request-FDeep.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/artifact-FDeep.json" }),
  ("FEnum",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/FEnum.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/request-FEnum.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/artifact-FEnum.json" }),
  ("FFixed",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/FFixed.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/request-FFixed.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/artifact-FFixed.json" }),
  ("FFrag",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/FFrag.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/request-FFrag.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/artifact-FFrag.json" }),
  ("FNum",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/FNum.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/request-FNum.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/artifact-FNum.json" }),
  ("FNumGrp",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/FNumGrp.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/request-FNumGrp.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/artifact-FNumGrp.json" }),
  ("FNumLz",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/FNumLz.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/request-FNumLz.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/artifact-FNumLz.json" }),
  ("FNumVal",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/FNumVal.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/request-FNumVal.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/artifact-FNumVal.json" }),
  ("FPath",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/FPath.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/request-FPath.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/artifact-FPath.json" }),
  ("FRange",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/FRange.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/request-FRange.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/artifact-FRange.json" }),
  ("FRoot",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/FRoot.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/request-FRoot.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/artifact-FRoot.json" }),
  ("FTime",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/FTime.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/request-FTime.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/artifact-FTime.json" }),
  ("FTwo",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/FTwo.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/request-FTwo.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/artifact-FTwo.json" }),
  ("FTwoBoth",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/FTwoBoth.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/request-FTwoBoth.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-forcing-2026-12-09/artifact-FTwoBoth.json" })]

/-- Lean's partial acceptance agrees with the Kernel's on every row, and exactly these rows pass. -/
example : controls.map (fun (name, c) => (name, acceptedPartial c.model c.request c.artifact)) = [
    ("FBool", ["none-v", "none-k", "none-r1", "none-r2", "none-r12", "a-v", "a-k", "a-r2", "b-v", "b-k", "b-r1", "b-r2", "b-r12", "ba-v", "ba-k", "ba-r1"]),
    ("FConfirm", ["none-v", "none-k", "none-r1", "none-r2", "none-r12", "a-v", "a-k", "a-r2", "xa-v"]),
    ("FCustom", ["none-v", "none-k", "none-r1", "none-r2", "none-r12", "a-v", "a-k", "a-r2", "b-v", "b-k", "b-r1", "b-r2", "b-r12", "ba-v", "ba-k", "ba-r1", "xa-v"]),
    ("FDate", ["none-v", "none-k", "none-r1", "none-r2", "none-r12", "a-v", "a-k", "a-r2", "b-v", "b-k", "b-r1", "b-r2", "b-r12", "ba-v", "ba-k", "ba-r1", "xa-v"]),
    ("FDateGrp", ["none-v", "none-k", "none-r1", "none-r2", "none-r12", "a-v", "a-r2", "b-v", "b-k", "b-r1", "b-r2", "b-r12", "ba-v", "ba-r1", "xa-v"]),
    ("FDateTime", ["none-v", "none-k", "none-r1", "none-r2", "none-r12", "a-v", "a-k", "a-r2", "b-v", "b-k", "b-r1", "b-r2", "b-r12", "ba-v", "ba-k", "ba-r1", "xa-v"]),
    ("FDateVal", ["none-v", "none-k", "none-r1", "none-r2", "none-r12", "a-v", "a-k", "a-r2", "b-v", "b-k", "b-r1", "b-r2", "b-r12", "ba-v", "ba-k", "ba-r1", "xa-v"]),
    ("FDeep", ["none-v", "none-k", "none-r1", "none-r2", "none-r12", "a-v", "a-k", "a-r2", "b-v", "b-k", "b-r1", "b-r2", "b-r12", "ba-v", "ba-k", "ba-r1"]),
    ("FEnum", ["none-v", "none-k", "none-r1", "none-r2", "none-r12", "a-v", "a-k", "a-r2", "b-v", "b-k", "b-r1", "b-r2", "b-r12", "ba-v", "ba-k", "ba-r1", "xa-v"]),
    ("FFixed", ["none-v", "none-k", "none-q", "a-v", "a-k", "a-q", "b-v", "b-k", "b-q", "aNoAmt-v", "aNoAmt-k", "aNoAmt-q"]),
    ("FFrag", ["none-v", "none-k", "none-r1", "none-r2", "none-r12", "a-v", "a-k", "a-r2", "b-v", "b-k", "b-r1", "b-r2", "b-r12", "ba-v", "ba-k", "ba-r1", "xa-v"]),
    ("FNum", ["none-v", "none-k", "none-r1", "none-r2", "none-r12", "a-v", "a-k", "a-r2", "b-v", "b-k", "b-r1", "b-r2", "b-r12", "ba-v", "ba-k", "ba-r1", "xa-v"]),
    ("FNumGrp", ["none-v", "none-k", "none-r1", "none-r2", "none-r12", "a-v", "a-r2", "b-v", "b-k", "b-r1", "b-r2", "b-r12", "ba-v", "ba-r1", "xa-v"]),
    ("FNumLz", ["none-v", "none-k", "none-r1", "none-r2", "none-r12", "a-v", "a-k", "a-r2", "b-v", "b-k", "b-r1", "b-r2", "b-r12", "ba-v", "ba-k", "ba-r1", "xa-v"]),
    ("FNumVal", ["none-v", "none-k", "none-r1", "none-r2", "none-r12", "a-v", "a-k", "a-r2", "b-v", "b-k", "b-r1", "b-r2", "b-r12", "ba-v", "ba-k", "ba-r1", "xa-v"]),
    ("FPath", ["none-v", "none-k", "none-r1", "none-r2", "none-r12", "a-v", "a-k", "a-r2", "b-v", "b-k", "b-r1", "b-r2", "b-r12", "ba-v", "ba-k", "ba-r1"]),
    ("FRange", ["none-v", "none-k", "none-r1", "none-r2", "none-r12", "a-v", "a-k", "a-r2", "b-v", "b-k", "b-r1", "b-r2", "b-r12", "ba-v", "ba-k", "ba-r1", "xa-v"]),
    ("FRoot", ["none-v", "none-k", "none-r1", "none-r2", "none-r12", "a-v", "a-k", "a-r2", "b-v", "b-k", "b-r1", "b-r2", "b-r12", "ba-v", "ba-k", "ba-r1"]),
    ("FTime", ["none-v", "none-k", "none-r1", "none-r2", "none-r12", "a-v", "a-k", "a-r2", "b-v", "b-k", "b-r1", "b-r2", "b-r12", "ba-v", "ba-k", "ba-r1", "xa-v"]),
    ("FTwo", ["none-v", "none-k", "none-r1", "none-r2", "none-r12", "a-v", "a-k", "a-r2", "b-v", "b-k", "b-r1", "b-r2", "b-r12", "ab-v", "ab-k", "ab-r2"]),
    ("FTwoBoth", ["none-v", "none-k", "none-r1", "none-r2", "none-r12", "none-rowsOnly", "a-v", "a-k", "a-r2", "a-rowsOnly", "b-v", "b-k", "b-r1", "b-r2", "b-r12", "b-rowsOnly", "ab-v", "ab-k", "ab-r1", "ab-r2", "ab-r12", "ab-rowsOnly"])].map
    (fun (name, rows) => (name, some rows)) := by
  native_decide

/-- Full validation agrees with `sampleAcceptance` on every row and rejects every document. -/
example : controls.all fun (_, c) =>
    (SampleAcceptanceCapture.agreed c.model c.request c.artifact).any (·.all fun (messageFree, _) => !messageFree) := by
  native_decide

/-- Every row's partial messages agree with the Kernel's by code, error pointer and type. -/
example : controls.all fun (_, c) => (partialMessages c.model c.request c.artifact).any fun rows =>
    rows.all fun (_, lean, kernel) => lean == kernel := by
  native_decide

/-! The [generated-check controls](../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/MANIFEST.sha256)
reuse the forcing models with a duplicated key (`dup`, and `lz` spelling one Number value two ways), an empty key
before a match (`ea`), a malformed key before a miss (`xb`), and a fixed group holding content beside an empty key
(`eK`). They separate where `uniqueIndex`, `mandatoryField` and a key's formal finding fire under a partial call,
which the forcing verdicts cannot, since a decided selection already rejects there. -/

private def checks : List (String × Capture) := [
  ("CFBool",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/CFBool.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/request-CFBool.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/artifact-CFBool.json" }),
  ("CFConfirm",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/CFConfirm.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/request-CFConfirm.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/artifact-CFConfirm.json" }),
  ("CFCustom",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/CFCustom.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/request-CFCustom.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/artifact-CFCustom.json" }),
  ("CFDate",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/CFDate.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/request-CFDate.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/artifact-CFDate.json" }),
  ("CFDateTime",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/CFDateTime.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/request-CFDateTime.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/artifact-CFDateTime.json" }),
  ("CFEnum",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/CFEnum.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/request-CFEnum.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/artifact-CFEnum.json" }),
  ("CFFrag",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/CFFrag.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/request-CFFrag.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/artifact-CFFrag.json" }),
  ("CFNum",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/CFNum.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/request-CFNum.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/artifact-CFNum.json" }),
  ("CFNumLz",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/CFNumLz.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/request-CFNumLz.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/artifact-CFNumLz.json" }),
  ("CFRange",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/CFRange.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/request-CFRange.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/artifact-CFRange.json" }),
  ("CFTime",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/CFTime.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/request-CFTime.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/artifact-CFTime.json" }),
  ("CFixed",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/CFixed.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/request-CFixed.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-kinds-checks-2026-12-09/artifact-CFixed.json" })]

/-- Lean's partial acceptance agrees with the Kernel's on every generated-check row. -/
example : checks.map (fun (name, c) => (name, acceptedPartial c.model c.request c.artifact)) = [
    ("CFBool", ["dup-v", "ea-v"]),
    ("CFConfirm", ["dup-v", "ea-v"]),
    ("CFCustom", ["dup-v", "ea-v", "xb-v", "xb-r2"]),
    ("CFDate", ["dup-v", "ea-v", "xb-v", "xb-r2"]),
    ("CFDateTime", ["dup-v", "ea-v", "xb-v", "xb-r2"]),
    ("CFEnum", ["dup-v", "ea-v", "xb-v", "xb-r2"]),
    ("CFFrag", ["dup-v", "ea-v", "xb-v", "xb-r2"]),
    ("CFNum", ["dup-v", "ea-v", "xb-v", "xb-r2"]),
    ("CFNumLz", ["dup-v", "ea-v", "xb-v", "xb-r2", "lz-v"]),
    ("CFRange", ["dup-v", "ea-v", "xb-v", "xb-r2"]),
    ("CFTime", ["dup-v", "ea-v", "xb-v", "xb-r2"]),
    ("CFixed", ["eK-v", "eK-k", "eK-q"])].map
    (fun (name, rows) => (name, some rows)) := by
  native_decide

/-- Every generated-check row's rule messages and generated findings agree with the Kernel's, and the Kernel reports
a generated finding on some row of each control, so the agreement holds over present findings. -/
example : checks.all fun (_, c) =>
    (partialMessages c.model c.request c.artifact).any (·.all fun (_, lean, kernel) => lean == kernel) &&
    (partialGeneratedFindings c.model c.request c.artifact).any fun rows =>
      rows.all (fun (_, lean, kernel) => lean == kernel) && rows.any fun (_, _, kernel) => !kernel.isEmpty := by
  native_decide

end A12Kernel.Dm.PartialKeyedKindLocks
