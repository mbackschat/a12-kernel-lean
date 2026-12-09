module

public import A12Kernel.Reference.Dm.PartialMessageCapture
public meta import A12Kernel.Reference.Dm.PartialMessageCapture

@[expose] public section

/-! # Join keys over every key kind and placement under a partial call against kernel 31.3.1

The [join-key forcing controls](../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/MANIFEST.sha256) are the sibling parallel forcing model `PFJoinIn` (a pair `Demand`/`Supply` keyed by `Dept`, the rule `R` declared in `Demand` reporting on its `Head` and true wherever `Supply`'s side is decided, beside `ReqV` and `OneD`), so full validation rejects every document and a partial call accepts exactly the documents whose join the call leaves UNKNOWN ([checkpoint](../../../docs/sources/fc10b-partial-probes.md#src-fc10b-join-keys-forcing)). Rows are named `<document>-<set>`; the sets are `PFJoinIn`'s seven (`all`, `groups`, `noSD`, `noSH`, `noDD`, `noDH`, `rows1`), with the outside field added to each where the rule reads one, and `allNoOut` leaving it uncovered.

| Controls | Pair | What the accepted rows show |
|---|---|---|
| JNum, JEnum, JDate, JTime, JDateTime, JRange, JFrag, JBool, JConfirm, JCustom | two keys of one kind | every kind decides as `PFJoinIn`'s String pair does |
| JNumLz | Numbers allowing leading zeros | `7` beside `007` (`dsz`) pairs, deciding as the matched `ds` |
| JNumU | Numbers of minimum fraction digits 0 and 2 | the one value `5` and `5.00` pairs and is decided as the String pair; the Kernel reports `R` twice, once per rendered token |
| JStrCustom, JCoDateDT | a String beside a custom type, a Date beside a DateTime of the same format | as the String pair |
| JDateDT | a Date beside a DateTime of another format | never pairs, so `ds` decides as an unmatched row: `ds-rows1` accepts |
| JDeep, JBesideF, JBesideR | the pair inside fixed groups, beside a fixed or a third repeatable nomination | as the String pair |
| JOutC, JOutNK | the rule also reading a root field or a fixed nomination's key | as the String pair where the call covers that field; under `allNoOut` the rule is never decided |
-/

namespace A12Kernel.Dm.PartialJoinKeyLocks

open CaptureCodes PartialMessageCapture

private def controls : List (String × Capture) := [
  ("JBesideF",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/JBesideF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/request-JBesideF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/artifact-JBesideF.json" }),
  ("JBesideR",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/JBesideR.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/request-JBesideR.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/artifact-JBesideR.json" }),
  ("JBool",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/JBool.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/request-JBool.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/artifact-JBool.json" }),
  ("JCoDateDT",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/JCoDateDT.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/request-JCoDateDT.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/artifact-JCoDateDT.json" }),
  ("JConfirm",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/JConfirm.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/request-JConfirm.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/artifact-JConfirm.json" }),
  ("JCustom",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/JCustom.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/request-JCustom.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/artifact-JCustom.json" }),
  ("JDate",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/JDate.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/request-JDate.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/artifact-JDate.json" }),
  ("JDateDT",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/JDateDT.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/request-JDateDT.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/artifact-JDateDT.json" }),
  ("JDateTime",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/JDateTime.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/request-JDateTime.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/artifact-JDateTime.json" }),
  ("JDeep",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/JDeep.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/request-JDeep.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/artifact-JDeep.json" }),
  ("JEnum",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/JEnum.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/request-JEnum.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/artifact-JEnum.json" }),
  ("JFrag",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/JFrag.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/request-JFrag.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/artifact-JFrag.json" }),
  ("JNum",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/JNum.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/request-JNum.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/artifact-JNum.json" }),
  ("JNumLz",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/JNumLz.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/request-JNumLz.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/artifact-JNumLz.json" }),
  ("JNumU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/JNumU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/request-JNumU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/artifact-JNumU.json" }),
  ("JOutC",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/JOutC.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/request-JOutC.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/artifact-JOutC.json" }),
  ("JOutNK",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/JOutNK.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/request-JOutNK.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/artifact-JOutNK.json" }),
  ("JRange",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/JRange.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/request-JRange.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/artifact-JRange.json" }),
  ("JStrCustom",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/JStrCustom.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/request-JStrCustom.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/artifact-JStrCustom.json" }),
  ("JTime",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/JTime.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/request-JTime.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-forcing-2026-12-09/artifact-JTime.json" })]

/-- Lean's partial acceptance agrees with the Kernel's on every row, and exactly these rows pass. -/
example : controls.map (fun (name, c) => (name, acceptedPartial c.model c.request c.artifact)) = [
    ("JBesideF", ["none-noDD", "none-noDH", "none-rows1", "d-noSD", "d-noSH", "d-noDD", "d-noDH", "d-rows1", "ds-noSD", "ds-noSH", "ds-noDD", "ds-noDH", "dsb-noSD", "dsb-noSH", "dsb-noDD", "dsb-noDH", "dsb-rows1", "s-noDD", "s-noDH", "s-rows1", "empty-noDD", "empty-noDH"]),
    ("JBesideR", ["none-noDD", "none-noDH", "none-rows1", "d-noSD", "d-noSH", "d-noDD", "d-noDH", "d-rows1", "ds-noSD", "ds-noSH", "ds-noDD", "ds-noDH", "dsb-noSD", "dsb-noSH", "dsb-noDD", "dsb-noDH", "dsb-rows1", "s-noDD", "s-noDH", "s-rows1", "empty-noDD", "empty-noDH"]),
    ("JBool", ["none-noDD", "none-noDH", "none-rows1", "d-noSD", "d-noSH", "d-noDD", "d-noDH", "d-rows1", "ds-noSD", "ds-noSH", "ds-noDD", "ds-noDH", "dsb-noSD", "dsb-noSH", "dsb-noDD", "dsb-noDH", "dsb-rows1", "s-noDD", "s-noDH", "s-rows1", "empty-noDD", "empty-noDH"]),
    ("JCoDateDT", ["none-noDD", "none-noDH", "none-rows1", "d-noSD", "d-noSH", "d-noDD", "d-noDH", "d-rows1", "ds-noSD", "ds-noSH", "ds-noDD", "ds-noDH", "dsb-noSD", "dsb-noSH", "dsb-noDD", "dsb-noDH", "dsb-rows1", "s-noDD", "s-noDH", "s-rows1", "empty-noDD", "empty-noDH"]),
    ("JConfirm", ["none-noDD", "none-noDH", "none-rows1", "d-noSD", "d-noSH", "d-noDD", "d-noDH", "d-rows1", "ds-noSD", "ds-noSH", "ds-noDD", "ds-noDH", "s-noDD", "s-noDH", "s-rows1", "empty-noDD", "empty-noDH"]),
    ("JCustom", ["none-noDD", "none-noDH", "none-rows1", "d-noSD", "d-noSH", "d-noDD", "d-noDH", "d-rows1", "ds-noSD", "ds-noSH", "ds-noDD", "ds-noDH", "dsb-noSD", "dsb-noSH", "dsb-noDD", "dsb-noDH", "dsb-rows1", "s-noDD", "s-noDH", "s-rows1", "empty-noDD", "empty-noDH"]),
    ("JDate", ["none-noDD", "none-noDH", "none-rows1", "d-noSD", "d-noSH", "d-noDD", "d-noDH", "d-rows1", "ds-noSD", "ds-noSH", "ds-noDD", "ds-noDH", "dsb-noSD", "dsb-noSH", "dsb-noDD", "dsb-noDH", "dsb-rows1", "s-noDD", "s-noDH", "s-rows1", "empty-noDD", "empty-noDH"]),
    ("JDateDT", ["none-noDD", "none-noDH", "none-rows1", "d-noSD", "d-noSH", "d-noDD", "d-noDH", "d-rows1", "ds-noSD", "ds-noSH", "ds-noDD", "ds-noDH", "ds-rows1", "dsb-noSD", "dsb-noSH", "dsb-noDD", "dsb-noDH", "dsb-rows1", "s-noDD", "s-noDH", "s-rows1", "empty-noDD", "empty-noDH"]),
    ("JDateTime", ["none-noDD", "none-noDH", "none-rows1", "d-noSD", "d-noSH", "d-noDD", "d-noDH", "d-rows1", "ds-noSD", "ds-noSH", "ds-noDD", "ds-noDH", "dsb-noSD", "dsb-noSH", "dsb-noDD", "dsb-noDH", "dsb-rows1", "s-noDD", "s-noDH", "s-rows1", "empty-noDD", "empty-noDH"]),
    ("JDeep", ["none-noDD", "none-noDH", "none-rows1", "d-noSD", "d-noSH", "d-noDD", "d-noDH", "d-rows1", "ds-noSD", "ds-noSH", "ds-noDD", "ds-noDH", "dsb-noSD", "dsb-noSH", "dsb-noDD", "dsb-noDH", "dsb-rows1", "s-noDD", "s-noDH", "s-rows1", "empty-noDD", "empty-noDH"]),
    ("JEnum", ["none-noDD", "none-noDH", "none-rows1", "d-noSD", "d-noSH", "d-noDD", "d-noDH", "d-rows1", "ds-noSD", "ds-noSH", "ds-noDD", "ds-noDH", "dsb-noSD", "dsb-noSH", "dsb-noDD", "dsb-noDH", "dsb-rows1", "s-noDD", "s-noDH", "s-rows1", "empty-noDD", "empty-noDH"]),
    ("JFrag", ["none-noDD", "none-noDH", "none-rows1", "d-noSD", "d-noSH", "d-noDD", "d-noDH", "d-rows1", "ds-noSD", "ds-noSH", "ds-noDD", "ds-noDH", "dsb-noSD", "dsb-noSH", "dsb-noDD", "dsb-noDH", "dsb-rows1", "s-noDD", "s-noDH", "s-rows1", "empty-noDD", "empty-noDH"]),
    ("JNum", ["none-noDD", "none-noDH", "none-rows1", "d-noSD", "d-noSH", "d-noDD", "d-noDH", "d-rows1", "ds-noSD", "ds-noSH", "ds-noDD", "ds-noDH", "dsb-noSD", "dsb-noSH", "dsb-noDD", "dsb-noDH", "dsb-rows1", "s-noDD", "s-noDH", "s-rows1", "empty-noDD", "empty-noDH"]),
    ("JNumLz", ["none-noDD", "none-noDH", "none-rows1", "d-noSD", "d-noSH", "d-noDD", "d-noDH", "d-rows1", "ds-noSD", "ds-noSH", "ds-noDD", "ds-noDH", "dsb-noSD", "dsb-noSH", "dsb-noDD", "dsb-noDH", "dsb-rows1", "s-noDD", "s-noDH", "s-rows1", "empty-noDD", "empty-noDH", "dsz-noSD", "dsz-noSH", "dsz-noDD", "dsz-noDH"]),
    ("JNumU", ["none-noDD", "none-noDH", "none-rows1", "d-noSD", "d-noSH", "d-noDD", "d-noDH", "d-rows1", "ds-noSD", "ds-noSH", "ds-noDD", "ds-noDH", "dsb-noSD", "dsb-noSH", "dsb-noDD", "dsb-noDH", "dsb-rows1", "s-noDD", "s-noDH", "s-rows1", "empty-noDD", "empty-noDH"]),
    ("JOutC", ["none-noDD", "none-noDH", "none-rows1", "d-noSD", "d-noSH", "d-noDD", "d-noDH", "d-allNoOut", "d-rows1", "ds-noSD", "ds-noSH", "ds-noDD", "ds-noDH", "ds-allNoOut", "dsb-noSD", "dsb-noSH", "dsb-noDD", "dsb-noDH", "dsb-allNoOut", "dsb-rows1", "s-noDD", "s-noDH", "s-rows1", "empty-noDD", "empty-noDH"]),
    ("JOutNK", ["none-noDD", "none-noDH", "none-rows1", "d-noSD", "d-noSH", "d-noDD", "d-noDH", "d-allNoOut", "d-rows1", "ds-noSD", "ds-noSH", "ds-noDD", "ds-noDH", "ds-allNoOut", "dsb-noSD", "dsb-noSH", "dsb-noDD", "dsb-noDH", "dsb-allNoOut", "dsb-rows1", "s-noDD", "s-noDH", "s-rows1", "empty-noDD", "empty-noDH"]),
    ("JRange", ["none-noDD", "none-noDH", "none-rows1", "d-noSD", "d-noSH", "d-noDD", "d-noDH", "d-rows1", "ds-noSD", "ds-noSH", "ds-noDD", "ds-noDH", "dsb-noSD", "dsb-noSH", "dsb-noDD", "dsb-noDH", "dsb-rows1", "s-noDD", "s-noDH", "s-rows1", "empty-noDD", "empty-noDH"]),
    ("JStrCustom", ["none-noDD", "none-noDH", "none-rows1", "d-noSD", "d-noSH", "d-noDD", "d-noDH", "d-rows1", "ds-noSD", "ds-noSH", "ds-noDD", "ds-noDH", "dsb-noSD", "dsb-noSH", "dsb-noDD", "dsb-noDH", "dsb-rows1", "s-noDD", "s-noDH", "s-rows1", "empty-noDD", "empty-noDH"]),
    ("JTime", ["none-noDD", "none-noDH", "none-rows1", "d-noSD", "d-noSH", "d-noDD", "d-noDH", "d-rows1", "ds-noSD", "ds-noSH", "ds-noDD", "ds-noDH", "dsb-noSD", "dsb-noSH", "dsb-noDD", "dsb-noDH", "dsb-rows1", "s-noDD", "s-noDH", "s-rows1", "empty-noDD", "empty-noDH"])].map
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

/-! The [generated-check controls](../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-checks-2026-12-09/MANIFEST.sha256) reuse the forcing pair over String, Number, Number allowing leading zeros, Enumeration, Date and custom keys, with one side's key duplicated (`dupD`, `dupS`, and `lzS` spelling one Number value two ways), empty (`eaD`, `eaS`) or malformed (`xaD`, `xaS`) beside a matching row. A duplicated key takes its rows out of the join, so full validation reports only `uniqueIndex`, while a call covering only the first rows sees no duplicate and decides the join; an empty or malformed key's row never pairs, the join deciding over the clean rows once the partner's keys are covered. They separate where each side's `uniqueIndex`, `mandatoryField` and formal findings fire under a partial call, which the forcing verdicts cannot ([checkpoint](../../../docs/sources/fc10b-partial-probes.md#src-fc10b-join-keys-checks)). -/

private def checks : List (String × Capture) := [
  ("CJCustom",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-checks-2026-12-09/CJCustom.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-checks-2026-12-09/request-CJCustom.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-checks-2026-12-09/artifact-CJCustom.json" }),
  ("CJDate",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-checks-2026-12-09/CJDate.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-checks-2026-12-09/request-CJDate.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-checks-2026-12-09/artifact-CJDate.json" }),
  ("CJEnum",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-checks-2026-12-09/CJEnum.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-checks-2026-12-09/request-CJEnum.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-checks-2026-12-09/artifact-CJEnum.json" }),
  ("CJNum",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-checks-2026-12-09/CJNum.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-checks-2026-12-09/request-CJNum.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-checks-2026-12-09/artifact-CJNum.json" }),
  ("CJNumLz",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-checks-2026-12-09/CJNumLz.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-checks-2026-12-09/request-CJNumLz.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-checks-2026-12-09/artifact-CJNumLz.json" }),
  ("CJStr",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-checks-2026-12-09/CJStr.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-checks-2026-12-09/request-CJStr.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-join-keys-checks-2026-12-09/artifact-CJStr.json" })]

/-- Lean's partial acceptance agrees with the Kernel's on every generated-check row. -/
example : checks.map (fun (name, c) => (name, acceptedPartial c.model c.request c.artifact)) = [
    ("CJCustom", ["dupD-noDD", "dupS-noSD", "eaD-noDD", "eaS-noSD", "xaD-noDD", "xaS-noSD"]),
    ("CJDate", ["dupD-noDD", "dupS-noSD", "eaD-noDD", "eaS-noSD", "xaD-noDD", "xaS-noSD"]),
    ("CJEnum", ["dupD-noDD", "dupS-noSD", "eaD-noDD", "eaS-noSD", "xaD-noDD", "xaS-noSD"]),
    ("CJNum", ["dupD-noDD", "dupS-noSD", "eaD-noDD", "eaS-noSD", "xaD-noDD", "xaS-noSD"]),
    ("CJNumLz", ["dupD-noDD", "dupS-noSD", "eaD-noDD", "eaS-noSD", "xaD-noDD", "xaS-noSD", "lzS-noSD"]),
    ("CJStr", ["dupD-noDD", "dupS-noSD", "eaD-noDD", "eaS-noSD"])].map
    (fun (name, rows) => (name, some rows)) := by
  native_decide

/-- Every generated-check row's rule messages and generated findings agree with the Kernel's, and the Kernel reports
a generated finding on some row of each control, so the agreement holds over present findings. -/
example : checks.all fun (_, c) =>
    (partialMessages c.model c.request c.artifact).any (·.all fun (_, lean, kernel) => lean == kernel) &&
    (partialGeneratedFindings c.model c.request c.artifact).any fun rows =>
      rows.all (fun (_, lean, kernel) => lean == kernel) && rows.any fun (_, _, kernel) => !kernel.isEmpty := by
  native_decide

end A12Kernel.Dm.PartialJoinKeyLocks
