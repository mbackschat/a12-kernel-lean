module

public import A12Kernel.Reference.Dm.PartialMessageCapture
public meta import A12Kernel.Reference.Dm.PartialMessageCapture

@[expose] public section

/-! # Single-cell computations of every target kind under a partial call against kernel 31.3.1

Each [control](../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/MANIFEST.sha256) holds computations in a fixed root `P`, `SRow`'s and `SRowFix`'s in a repeatable group below it, each generated rule reporting on its target ([checkpoint](../../../docs/sources/fc10b-partial-probes.md#src-fc10b-computed-scalar)).
The generated rule is gated by its target and reads operands and preconditions as an authored rule does, so a
mismatch fires only where the target and every cell its holding alternatives read are covered.

| Control | Computation | What the rows show |
|---|---|---|
| SDate, SStr, SEnum, SRange | a Date by `AddDays`, a String under two disjoint guards, an Enumeration under a guard, a Date Range by `DateRange` | other target kinds gated as a Number target is |
| SDiff, SNest, SArith, SConv | `DifferenceInDays`, `YearFromDate` of `AddDays` by a Number day count, `*` and `-`, `ValueAsDate` of a day-optional Date | every operand of a function or operator needed, an empty operand included |
| SFix | an operand in a fixed group below `P` | the operand covered by its own path or by its group |
| SConst | a constant and `Today` | the target alone decides |
| SPreFF, SCommon | an operand under `FieldFilled` of another cell, as an alternative's or the common precondition | the precondition's cell needed beside the operand |
| SAltOver | two overlapping alternatives | a holding alternative fires where its own cells are covered, whatever the other's coverage |
| SRow, SRowFix | a Date per row of a repeatable group, a Number from a fixed group in the row | each row decided where its own cells are covered |
| SRangeRead | a Date Range copy and Numbers guarded by `StartOfDateRange` against a literal and against `EndOfDateRange` | a Date Range comparison decided where every range it reads is covered |
| FDate, FAlt, FCommon, FRange | `SDate`'s, `SAltOver`'s, `SCommon`'s and `SRangeRead`'s copy computations with their cells required and the target forbidden its computed value | every document rejected exactly under the sets deciding the generated rule |
-/

namespace A12Kernel.Dm.PartialComputedScalarLocks

open CaptureCodes PartialMessageCapture

private def controls : List (String × Capture) := [
  ("SDate",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/SDate.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/request-SDate.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/artifact-SDate.json" }),
  ("SStr",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/SStr.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/request-SStr.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/artifact-SStr.json" }),
  ("SEnum",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/SEnum.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/request-SEnum.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/artifact-SEnum.json" }),
  ("SRange",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/SRange.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/request-SRange.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/artifact-SRange.json" }),
  ("SRangeRead",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/SRangeRead.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/request-SRangeRead.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/artifact-SRangeRead.json" }),
  ("SDiff",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/SDiff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/request-SDiff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/artifact-SDiff.json" }),
  ("SNest",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/SNest.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/request-SNest.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/artifact-SNest.json" }),
  ("SArith",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/SArith.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/request-SArith.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/artifact-SArith.json" }),
  ("SFix",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/SFix.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/request-SFix.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/artifact-SFix.json" }),
  ("SConst",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/SConst.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/request-SConst.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/artifact-SConst.json" }),
  ("SPreFF",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/SPreFF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/request-SPreFF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/artifact-SPreFF.json" }),
  ("SAltOver",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/SAltOver.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/request-SAltOver.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/artifact-SAltOver.json" }),
  ("SCommon",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/SCommon.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/request-SCommon.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/artifact-SCommon.json" }),
  ("SRow",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/SRow.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/request-SRow.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/artifact-SRow.json" }),
  ("SRowFix",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/SRowFix.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/request-SRowFix.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/artifact-SRowFix.json" }),
  ("SConv",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/SConv.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/request-SConv.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/artifact-SConv.json" }),
  ("FDate",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/FDate.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/request-FDate.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/artifact-FDate.json" }),
  ("FAlt",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/FAlt.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/request-FAlt.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/artifact-FAlt.json" }),
  ("FCommon",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/FCommon.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/request-FCommon.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/artifact-FCommon.json" }),
  ("FRange",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/FRange.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/request-FRange.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-scalar-2026-12-11/artifact-FRange.json" })]

/-- Lean's partial acceptance agrees with the Kernel's on every row, and exactly these rows pass. -/
example : controls.map (fun (name, c) => (name, acceptedPartial c.model c.request c.artifact)) = [
    ("SDate", ["ok-t", "ok-d", "ok-dt", "ok-root", "bad-t", "bad-d", "tE-t", "tE-d", "tE-dt", "tE-root", "dE-t",
      "dE-d", "dE-dt", "dE-root"]),
    ("SStr", ["pos-s", "pos-a", "pos-sa", "pos-root", "posBad-s", "posBad-a", "negBad-s", "negBad-a", "sE-s",
      "sE-a", "sE-sa", "sE-root"]),
    ("SEnum", ["ok-e", "ok-x", "ok-ex", "ok-root", "bad-e", "bad-x", "off-e", "off-x", "off-ex", "off-root"]),
    ("SRange", ["ok-rg", "ok-rgs", "ok-rge", "ok-rgse", "ok-root", "bad-rg", "bad-rgs", "bad-rge"]),
    ("SRangeRead", ["ok-r2", "ok-rr2", "ok-n", "ok-nr", "ok-m", "ok-mr", "ok-mr2", "ok-mrr2", "ok-root", "bad-r2",
      "bad-n", "bad-m", "bad-mr", "bad-mr2"]),
    ("SDiff", ["ok-n", "ok-n1", "ok-n2", "ok-n12", "ok-root", "bad-n", "bad-n1", "bad-n2", "d2E-n", "d2E-n1",
      "d2E-n2"]),
    ("SNest", ["ok-n", "ok-nd", "ok-nk", "ok-ndk", "ok-root", "bad-n", "bad-nd", "bad-nk"]),
    ("SArith", ["ok-n", "ok-nab", "ok-nac", "ok-nabc", "ok-abc", "ok-root", "bad-n", "bad-nab", "bad-nac",
      "bad-abc"]),
    ("SFix", ["ok-n", "ok-nx", "ok-ng", "ok-x", "ok-root", "bad-n", "bad-x"]),
    ("SConst", ["ok-v", "ok-n", "ok-d", "ok-root", "bad-v"]),
    ("SPreFF", ["onOk-n", "onOk-na", "onOk-nb", "onOk-nab", "onOk-root", "onBad-n", "onBad-na", "onBad-nb",
      "off-n", "off-na", "off-nb", "off-nab", "off-root"]),
    ("SAltOver", ["first-n", "first-na", "second-n", "second-na", "second-nb", "second-nab", "second-root",
      "firstBad-n", "firstBad-nb"]),
    ("SCommon", ["onOk-n", "onOk-na", "onOk-nb", "onOk-nab", "onOk-root", "onBad-n", "onBad-na", "onBad-nb",
      "off-n", "off-na", "off-nb", "off-nab", "off-root"]),
    ("SRow", ["bad1-t", "bad1-dt2", "bad2-t", "bad2-dt1", "bad2-t1d", "ok-t", "ok-dt", "ok-dt1", "ok-dt2",
      "ok-t1d", "ok-g", "ok-root"]),
    ("SRowFix", ["bad1-t1", "bad1-t1x2", "ok-t1", "ok-t1x1", "ok-t1x2", "ok-t1h1", "ok-tx", "ok-g", "ok-root"]),
    ("SConv", ["ok-t", "ok-pd", "ok-tpd", "ok-root", "bad-t", "bad-pd"]),
    ("FDate", ["match-t", "match-d", "miss-t", "miss-d", "tOnly-t", "dOnly-d"]),
    ("FAlt", ["bothFirst-n", "bothFirst-na", "secondMiss-n", "secondMiss-na", "neither-n", "neither-na",
      "firstOnly-n", "firstOnly-na"]),
    ("FCommon", ["highOk-n", "highOk-nb", "highMiss-n", "highMiss-na", "highMiss-nb", "lowOk-n", "lowOk-nb",
      "lowMiss-n", "lowMiss-na", "lowMiss-nb", "off-n", "off-na"]),
    ("FRange", ["match-r2", "match-r", "miss-r2", "miss-r", "r2Only-r2"])].map (fun (name, rows) => (name, some rows)) := by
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

end A12Kernel.Dm.PartialComputedScalarLocks
