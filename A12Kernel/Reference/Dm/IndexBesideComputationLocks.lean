module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes
public import A12Kernel.Reference.Dm.ComputeCapture
public meta import A12Kernel.Reference.Dm.ComputeCapture

@[expose] public section

/-! # Computations beside index nominations

The [reader capture](../../../evidence/kernel-31.3.1/captures/fc3c-beside-computations-2026-12-04/MANIFEST.sha256) puts a computation copying the key beside a nomination at each
placement FC3c and FC4b admit: a fixed group inside a fixed group, a nomination spelled `./K`, a Date and a Boolean
key, a fixed nomination beside a repeatable one, a repeatable group inside a fixed group, an inner repeatable group
of a nested model, the non-repeatable root itself and a repeatable root
([checkpoint](../../../docs/sources/fc3c-index-key-probes.md#src-fc3c-beside-computations)). Full validation and the
compute call both read the key as any field: a stored computed value counts as the nominating group's content, a
stored copy of an empty key draws no generated finding, and in a repeatable row an empty or duplicated key draws its
finding in the compute call too and clears the row's copy, while a fixed nomination's unreferenced content arms
nothing there.

The [controls capture](../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/MANIFEST.sha256) forces the copy's generated rule to read the key: a
nominating group asked to hold content, the copy asked filled and forbidden equal to a filled key, so only the
generated rule's disagreement remains, and the index's mandatory check closes the empty key. -/

namespace A12Kernel.Dm.IndexBesideComputationLocks

open Lean CaptureCodes

private def readers : List (String × Capture) := [
  ("BBool",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computations-2026-12-04/BBool.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computations-2026-12-04/request-BBool.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computations-2026-12-04/artifact-BBool.json" }),
  ("BDate",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computations-2026-12-04/BDate.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computations-2026-12-04/request-BDate.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computations-2026-12-04/artifact-BDate.json" }),
  ("BDepth",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computations-2026-12-04/BDepth.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computations-2026-12-04/request-BDepth.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computations-2026-12-04/artifact-BDepth.json" }),
  ("BInner",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computations-2026-12-04/BInner.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computations-2026-12-04/request-BInner.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computations-2026-12-04/artifact-BInner.json" }),
  ("BInnerRep",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computations-2026-12-04/BInnerRep.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computations-2026-12-04/request-BInnerRep.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computations-2026-12-04/artifact-BInnerRep.json" }),
  ("BNested",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computations-2026-12-04/BNested.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computations-2026-12-04/request-BNested.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computations-2026-12-04/artifact-BNested.json" }),
  ("BRootRep",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computations-2026-12-04/BRootRep.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computations-2026-12-04/request-BRootRep.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computations-2026-12-04/artifact-BRootRep.json" }),
  ("BSelf",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computations-2026-12-04/BSelf.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computations-2026-12-04/request-BSelf.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computations-2026-12-04/artifact-BSelf.json" }),
  ("BSpelled",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computations-2026-12-04/BSpelled.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computations-2026-12-04/request-BSpelled.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computations-2026-12-04/artifact-BSpelled.json" })]

/-- Lean's computed outcomes and formal-error channel agree with the Kernel's on every row. -/
example : readers.all fun (_, c) => ComputeCapture.agreed c.model c.request c.artifact := by
  native_decide

/-- Lean's full-validation codes agree with the Kernel's on every row. -/
example : readers.all fun (_, c) => (codeRows c).any (·.all fun (_, kernel, lean) => kernel == lean) := by
  native_decide

private def controls : List (String × Capture) := [
  ("BBoolU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BBoolU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BBoolU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BBoolU.json" }),
  ("BBoolU-without-Index",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BBoolU-without-Index.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BBoolU-without-Index.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BBoolU-without-Index.json" }),
  ("BBoolU-without-NoEq",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BBoolU-without-NoEq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BBoolU-without-NoEq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BBoolU-without-NoEq.json" }),
  ("BBoolU-without-ReqEcho",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BBoolU-without-ReqEcho.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BBoolU-without-ReqEcho.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BBoolU-without-ReqEcho.json" }),
  ("BBoolU-without-ReqV",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BBoolU-without-ReqV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BBoolU-without-ReqV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BBoolU-without-ReqV.json" }),
  ("BBoolU-without-cE",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BBoolU-without-cE.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BBoolU-without-cE.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BBoolU-without-cE.json" }),
  ("BDateU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BDateU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BDateU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BDateU.json" }),
  ("BDateU-without-Index",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BDateU-without-Index.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BDateU-without-Index.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BDateU-without-Index.json" }),
  ("BDateU-without-NoEq",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BDateU-without-NoEq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BDateU-without-NoEq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BDateU-without-NoEq.json" }),
  ("BDateU-without-ReqEcho",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BDateU-without-ReqEcho.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BDateU-without-ReqEcho.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BDateU-without-ReqEcho.json" }),
  ("BDateU-without-ReqV",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BDateU-without-ReqV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BDateU-without-ReqV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BDateU-without-ReqV.json" }),
  ("BDateU-without-cE",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BDateU-without-cE.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BDateU-without-cE.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BDateU-without-cE.json" }),
  ("BInnerRepU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BInnerRepU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BInnerRepU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BInnerRepU.json" }),
  ("BInnerRepU-without-Index",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BInnerRepU-without-Index.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BInnerRepU-without-Index.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BInnerRepU-without-Index.json" }),
  ("BInnerRepU-without-NeedV",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BInnerRepU-without-NeedV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BInnerRepU-without-NeedV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BInnerRepU-without-NeedV.json" }),
  ("BInnerRepU-without-NoEq",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BInnerRepU-without-NoEq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BInnerRepU-without-NoEq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BInnerRepU-without-NoEq.json" }),
  ("BInnerRepU-without-ReqE",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BInnerRepU-without-ReqE.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BInnerRepU-without-ReqE.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BInnerRepU-without-ReqE.json" }),
  ("BInnerRepU-without-cR",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BInnerRepU-without-cR.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BInnerRepU-without-cR.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BInnerRepU-without-cR.json" }),
  ("BInnerU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BInnerU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BInnerU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BInnerU.json" }),
  ("BInnerU-without-Index",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BInnerU-without-Index.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BInnerU-without-Index.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BInnerU-without-Index.json" }),
  ("BInnerU-without-NoEq",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BInnerU-without-NoEq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BInnerU-without-NoEq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BInnerU-without-NoEq.json" }),
  ("BInnerU-without-ReqEcho",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BInnerU-without-ReqEcho.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BInnerU-without-ReqEcho.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BInnerU-without-ReqEcho.json" }),
  ("BInnerU-without-ReqV",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BInnerU-without-ReqV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BInnerU-without-ReqV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BInnerU-without-ReqV.json" }),
  ("BInnerU-without-cE",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BInnerU-without-cE.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BInnerU-without-cE.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BInnerU-without-cE.json" }),
  ("BNestedU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BNestedU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BNestedU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BNestedU.json" }),
  ("BNestedU-without-Index",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BNestedU-without-Index.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BNestedU-without-Index.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BNestedU-without-Index.json" }),
  ("BNestedU-without-NeedV",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BNestedU-without-NeedV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BNestedU-without-NeedV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BNestedU-without-NeedV.json" }),
  ("BNestedU-without-NoEq",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BNestedU-without-NoEq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BNestedU-without-NoEq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BNestedU-without-NoEq.json" }),
  ("BNestedU-without-ReqE",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BNestedU-without-ReqE.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BNestedU-without-ReqE.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BNestedU-without-ReqE.json" }),
  ("BNestedU-without-cR",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BNestedU-without-cR.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BNestedU-without-cR.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BNestedU-without-cR.json" }),
  ("BSelfU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BSelfU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BSelfU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BSelfU.json" }),
  ("BSelfU-without-Index",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BSelfU-without-Index.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BSelfU-without-Index.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BSelfU-without-Index.json" }),
  ("BSelfU-without-NoEq",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BSelfU-without-NoEq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BSelfU-without-NoEq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BSelfU-without-NoEq.json" }),
  ("BSelfU-without-ReqEcho",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BSelfU-without-ReqEcho.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BSelfU-without-ReqEcho.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BSelfU-without-ReqEcho.json" }),
  ("BSelfU-without-cE",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BSelfU-without-cE.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BSelfU-without-cE.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BSelfU-without-cE.json" }),
  ("BSpelledU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BSpelledU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BSpelledU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BSpelledU.json" }),
  ("BSpelledU-without-Index",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BSpelledU-without-Index.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BSpelledU-without-Index.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BSpelledU-without-Index.json" }),
  ("BSpelledU-without-NoEq",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BSpelledU-without-NoEq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BSpelledU-without-NoEq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BSpelledU-without-NoEq.json" }),
  ("BSpelledU-without-ReqEcho",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BSpelledU-without-ReqEcho.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BSpelledU-without-ReqEcho.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BSpelledU-without-ReqEcho.json" }),
  ("BSpelledU-without-ReqV",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BSpelledU-without-ReqV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BSpelledU-without-ReqV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BSpelledU-without-ReqV.json" }),
  ("BSpelledU-without-cE",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/BSpelledU-without-cE.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/request-BSpelledU-without-cE.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-beside-computation-controls-2026-12-04/artifact-BSpelledU-without-cE.json" })]

private def accepted (name : String) : Option (List (String × Bool)) :=
  ((controls.lookup name).bind codeRows).map (·.map fun (row, kernel, _) => (row, kernel.isEmpty))

/-- Lean's codes equal the Kernel's on every control row. -/
example : controls.all fun (_, c) => (codeRows c).any (·.all fun (_, kernel, lean) => kernel == lean) := by
  native_decide

/-- Each control rejects every row, and each removal accepts the row only its member rejects, `NeedV`'s and
`BSelfU`'s `ReqEcho` also accepting `empty`, the one other row only that member rejects. -/
example : controls.all fun (name, _) =>
    match name.splitOn "-without-" with
    | [_] => (accepted name).any (·.all fun (_, ok) => !ok)
    | [base, rule] => (accepted name).any (·.all fun (row, ok) =>
        ok == (row == s!"for{rule}" || (row == "empty" && (rule == "NeedV" || (base == "BSelfU" && rule == "ReqEcho")))))
    | _ => false := by
  native_decide

example : controls.all fun (_, c) => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

end A12Kernel.Dm.IndexBesideComputationLocks
