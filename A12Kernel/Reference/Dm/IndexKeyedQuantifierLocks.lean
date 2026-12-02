module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes
public import A12Kernel.Reference.Dm.CheckOnlyClasses
public meta import A12Kernel.Reference.Dm.CheckOnlyClasses

@[expose] public section

/-! # FC3c's keyed operands of presence quantifiers

The [quantifier capture](../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/MANIFEST.sha256) reads a String-keyed repeatable `R` below a non-repeatable root `P`:
its String `V` and Number `N` keyed `"a"`, or keyed by the root field `Q`, as the operands of `NoFieldFilled`,
`AtLeastOneFieldFilled`, `AllFieldsFilled` and `NotAllFieldsFilled`; the keyed group `R For "a"` beside a fixed group `F`
as the operands of the five group quantifiers; and the keyed group alone under `AllFieldsFilled`. Every rule in `P`
reports on a String `Z`. Its controls force each quantifier with presence rules on the same operands; `ZOff` forbids
`Z`.

Each row's Kernel codes are compared with Lean's formal findings, the index preliminary's generated
findings and the authored rules' messages, and its acceptance under both relations with
`sampleAcceptance`'s. -/

namespace A12Kernel.Dm.IndexKeyedQuantifierLocks

open Lean CaptureCodes CheckOnlyClasses

private def captures : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQNoF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQNoF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQNoF.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQAtLeast.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQAtLeast.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQAtLeast.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQAll.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQAll.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQAll.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQNotAll.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQNotAll.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQNotAll.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQAtLeastQ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQAtLeastQ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQAtLeastQ.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQGNo.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQGNo.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQGNo.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQGAtLeast.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQGAtLeast.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQGAtLeast.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQGAll.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQGAll.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQGAll.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQGNotAll.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQGNotAll.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQGNotAll.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQGNotColl.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQGNotColl.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQGNotColl.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQAllG.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQAllG.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQAllG.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQNoFU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQNoFU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQNoFU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQNoFU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQNoFU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQNoFU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQNoFU-without-PinV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQNoFU-without-PinV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQNoFU-without-PinV.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQNoFU-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQNoFU-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQNoFU-without-PinN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQNoFU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQNoFU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQNoFU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQAtLeastU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQAtLeastU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQAtLeastU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQAtLeastU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQAtLeastU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQAtLeastU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQAtLeastU-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQAtLeastU-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQAtLeastU-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQAtLeastU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQAtLeastU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQAtLeastU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQAllU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQAllU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQAllU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQAllU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQAllU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQAllU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQAllU-without-CV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQAllU-without-CV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQAllU-without-CV.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQAllU-without-CN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQAllU-without-CN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQAllU-without-CN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQAllU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQAllU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQAllU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQNotAllU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQNotAllU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQNotAllU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQNotAllU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQNotAllU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQNotAllU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQNotAllU-without-Both.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQNotAllU-without-Both.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQNotAllU-without-Both.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQNotAllU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQNotAllU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQNotAllU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQAtLeastQU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQAtLeastQU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQAtLeastQU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQAtLeastQU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQAtLeastQU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQAtLeastQU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQAtLeastQU-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQAtLeastQU-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQAtLeastQU-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQAtLeastQU-without-PinQ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQAtLeastQU-without-PinQ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQAtLeastQU-without-PinQ.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQAtLeastQU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQAtLeastQU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQAtLeastQU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQGNoU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQGNoU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQGNoU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQGNoU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQGNoU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQGNoU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQGNoU-without-GR.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQGNoU-without-GR.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQGNoU-without-GR.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQGNoU-without-GF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQGNoU-without-GF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQGNoU-without-GF.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQGNoU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQGNoU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQGNoU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQGAtLeastU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQGAtLeastU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQGAtLeastU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQGAtLeastU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQGAtLeastU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQGAtLeastU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQGAtLeastU-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQGAtLeastU-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQGAtLeastU-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQGAtLeastU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQGAtLeastU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQGAtLeastU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQGAllU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQGAllU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQGAllU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQGAllU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQGAllU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQGAllU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQGAllU-without-CR.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQGAllU-without-CR.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQGAllU-without-CR.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQGAllU-without-CF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQGAllU-without-CF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQGAllU-without-CF.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQGAllU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQGAllU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQGAllU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQGNotAllU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQGNotAllU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQGNotAllU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQGNotAllU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQGNotAllU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQGNotAllU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQGNotAllU-without-Both.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQGNotAllU-without-Both.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQGNotAllU-without-Both.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQGNotAllU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQGNotAllU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQGNotAllU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQGNotCollU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQGNotCollU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQGNotCollU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQGNotCollU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQGNotCollU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQGNotCollU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQGNotCollU-without-CR.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQGNotCollU-without-CR.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQGNotCollU-without-CR.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQGNotCollU-without-NoF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQGNotCollU-without-NoF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQGNotCollU-without-NoF.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQGNotCollU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQGNotCollU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQGNotCollU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQAllGU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQAllGU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQAllGU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQAllGU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQAllGU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQAllGU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQAllGU-without-CV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQAllGU-without-CV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQAllGU-without-CV.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQAllGU-without-CN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQAllGU-without-CN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQAllGU-without-CN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQAllGU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/request-KQAllGU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/artifact-KQAllGU-without-ZOff.json" } ]

/-- A key no row carries, an empty `Q` and an absent `R` select an unfilled group of unfilled fields, so the negative
quantifiers fire there, over a `P` holding nothing too, while a row holding only its key is a filled group; a duplicated
key leaves the keyed group undecided, so only a quantifier its other operand decides fires, `AtLeastOneGroupFilled`
beside a filled `F`; each control rejects every row, and each removal accepts the rows only that rule rejects. -/
example : captures.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("empty", ["J"], true), ("full", [], true), ("onlyV", [], true), ("aEmpty", ["J"], true), ("noMatch", ["J"], true), ("noGroup", ["J"], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("fEmpty", [], true), ("qOther", [], true), ("onlyQ", ["J"], true)],
      [("empty", [], true), ("full", ["J"], true), ("onlyV", ["J"], true), ("aEmpty", [], true), ("noMatch", [], true), ("noGroup", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("fEmpty", ["J"], true), ("qOther", ["J"], true), ("onlyQ", [], true)],
      [("empty", [], true), ("full", ["J"], true), ("onlyV", [], true), ("aEmpty", [], true), ("noMatch", [], true), ("noGroup", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("fEmpty", ["J"], true), ("qOther", ["J"], true), ("onlyQ", [], true)],
      [("empty", ["J"], true), ("full", [], true), ("onlyV", ["J"], true), ("aEmpty", ["J"], true), ("noMatch", ["J"], true), ("noGroup", ["J"], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("fEmpty", [], true), ("qOther", [], true), ("onlyQ", ["J"], true)],
      [("empty", [], true), ("full", ["J"], true), ("onlyV", ["J"], true), ("aEmpty", [], true), ("noMatch", [], true), ("noGroup", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("fEmpty", ["J"], true), ("qOther", [], true), ("onlyQ", [], true)],
      [("empty", ["J"], true), ("full", [], true), ("onlyV", [], true), ("aEmpty", [], true), ("noMatch", [], true), ("noGroup", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("fEmpty", [], true), ("qOther", [], true), ("onlyQ", ["J"], true)],
      [("empty", [], true), ("full", ["J"], true), ("onlyV", ["J"], true), ("aEmpty", ["J"], true), ("noMatch", ["J"], true), ("noGroup", ["J"], true), ("dup", ["J", "uniqueIndex", "uniqueIndex"], true), ("fEmpty", ["J"], true), ("qOther", ["J"], true), ("onlyQ", [], true)],
      [("empty", [], true), ("full", ["J"], true), ("onlyV", ["J"], true), ("aEmpty", ["J"], true), ("noMatch", [], true), ("noGroup", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("fEmpty", [], true), ("qOther", ["J"], true), ("onlyQ", [], true)],
      [("empty", ["J"], true), ("full", [], true), ("onlyV", [], true), ("aEmpty", [], true), ("noMatch", ["J"], true), ("noGroup", ["J"], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("fEmpty", ["J"], true), ("qOther", [], true), ("onlyQ", ["J"], true)],
      [("empty", [], true), ("full", [], true), ("onlyV", [], true), ("aEmpty", [], true), ("noMatch", ["J"], true), ("noGroup", ["J"], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("fEmpty", ["J"], true), ("qOther", [], true), ("onlyQ", [], true)],
      [("empty", [], true), ("full", ["J"], true), ("onlyV", [], true), ("aEmpty", [], true), ("noMatch", [], true), ("noGroup", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true), ("fEmpty", ["J"], true), ("qOther", ["J"], true), ("onlyQ", [], true)],
      [("empty", ["J"], true), ("forPinV", ["PinV"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forPinV", ["PinV"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["J"], true), ("forPinV", [], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["J"], true), ("forPinV", ["PinV"], true), ("forPinN", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["J"], true), ("forPinV", ["PinV"], true), ("forPinN", ["PinN"], true), ("forZOff", [], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forZOff", [], true)],
      [("empty", ["CN", "CV"], true), ("forJ", ["J"], true), ("forCV", ["CV"], true), ("forCN", ["CN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["CN", "CV"], true), ("forJ", [], true), ("forCV", ["CV"], true), ("forCN", ["CN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["CN"], true), ("forJ", ["J"], true), ("forCV", [], true), ("forCN", ["CN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["CV"], true), ("forJ", ["J"], true), ("forCV", ["CV"], true), ("forCN", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["CN", "CV"], true), ("forJ", ["J"], true), ("forCV", ["CV"], true), ("forCN", ["CN"], true), ("forZOff", [], true)],
      [("empty", ["J"], true), ("forBoth", ["Both"], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forBoth", ["Both"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["J"], true), ("forBoth", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["J"], true), ("forBoth", ["Both"], true), ("forZOff", [], true)],
      [("empty", ["C", "PinQ"], true), ("forJ", ["J"], true), ("forC", ["C"], true), ("forPinQ", ["PinQ"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C", "PinQ"], true), ("forJ", [], true), ("forC", ["C"], true), ("forPinQ", ["PinQ"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["PinQ"], true), ("forJ", ["J"], true), ("forC", [], true), ("forPinQ", ["PinQ"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forC", ["C"], true), ("forPinQ", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C", "PinQ"], true), ("forJ", ["J"], true), ("forC", ["C"], true), ("forPinQ", ["PinQ"], true), ("forZOff", [], true)],
      [("empty", ["J"], true), ("forGR", ["GR"], true), ("forGF", ["GF"], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forGR", ["GR"], true), ("forGF", ["GF"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["J"], true), ("forGR", [], true), ("forGF", ["GF"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["J"], true), ("forGR", ["GR"], true), ("forGF", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["J"], true), ("forGR", ["GR"], true), ("forGF", ["GF"], true), ("forZOff", [], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["C"], true), ("forJ", ["J"], true), ("forZOff", [], true)],
      [("empty", ["CF", "CR"], true), ("forJ", ["J"], true), ("forCR", ["CR"], true), ("forCF", ["CF"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["CF", "CR"], true), ("forJ", [], true), ("forCR", ["CR"], true), ("forCF", ["CF"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["CF"], true), ("forJ", ["J"], true), ("forCR", [], true), ("forCF", ["CF"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["CR"], true), ("forJ", ["J"], true), ("forCR", ["CR"], true), ("forCF", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["CF", "CR"], true), ("forJ", ["J"], true), ("forCR", ["CR"], true), ("forCF", ["CF"], true), ("forZOff", [], true)],
      [("empty", ["J"], true), ("forBoth", ["Both"], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forBoth", ["Both"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["J"], true), ("forBoth", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["J"], true), ("forBoth", ["Both"], true), ("forZOff", [], true)],
      [("empty", ["CR"], true), ("forJ", ["J"], true), ("forNoF", ["NoF"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["CR"], true), ("forJ", [], true), ("forNoF", ["NoF"], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forNoF", ["NoF"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["CR"], true), ("forJ", ["J"], true), ("forNoF", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["CR"], true), ("forJ", ["J"], true), ("forNoF", ["NoF"], true), ("forZOff", [], true)],
      [("empty", ["CN", "CV"], true), ("forJ", ["J"], true), ("forCV", ["CV"], true), ("forCN", ["CN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["CN", "CV"], true), ("forJ", [], true), ("forCV", ["CV"], true), ("forCN", ["CN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["CN"], true), ("forJ", ["J"], true), ("forCV", [], true), ("forCN", ["CN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["CV"], true), ("forJ", ["J"], true), ("forCV", ["CV"], true), ("forCN", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["CN", "CV"], true), ("forJ", ["J"], true), ("forCV", ["CV"], true), ("forCN", ["CN"], true), ("forZOff", [], true)]] := by
  native_decide

example : captures.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

private def modelCheck : String := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/model-check.json"

private def checkOnly : List (String × String) := [
  ("KQNoFU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQNoFU-without-Idx.json"),
  ("KQAtLeastU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQAtLeastU-without-Idx.json"),
  ("KQAllU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQAllU-without-Idx.json"),
  ("KQNotAllU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQNotAllU-without-Idx.json"),
  ("KQAtLeastQU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQAtLeastQU-without-Idx.json"),
  ("KQGNoU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQGNoU-without-Idx.json"),
  ("KQGAtLeastU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQGAtLeastU-without-Idx.json"),
  ("KQGAllU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQGAllU-without-Idx.json"),
  ("KQGNotAllU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQGNotAllU-without-Idx.json"),
  ("KQGNotCollU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQGNotCollU-without-Idx.json"),
  ("KQAllGU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-quantifiers-2026-12-02/KQAllGU-without-Idx.json")]

/-- Removing the index declaration draws `MVK_NO_INDEX_FIELD` once per rule holding a keyed read. -/
example : classesAgree modelCheck checkOnly = some (11, true) := by
  native_decide

end A12Kernel.Dm.IndexKeyedQuantifierLocks
