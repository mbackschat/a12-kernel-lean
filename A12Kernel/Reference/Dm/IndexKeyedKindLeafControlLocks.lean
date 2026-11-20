module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # Contradiction controls for FC3c's keyed value comparisons and group presences over further key kinds

The [keyed-kind leaf control capture](../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/MANIFEST.sha256) builds, per key kind, an `A`
control, whose keyed `== 5` forbids what its keyed `FieldNotFilled` and a pin on `N` ask, and a `B` control, whose
keyed `!= 5` asks a row a keyed `GroupFilled` by the pinned field key forbids, and `KLCoU`, whose `ddMM` key spelled
`0102` selects the `MMdd` row `0102` of another day; each with its single-rule removals.

Each row's Kernel codes are compared with Lean's formal findings, the index preliminary's generated
findings and the authored rules' messages, and its acceptance under both relations with
`sampleAcceptance`'s. -/

namespace A12Kernel.Dm.IndexKeyedKindLeafControlLocks

open Lean CaptureCodes

private def captures : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLBoolA.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLBoolA.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLBoolA.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLBoolA-without-A.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLBoolA-without-A.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLBoolA-without-A.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLBoolA-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLBoolA-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLBoolA-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLBoolA-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLBoolA-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLBoolA-without-PinN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLBoolA-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLBoolA-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLBoolA-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLBoolB.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLBoolB.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLBoolB.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLBoolB-without-B.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLBoolB-without-B.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLBoolB-without-B.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLBoolB-without-D.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLBoolB-without-D.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLBoolB-without-D.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLBoolB-without-PinQ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLBoolB-without-PinQ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLBoolB-without-PinQ.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLBoolB-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLBoolB-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLBoolB-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLConfirmA.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLConfirmA.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLConfirmA.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLConfirmA-without-A.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLConfirmA-without-A.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLConfirmA-without-A.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLConfirmA-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLConfirmA-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLConfirmA-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLConfirmA-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLConfirmA-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLConfirmA-without-PinN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLConfirmA-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLConfirmA-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLConfirmA-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLConfirmB.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLConfirmB.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLConfirmB.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLConfirmB-without-B.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLConfirmB-without-B.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLConfirmB-without-B.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLConfirmB-without-D.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLConfirmB-without-D.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLConfirmB-without-D.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLConfirmB-without-PinQ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLConfirmB-without-PinQ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLConfirmB-without-PinQ.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLConfirmB-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLConfirmB-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLConfirmB-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLCoU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLCoU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLCoU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLCoU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLCoU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLCoU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLCoU-without-NeedR.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLCoU-without-NeedR.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLCoU-without-NeedR.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLCoU-without-PinQ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLCoU-without-PinQ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLCoU-without-PinQ.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLCoU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLCoU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLCoU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLCustomA.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLCustomA.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLCustomA.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLCustomA-without-A.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLCustomA-without-A.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLCustomA-without-A.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLCustomA-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLCustomA-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLCustomA-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLCustomA-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLCustomA-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLCustomA-without-PinN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLCustomA-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLCustomA-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLCustomA-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLCustomB.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLCustomB.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLCustomB.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLCustomB-without-B.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLCustomB-without-B.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLCustomB-without-B.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLCustomB-without-D.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLCustomB-without-D.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLCustomB-without-D.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLCustomB-without-PinQ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLCustomB-without-PinQ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLCustomB-without-PinQ.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLCustomB-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLCustomB-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLCustomB-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLDateA.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLDateA.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLDateA.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLDateA-without-A.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLDateA-without-A.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLDateA-without-A.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLDateA-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLDateA-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLDateA-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLDateA-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLDateA-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLDateA-without-PinN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLDateA-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLDateA-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLDateA-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLDateB.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLDateB.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLDateB.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLDateB-without-B.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLDateB-without-B.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLDateB-without-B.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLDateB-without-D.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLDateB-without-D.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLDateB-without-D.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLDateB-without-PinQ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLDateB-without-PinQ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLDateB-without-PinQ.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLDateB-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLDateB-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLDateB-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLDateTimeA.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLDateTimeA.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLDateTimeA.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLDateTimeA-without-A.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLDateTimeA-without-A.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLDateTimeA-without-A.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLDateTimeA-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLDateTimeA-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLDateTimeA-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLDateTimeA-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLDateTimeA-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLDateTimeA-without-PinN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLDateTimeA-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLDateTimeA-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLDateTimeA-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLDateTimeB.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLDateTimeB.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLDateTimeB.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLDateTimeB-without-B.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLDateTimeB-without-B.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLDateTimeB-without-B.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLDateTimeB-without-D.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLDateTimeB-without-D.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLDateTimeB-without-D.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLDateTimeB-without-PinQ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLDateTimeB-without-PinQ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLDateTimeB-without-PinQ.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLDateTimeB-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLDateTimeB-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLDateTimeB-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLFragA.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLFragA.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLFragA.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLFragA-without-A.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLFragA-without-A.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLFragA-without-A.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLFragA-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLFragA-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLFragA-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLFragA-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLFragA-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLFragA-without-PinN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLFragA-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLFragA-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLFragA-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLFragB.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLFragB.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLFragB.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLFragB-without-B.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLFragB-without-B.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLFragB-without-B.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLFragB-without-D.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLFragB-without-D.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLFragB-without-D.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLFragB-without-PinQ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLFragB-without-PinQ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLFragB-without-PinQ.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLFragB-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLFragB-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLFragB-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLLzA.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLLzA.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLLzA.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLLzA-without-A.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLLzA-without-A.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLLzA-without-A.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLLzA-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLLzA-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLLzA-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLLzA-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLLzA-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLLzA-without-PinN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLLzA-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLLzA-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLLzA-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLLzB.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLLzB.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLLzB.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLLzB-without-B.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLLzB-without-B.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLLzB-without-B.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLLzB-without-D.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLLzB-without-D.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLLzB-without-D.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLLzB-without-PinQ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLLzB-without-PinQ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLLzB-without-PinQ.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLLzB-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLLzB-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLLzB-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLRangeA.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLRangeA.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLRangeA.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLRangeA-without-A.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLRangeA-without-A.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLRangeA-without-A.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLRangeA-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLRangeA-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLRangeA-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLRangeA-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLRangeA-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLRangeA-without-PinN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLRangeA-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLRangeA-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLRangeA-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLRangeB.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLRangeB.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLRangeB.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLRangeB-without-B.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLRangeB-without-B.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLRangeB-without-B.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLRangeB-without-D.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLRangeB-without-D.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLRangeB-without-D.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLRangeB-without-PinQ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLRangeB-without-PinQ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLRangeB-without-PinQ.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLRangeB-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLRangeB-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLRangeB-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLTimeA.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLTimeA.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLTimeA.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLTimeA-without-A.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLTimeA-without-A.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLTimeA-without-A.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLTimeA-without-C.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLTimeA-without-C.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLTimeA-without-C.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLTimeA-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLTimeA-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLTimeA-without-PinN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLTimeA-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLTimeA-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLTimeA-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLTimeB.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLTimeB.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLTimeB.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLTimeB-without-B.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLTimeB-without-B.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLTimeB-without-B.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLTimeB-without-D.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLTimeB-without-D.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLTimeB-without-D.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLTimeB-without-PinQ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLTimeB-without-PinQ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLTimeB-without-PinQ.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLTimeB-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/request-KLTimeB-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/artifact-KLTimeB-without-ZOff.json" } ]

/-- Each control rejects every row, the `B` controls' because a no-match fires `!= 5` and `KLCoU`'s because the coinciding
spelling selects, and each single removal accepts a row; `KLLzB`'s `Q` of `007` selects the row keyed `7`. -/
example : captures.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("empty", ["C"], true), ("z", ["ZOff"], true), ("hit5", ["A"], true), ("hit6", ["PinN"], true), ("bare", ["C"], true)],
      [("empty", ["C"], true), ("z", ["ZOff"], true), ("hit5", [], true), ("hit6", ["PinN"], true), ("bare", ["C"], true)],
      [("empty", [], true), ("z", ["ZOff"], true), ("hit5", ["A"], true), ("hit6", ["PinN"], true), ("bare", [], true)],
      [("empty", ["C"], true), ("z", ["ZOff"], true), ("hit5", ["A"], true), ("hit6", [], true), ("bare", ["C"], true)],
      [("empty", ["C"], true), ("z", [], true), ("hit5", ["A"], true), ("hit6", ["PinN"], true), ("bare", ["C"], true)],
      [("empty", ["PinQ"], true), ("z", ["ZOff"], true), ("q", ["B"], true), ("hit", ["D"], true), ("qother", ["PinQ"], true)],
      [("empty", ["PinQ"], true), ("z", ["ZOff"], true), ("q", [], true), ("hit", ["D"], true), ("qother", ["PinQ"], true)],
      [("empty", ["PinQ"], true), ("z", ["ZOff"], true), ("q", ["B"], true), ("hit", [], true), ("qother", ["PinQ"], true)],
      [("empty", [], true), ("z", ["ZOff"], true), ("q", ["B"], true), ("hit", ["D"], true), ("qother", [], true)],
      [("empty", ["PinQ"], true), ("z", [], true), ("q", ["B"], true), ("hit", ["D"], true), ("qother", ["PinQ"], true)],
      [("empty", ["C"], true), ("z", ["ZOff"], true), ("hit5", ["A"], true), ("hit6", ["PinN"], true), ("bare", ["C"], true)],
      [("empty", ["C"], true), ("z", ["ZOff"], true), ("hit5", [], true), ("hit6", ["PinN"], true), ("bare", ["C"], true)],
      [("empty", [], true), ("z", ["ZOff"], true), ("hit5", ["A"], true), ("hit6", ["PinN"], true), ("bare", [], true)],
      [("empty", ["C"], true), ("z", ["ZOff"], true), ("hit5", ["A"], true), ("hit6", [], true), ("bare", ["C"], true)],
      [("empty", ["C"], true), ("z", [], true), ("hit5", ["A"], true), ("hit6", ["PinN"], true), ("bare", ["C"], true)],
      [("empty", ["PinQ"], true), ("z", ["ZOff"], true), ("q", ["B"], true), ("hit", ["D"], true), ("qother", ["PinQ"], true)],
      [("empty", ["PinQ"], true), ("z", ["ZOff"], true), ("q", [], true), ("hit", ["D"], true), ("qother", ["PinQ"], true)],
      [("empty", ["PinQ"], true), ("z", ["ZOff"], true), ("q", ["B"], true), ("hit", [], true), ("qother", ["PinQ"], true)],
      [("empty", [], true), ("z", ["ZOff"], true), ("q", ["B"], true), ("hit", ["D"], true), ("qother", [], true)],
      [("empty", ["PinQ"], true), ("z", [], true), ("q", ["B"], true), ("hit", ["D"], true), ("qother", ["PinQ"], true)],
      [("empty", ["NeedR", "PinQ"], true), ("z", ["ZOff"], true), ("sameText", ["J"], true), ("noQ", ["PinQ"], true), ("sameDate", ["PinQ"], true), ("noRow", ["NeedR"], true)],
      [("empty", ["NeedR", "PinQ"], true), ("z", ["ZOff"], true), ("sameText", [], true), ("noQ", ["PinQ"], true), ("sameDate", ["PinQ"], true), ("noRow", ["NeedR"], true)],
      [("empty", ["PinQ"], true), ("z", ["ZOff"], true), ("sameText", ["J"], true), ("noQ", ["PinQ"], true), ("sameDate", ["PinQ"], true), ("noRow", [], true)],
      [("empty", ["NeedR"], true), ("z", ["ZOff"], true), ("sameText", ["J"], true), ("noQ", [], true), ("sameDate", [], true), ("noRow", ["NeedR"], true)],
      [("empty", ["NeedR", "PinQ"], true), ("z", [], true), ("sameText", ["J"], true), ("noQ", ["PinQ"], true), ("sameDate", ["PinQ"], true), ("noRow", ["NeedR"], true)],
      [("empty", ["C"], true), ("z", ["ZOff"], true), ("hit5", ["A"], true), ("hit6", ["PinN"], true), ("bare", ["C"], true)],
      [("empty", ["C"], true), ("z", ["ZOff"], true), ("hit5", [], true), ("hit6", ["PinN"], true), ("bare", ["C"], true)],
      [("empty", [], true), ("z", ["ZOff"], true), ("hit5", ["A"], true), ("hit6", ["PinN"], true), ("bare", [], true)],
      [("empty", ["C"], true), ("z", ["ZOff"], true), ("hit5", ["A"], true), ("hit6", [], true), ("bare", ["C"], true)],
      [("empty", ["C"], true), ("z", [], true), ("hit5", ["A"], true), ("hit6", ["PinN"], true), ("bare", ["C"], true)],
      [("empty", ["PinQ"], true), ("z", ["ZOff"], true), ("q", ["B"], true), ("hit", ["D"], true), ("qother", ["PinQ"], true)],
      [("empty", ["PinQ"], true), ("z", ["ZOff"], true), ("q", [], true), ("hit", ["D"], true), ("qother", ["PinQ"], true)],
      [("empty", ["PinQ"], true), ("z", ["ZOff"], true), ("q", ["B"], true), ("hit", [], true), ("qother", ["PinQ"], true)],
      [("empty", [], true), ("z", ["ZOff"], true), ("q", ["B"], true), ("hit", ["D"], true), ("qother", [], true)],
      [("empty", ["PinQ"], true), ("z", [], true), ("q", ["B"], true), ("hit", ["D"], true), ("qother", ["PinQ"], true)],
      [("empty", ["C"], true), ("z", ["ZOff"], true), ("hit5", ["A"], true), ("hit6", ["PinN"], true), ("bare", ["C"], true)],
      [("empty", ["C"], true), ("z", ["ZOff"], true), ("hit5", [], true), ("hit6", ["PinN"], true), ("bare", ["C"], true)],
      [("empty", [], true), ("z", ["ZOff"], true), ("hit5", ["A"], true), ("hit6", ["PinN"], true), ("bare", [], true)],
      [("empty", ["C"], true), ("z", ["ZOff"], true), ("hit5", ["A"], true), ("hit6", [], true), ("bare", ["C"], true)],
      [("empty", ["C"], true), ("z", [], true), ("hit5", ["A"], true), ("hit6", ["PinN"], true), ("bare", ["C"], true)],
      [("empty", ["PinQ"], true), ("z", ["ZOff"], true), ("q", ["B"], true), ("hit", ["D"], true), ("qother", ["PinQ"], true)],
      [("empty", ["PinQ"], true), ("z", ["ZOff"], true), ("q", [], true), ("hit", ["D"], true), ("qother", ["PinQ"], true)],
      [("empty", ["PinQ"], true), ("z", ["ZOff"], true), ("q", ["B"], true), ("hit", [], true), ("qother", ["PinQ"], true)],
      [("empty", [], true), ("z", ["ZOff"], true), ("q", ["B"], true), ("hit", ["D"], true), ("qother", [], true)],
      [("empty", ["PinQ"], true), ("z", [], true), ("q", ["B"], true), ("hit", ["D"], true), ("qother", ["PinQ"], true)],
      [("empty", ["C"], true), ("z", ["ZOff"], true), ("hit5", ["A"], true), ("hit6", ["PinN"], true), ("bare", ["C"], true)],
      [("empty", ["C"], true), ("z", ["ZOff"], true), ("hit5", [], true), ("hit6", ["PinN"], true), ("bare", ["C"], true)],
      [("empty", [], true), ("z", ["ZOff"], true), ("hit5", ["A"], true), ("hit6", ["PinN"], true), ("bare", [], true)],
      [("empty", ["C"], true), ("z", ["ZOff"], true), ("hit5", ["A"], true), ("hit6", [], true), ("bare", ["C"], true)],
      [("empty", ["C"], true), ("z", [], true), ("hit5", ["A"], true), ("hit6", ["PinN"], true), ("bare", ["C"], true)],
      [("empty", ["PinQ"], true), ("z", ["ZOff"], true), ("q", ["B"], true), ("hit", ["D"], true), ("qother", ["PinQ"], true)],
      [("empty", ["PinQ"], true), ("z", ["ZOff"], true), ("q", [], true), ("hit", ["D"], true), ("qother", ["PinQ"], true)],
      [("empty", ["PinQ"], true), ("z", ["ZOff"], true), ("q", ["B"], true), ("hit", [], true), ("qother", ["PinQ"], true)],
      [("empty", [], true), ("z", ["ZOff"], true), ("q", ["B"], true), ("hit", ["D"], true), ("qother", [], true)],
      [("empty", ["PinQ"], true), ("z", [], true), ("q", ["B"], true), ("hit", ["D"], true), ("qother", ["PinQ"], true)],
      [("empty", ["C"], true), ("z", ["ZOff"], true), ("hit5", ["A"], true), ("hit6", ["PinN"], true), ("bare", ["C"], true)],
      [("empty", ["C"], true), ("z", ["ZOff"], true), ("hit5", [], true), ("hit6", ["PinN"], true), ("bare", ["C"], true)],
      [("empty", [], true), ("z", ["ZOff"], true), ("hit5", ["A"], true), ("hit6", ["PinN"], true), ("bare", [], true)],
      [("empty", ["C"], true), ("z", ["ZOff"], true), ("hit5", ["A"], true), ("hit6", [], true), ("bare", ["C"], true)],
      [("empty", ["C"], true), ("z", [], true), ("hit5", ["A"], true), ("hit6", ["PinN"], true), ("bare", ["C"], true)],
      [("empty", ["PinQ"], true), ("z", ["ZOff"], true), ("q", ["B"], true), ("hit", ["D"], true), ("qother", ["PinQ"], true)],
      [("empty", ["PinQ"], true), ("z", ["ZOff"], true), ("q", [], true), ("hit", ["D"], true), ("qother", ["PinQ"], true)],
      [("empty", ["PinQ"], true), ("z", ["ZOff"], true), ("q", ["B"], true), ("hit", [], true), ("qother", ["PinQ"], true)],
      [("empty", [], true), ("z", ["ZOff"], true), ("q", ["B"], true), ("hit", ["D"], true), ("qother", [], true)],
      [("empty", ["PinQ"], true), ("z", [], true), ("q", ["B"], true), ("hit", ["D"], true), ("qother", ["PinQ"], true)],
      [("empty", ["C"], true), ("z", ["ZOff"], true), ("hit5", ["A"], true), ("hit6", ["PinN"], true), ("bare", ["C"], true)],
      [("empty", ["C"], true), ("z", ["ZOff"], true), ("hit5", [], true), ("hit6", ["PinN"], true), ("bare", ["C"], true)],
      [("empty", [], true), ("z", ["ZOff"], true), ("hit5", ["A"], true), ("hit6", ["PinN"], true), ("bare", [], true)],
      [("empty", ["C"], true), ("z", ["ZOff"], true), ("hit5", ["A"], true), ("hit6", [], true), ("bare", ["C"], true)],
      [("empty", ["C"], true), ("z", [], true), ("hit5", ["A"], true), ("hit6", ["PinN"], true), ("bare", ["C"], true)],
      [("empty", ["PinQ"], true), ("z", ["ZOff"], true), ("q", ["B"], true), ("hit", ["D"], true), ("qother", ["PinQ"], true), ("qlz", ["D"], true)],
      [("empty", ["PinQ"], true), ("z", ["ZOff"], true), ("q", [], true), ("hit", ["D"], true), ("qother", ["PinQ"], true), ("qlz", ["D"], true)],
      [("empty", ["PinQ"], true), ("z", ["ZOff"], true), ("q", ["B"], true), ("hit", [], true), ("qother", ["PinQ"], true), ("qlz", [], true)],
      [("empty", [], true), ("z", ["ZOff"], true), ("q", ["B"], true), ("hit", ["D"], true), ("qother", [], true), ("qlz", ["D"], true)],
      [("empty", ["PinQ"], true), ("z", [], true), ("q", ["B"], true), ("hit", ["D"], true), ("qother", ["PinQ"], true), ("qlz", ["D"], true)],
      [("empty", ["C"], true), ("z", ["ZOff"], true), ("hit5", ["A"], true), ("hit6", ["PinN"], true), ("bare", ["C"], true)],
      [("empty", ["C"], true), ("z", ["ZOff"], true), ("hit5", [], true), ("hit6", ["PinN"], true), ("bare", ["C"], true)],
      [("empty", [], true), ("z", ["ZOff"], true), ("hit5", ["A"], true), ("hit6", ["PinN"], true), ("bare", [], true)],
      [("empty", ["C"], true), ("z", ["ZOff"], true), ("hit5", ["A"], true), ("hit6", [], true), ("bare", ["C"], true)],
      [("empty", ["C"], true), ("z", [], true), ("hit5", ["A"], true), ("hit6", ["PinN"], true), ("bare", ["C"], true)],
      [("empty", ["PinQ"], true), ("z", ["ZOff"], true), ("q", ["B"], true), ("hit", ["D"], true), ("qother", ["PinQ"], true)],
      [("empty", ["PinQ"], true), ("z", ["ZOff"], true), ("q", [], true), ("hit", ["D"], true), ("qother", ["PinQ"], true)],
      [("empty", ["PinQ"], true), ("z", ["ZOff"], true), ("q", ["B"], true), ("hit", [], true), ("qother", ["PinQ"], true)],
      [("empty", [], true), ("z", ["ZOff"], true), ("q", ["B"], true), ("hit", ["D"], true), ("qother", [], true)],
      [("empty", ["PinQ"], true), ("z", [], true), ("q", ["B"], true), ("hit", ["D"], true), ("qother", ["PinQ"], true)],
      [("empty", ["C"], true), ("z", ["ZOff"], true), ("hit5", ["A"], true), ("hit6", ["PinN"], true), ("bare", ["C"], true)],
      [("empty", ["C"], true), ("z", ["ZOff"], true), ("hit5", [], true), ("hit6", ["PinN"], true), ("bare", ["C"], true)],
      [("empty", [], true), ("z", ["ZOff"], true), ("hit5", ["A"], true), ("hit6", ["PinN"], true), ("bare", [], true)],
      [("empty", ["C"], true), ("z", ["ZOff"], true), ("hit5", ["A"], true), ("hit6", [], true), ("bare", ["C"], true)],
      [("empty", ["C"], true), ("z", [], true), ("hit5", ["A"], true), ("hit6", ["PinN"], true), ("bare", ["C"], true)],
      [("empty", ["PinQ"], true), ("z", ["ZOff"], true), ("q", ["B"], true), ("hit", ["D"], true), ("qother", ["PinQ"], true)],
      [("empty", ["PinQ"], true), ("z", ["ZOff"], true), ("q", [], true), ("hit", ["D"], true), ("qother", ["PinQ"], true)],
      [("empty", ["PinQ"], true), ("z", ["ZOff"], true), ("q", ["B"], true), ("hit", [], true), ("qother", ["PinQ"], true)],
      [("empty", [], true), ("z", ["ZOff"], true), ("q", ["B"], true), ("hit", ["D"], true), ("qother", [], true)],
      [("empty", ["PinQ"], true), ("z", [], true), ("q", ["B"], true), ("hit", ["D"], true), ("qother", ["PinQ"], true)]] := by
  native_decide

example : captures.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

end A12Kernel.Dm.IndexKeyedKindLeafControlLocks
