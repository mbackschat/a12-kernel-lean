module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes
public import A12Kernel.Reference.Dm.CheckOnlyClasses
public meta import A12Kernel.Reference.Dm.CheckOnlyClasses

@[expose] public section

/-! # FC3c's keyed reads of a nomination below fixed groups

The [depth capture](../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/MANIFEST.sha256) nominates, below a non-repeatable root `P` holding a String `Z` and a String
`Q`, either a repeatable `R` inside a fixed `C`, a repeatable `R` inside a fixed `D` inside `C`, or a fixed `F` inside
`C`, each indexed by its String `K` and holding a Number `N` and a String `V`. Its rules read the nomination keyed `"a"`
or by `Q` in a value comparison, a field presence and a group presence, declared in `P`, in `C` or in the nominated
group itself; every rule reports on `Z`. Its controls force each read with pins and presence rules; `ZOff` forbids `Z`.

Each row's Kernel codes are compared with Lean's formal findings, the index preliminary's generated
findings and the authored rules' messages, and its acceptance under both relations with
`sampleAcceptance`'s. -/

namespace A12Kernel.Dm.IndexKeyedDepthLocks

open Lean CaptureCodes CheckOnlyClasses

private def captures : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDRVal.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDRVal.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDRVal.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDRNotF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDRNotF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDRNotF.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDRGNot.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDRGNot.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDRGNot.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDRQ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDRQ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDRQ.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDRInC.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDRInC.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDRInC.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDRInG.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDRInG.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDRInG.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDDVal.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDDVal.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDDVal.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDDNotF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDDNotF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDDNotF.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDDGNot.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDDGNot.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDDGNot.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDDQ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDDQ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDDQ.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDDInC.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDDInC.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDDInC.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDDInG.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDDInG.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDDInG.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDFVal.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDFVal.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDFVal.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDFNotF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDFNotF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDFNotF.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDFGNot.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDFGNot.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDFGNot.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDFQ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDFQ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDFQ.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDFInC.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDFInC.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDFInC.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDFInG.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDFInG.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDFInG.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDRValU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDRValU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDRValU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDRValU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDRValU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDRValU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDRValU-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDRValU-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDRValU-without-PinN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDRValU-without-Cn.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDRValU-without-Cn.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDRValU-without-Cn.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDRValU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDRValU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDRValU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDRInGU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDRInGU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDRInGU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDRInGU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDRInGU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDRInGU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDRInGU-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDRInGU-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDRInGU-without-PinN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDRInGU-without-Cn.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDRInGU-without-Cn.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDRInGU-without-Cn.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDRInGU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDRInGU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDRInGU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDRGU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDRGU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDRGU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDRGU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDRGU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDRGU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDRGU-without-GF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDRGU-without-GF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDRGU-without-GF.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDRGU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDRGU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDRGU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDRQU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDRQU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDRQU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDRQU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDRQU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDRQU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDRQU-without-PinQ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDRQU-without-PinQ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDRQU-without-PinQ.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDRQU-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDRQU-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDRQU-without-PinN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDRQU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDRQU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDRQU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDDValU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDDValU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDDValU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDDValU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDDValU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDDValU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDDValU-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDDValU-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDDValU-without-PinN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDDValU-without-Cn.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDDValU-without-Cn.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDDValU-without-Cn.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDDValU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDDValU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDDValU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDDInGU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDDInGU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDDInGU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDDInGU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDDInGU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDDInGU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDDInGU-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDDInGU-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDDInGU-without-PinN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDDInGU-without-Cn.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDDInGU-without-Cn.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDDInGU-without-Cn.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDDInGU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDDInGU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDDInGU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDDGU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDDGU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDDGU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDDGU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDDGU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDDGU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDDGU-without-GF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDDGU-without-GF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDDGU-without-GF.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDDGU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDDGU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDDGU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDDQU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDDQU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDDQU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDDQU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDDQU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDDQU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDDQU-without-PinQ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDDQU-without-PinQ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDDQU-without-PinQ.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDDQU-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDDQU-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDDQU-without-PinN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDDQU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDDQU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDDQU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDFValU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDFValU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDFValU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDFValU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDFValU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDFValU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDFValU-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDFValU-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDFValU-without-PinN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDFValU-without-Cn.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDFValU-without-Cn.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDFValU-without-Cn.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDFValU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDFValU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDFValU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDFInGU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDFInGU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDFInGU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDFInGU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDFInGU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDFInGU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDFInGU-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDFInGU-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDFInGU-without-PinN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDFInGU-without-Cn.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDFInGU-without-Cn.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDFInGU-without-Cn.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDFInGU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDFInGU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDFInGU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDFGU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDFGU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDFGU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDFGU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDFGU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDFGU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDFGU-without-GF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDFGU-without-GF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDFGU-without-GF.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDFGU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDFGU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDFGU-without-ZOff.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDFQU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDFQU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDFQU.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDFQU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDFQU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDFQU-without-J.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDFQU-without-PinQ.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDFQU-without-PinQ.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDFQU-without-PinQ.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDFQU-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDFQU-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDFQU-without-PinN.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDFQU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/request-KDFQU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/artifact-KDFQU-without-ZOff.json" } ]

/-- A keyed read of a nomination below fixed groups selects as one directly below the root does: a key no row carries,
an unmatched `Q`, an absent and a present-empty `C` select nothing, so only the negations fire, over a root holding
nothing too, and a duplicated key draws only its `uniqueIndex` findings; a rule declared in `C` or in the nominated
group reads it alike; each control rejects every row, and each removal accepts the rows only that rule rejects. -/
example : captures.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("empty", [], true), ("full", ["J"], true), ("other", [], true), ("onlyKey", [], true), ("noMatch", [], true), ("cEmpty", [], true), ("qOther", ["J"], true), ("dup", ["uniqueIndex", "uniqueIndex"], true)],
      [("empty", ["J"], true), ("full", [], true), ("other", ["J"], true), ("onlyKey", ["J"], true), ("noMatch", ["J"], true), ("cEmpty", ["J"], true), ("qOther", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true)],
      [("empty", ["J"], true), ("full", [], true), ("other", [], true), ("onlyKey", [], true), ("noMatch", ["J"], true), ("cEmpty", ["J"], true), ("qOther", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true)],
      [("empty", [], true), ("full", ["J"], true), ("other", [], true), ("onlyKey", [], true), ("noMatch", [], true), ("cEmpty", [], true), ("qOther", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true)],
      [("empty", [], true), ("full", ["J"], true), ("other", [], true), ("onlyKey", [], true), ("noMatch", [], true), ("cEmpty", [], true), ("qOther", ["J"], true), ("dup", ["uniqueIndex", "uniqueIndex"], true)],
      [("empty", [], true), ("full", ["J"], true), ("other", [], true), ("onlyKey", [], true), ("noMatch", [], true), ("cEmpty", [], true), ("qOther", ["J"], true), ("dup", ["uniqueIndex", "uniqueIndex"], true)],
      [("empty", [], true), ("full", ["J"], true), ("other", [], true), ("onlyKey", [], true), ("noMatch", [], true), ("cEmpty", [], true), ("qOther", ["J"], true), ("dup", ["uniqueIndex", "uniqueIndex"], true)],
      [("empty", ["J"], true), ("full", [], true), ("other", ["J"], true), ("onlyKey", ["J"], true), ("noMatch", ["J"], true), ("cEmpty", ["J"], true), ("qOther", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true)],
      [("empty", ["J"], true), ("full", [], true), ("other", [], true), ("onlyKey", [], true), ("noMatch", ["J"], true), ("cEmpty", ["J"], true), ("qOther", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true)],
      [("empty", [], true), ("full", ["J"], true), ("other", [], true), ("onlyKey", [], true), ("noMatch", [], true), ("cEmpty", [], true), ("qOther", [], true), ("dup", ["uniqueIndex", "uniqueIndex"], true)],
      [("empty", [], true), ("full", ["J"], true), ("other", [], true), ("onlyKey", [], true), ("noMatch", [], true), ("cEmpty", [], true), ("qOther", ["J"], true), ("dup", ["uniqueIndex", "uniqueIndex"], true)],
      [("empty", [], true), ("full", ["J"], true), ("other", [], true), ("onlyKey", [], true), ("noMatch", [], true), ("cEmpty", [], true), ("qOther", ["J"], true), ("dup", ["uniqueIndex", "uniqueIndex"], true)],
      [("empty", [], true), ("full", ["J"], true), ("other", [], true), ("onlyKey", [], true), ("noMatch", [], true), ("cEmpty", [], true), ("qOther", ["J"], true)],
      [("empty", ["J"], true), ("full", [], true), ("other", ["J"], true), ("onlyKey", ["J"], true), ("noMatch", ["J"], true), ("cEmpty", ["J"], true), ("qOther", [], true)],
      [("empty", ["J"], true), ("full", [], true), ("other", [], true), ("onlyKey", [], true), ("noMatch", ["J"], true), ("cEmpty", ["J"], true), ("qOther", [], true)],
      [("empty", [], true), ("full", ["J"], true), ("other", [], true), ("onlyKey", [], true), ("noMatch", [], true), ("cEmpty", [], true), ("qOther", [], true)],
      [("empty", [], true), ("full", ["J"], true), ("other", [], true), ("onlyKey", [], true), ("noMatch", [], true), ("cEmpty", [], true), ("qOther", ["J"], true)],
      [("empty", [], true), ("full", ["J"], true), ("other", [], true), ("onlyKey", [], true), ("noMatch", [], true), ("cEmpty", [], true), ("qOther", ["J"], true)],
      [("empty", ["Cn"], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["Cn"], true), ("forJ", [], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["Cn"], true), ("forJ", ["J"], true), ("forPinN", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["Cn"], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", [], true)],
      [("empty", ["Cn"], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["Cn"], true), ("forJ", [], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["Cn"], true), ("forJ", ["J"], true), ("forPinN", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["Cn"], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", [], true)],
      [("empty", ["J"], true), ("forGF", ["GF"], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forGF", ["GF"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["J"], true), ("forGF", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["J"], true), ("forGF", ["GF"], true), ("forZOff", [], true)],
      [("empty", ["PinQ"], true), ("forJ", ["J"], true), ("forPinQ", ["PinQ"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["PinQ"], true), ("forJ", [], true), ("forPinQ", ["PinQ"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forPinQ", [], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["PinQ"], true), ("forJ", ["J"], true), ("forPinQ", ["PinQ"], true), ("forPinN", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["PinQ"], true), ("forJ", ["J"], true), ("forPinQ", ["PinQ"], true), ("forPinN", ["PinN"], true), ("forZOff", [], true)],
      [("empty", ["Cn"], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["Cn"], true), ("forJ", [], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["Cn"], true), ("forJ", ["J"], true), ("forPinN", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["Cn"], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", [], true)],
      [("empty", ["Cn"], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["Cn"], true), ("forJ", [], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["Cn"], true), ("forJ", ["J"], true), ("forPinN", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["Cn"], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", [], true)],
      [("empty", ["J"], true), ("forGF", ["GF"], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forGF", ["GF"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["J"], true), ("forGF", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["J"], true), ("forGF", ["GF"], true), ("forZOff", [], true)],
      [("empty", ["PinQ"], true), ("forJ", ["J"], true), ("forPinQ", ["PinQ"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["PinQ"], true), ("forJ", [], true), ("forPinQ", ["PinQ"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forPinQ", [], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["PinQ"], true), ("forJ", ["J"], true), ("forPinQ", ["PinQ"], true), ("forPinN", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["PinQ"], true), ("forJ", ["J"], true), ("forPinQ", ["PinQ"], true), ("forPinN", ["PinN"], true), ("forZOff", [], true)],
      [("empty", ["Cn"], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["Cn"], true), ("forJ", [], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["Cn"], true), ("forJ", ["J"], true), ("forPinN", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["Cn"], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", [], true)],
      [("empty", ["Cn"], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["Cn"], true), ("forJ", [], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["Cn"], true), ("forJ", ["J"], true), ("forPinN", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["Cn"], true), ("forJ", ["J"], true), ("forPinN", ["PinN"], true), ("forZOff", [], true)],
      [("empty", ["J"], true), ("forGF", ["GF"], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forGF", ["GF"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["J"], true), ("forGF", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["J"], true), ("forGF", ["GF"], true), ("forZOff", [], true)],
      [("empty", ["PinQ"], true), ("forJ", ["J"], true), ("forPinQ", ["PinQ"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["PinQ"], true), ("forJ", [], true), ("forPinQ", ["PinQ"], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", [], true), ("forJ", ["J"], true), ("forPinQ", [], true), ("forPinN", ["PinN"], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["PinQ"], true), ("forJ", ["J"], true), ("forPinQ", ["PinQ"], true), ("forPinN", [], true), ("forZOff", ["ZOff"], true)],
      [("empty", ["PinQ"], true), ("forJ", ["J"], true), ("forPinQ", ["PinQ"], true), ("forPinN", ["PinN"], true), ("forZOff", [], true)]] := by
  native_decide

example : captures.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

private def modelCheck : String := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/model-check.json"

private def checkOnly : List (String × String) := [
  ("KDRValU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDRValU-without-Idx.json"),
  ("KDRInGU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDRInGU-without-Idx.json"),
  ("KDRGU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDRGU-without-Idx.json"),
  ("KDRQU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDRQU-without-Idx.json"),
  ("KDDValU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDDValU-without-Idx.json"),
  ("KDDInGU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDDInGU-without-Idx.json"),
  ("KDDGU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDDGU-without-Idx.json"),
  ("KDDQU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDDQU-without-Idx.json"),
  ("KDFValU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDFValU-without-Idx.json"),
  ("KDFInGU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDFInGU-without-Idx.json"),
  ("KDFGU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDFGU-without-Idx.json"),
  ("KDFQU-without-Idx", include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-depth-2026-12-02/KDFQU-without-Idx.json")]

/-- Removing the index declaration draws `MVK_NO_INDEX_FIELD` once per rule holding a keyed read. -/
example : classesAgree modelCheck checkOnly = some (12, true) := by
  native_decide

end A12Kernel.Dm.IndexKeyedDepthLocks
