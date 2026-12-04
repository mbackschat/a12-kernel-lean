module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # Keyed reads beside FC3c nominations

The [capture](../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/MANIFEST.sha256) reads one nomination by a literal key, in
the value, field-presence and group-presence positions, at FC3c placements its keyed reads do not yet reach: spelled
`./K`, a repeatable group of a `repeatable siblings` or `nested` pair, a repeatable nomination beside a fixed one and a
fixed one beside a repeatable one, a repeatable root, and the non-repeatable root nominating its own key
([checkpoint](../../../docs/sources/fc3c-index-key-probes.md#src-fc3c-keyed-beside)). Every placement reads as a
nomination directly below the root does, except that a root's keyed group presence ignores its column's compromise:
`KRr2` fires `GroupFilled(/P For "a")` over a duplicated `a` and `GroupNotFilled(/P For "c")` over a column holding a
duplicate or an empty key, where `KRb2`, the same reads of a repeatable group below the root, stays silent on both, and
`KSf3` fires `GroupNotFilled(/P For "a")` over a non-repeatable root holding content but not its own key, its keyed field
reads staying UNKNOWN.

Each layout carries the depth capture's two controls, a value control and a group-presence control, with their single
removals. -/

namespace A12Kernel.Dm.IndexBesideKeyedLocks

open Lean CaptureCodes

private def readers : List (String × Capture) := [
  ("KBnRead",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KBnRead.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KBnRead.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KBnRead.json" }),
  ("KBsRead",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KBsRead.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KBsRead.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KBsRead.json" }),
  ("KPnRead",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KPnRead.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KPnRead.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KPnRead.json" }),
  ("KPsRead",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KPsRead.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KPsRead.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KPsRead.json" }),
  ("KRb2",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KRb2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KRb2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KRb2.json" }),
  ("KRr2",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KRr2.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KRr2.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KRr2.json" }),
  ("KRrRead",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KRrRead.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KRrRead.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KRrRead.json" }),
  ("KSf3",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KSf3.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KSf3.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KSf3.json" }),
  ("KSfRead",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KSfRead.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KSfRead.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KSfRead.json" }),
  ("KSpRead",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KSpRead.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KSpRead.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KSpRead.json" })]

/-- Lean's full-validation codes agree with the Kernel's on every row. -/
example : readers.all fun (_, c) => (codeRows c).any (·.all fun (_, kernel, lean) => kernel == lean) := by
  native_decide

private def controls : List (String × Capture) := [
  ("KBnGU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KBnGU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KBnGU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KBnGU.json" }),
  ("KBnGU-without-GF",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KBnGU-without-GF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KBnGU-without-GF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KBnGU-without-GF.json" }),
  ("KBnGU-without-J",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KBnGU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KBnGU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KBnGU-without-J.json" }),
  ("KBnGU-without-ZOff",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KBnGU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KBnGU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KBnGU-without-ZOff.json" }),
  ("KBnValU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KBnValU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KBnValU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KBnValU.json" }),
  ("KBnValU-without-Cn",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KBnValU-without-Cn.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KBnValU-without-Cn.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KBnValU-without-Cn.json" }),
  ("KBnValU-without-J",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KBnValU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KBnValU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KBnValU-without-J.json" }),
  ("KBnValU-without-PinN",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KBnValU-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KBnValU-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KBnValU-without-PinN.json" }),
  ("KBnValU-without-ZOff",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KBnValU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KBnValU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KBnValU-without-ZOff.json" }),
  ("KBsGU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KBsGU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KBsGU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KBsGU.json" }),
  ("KBsGU-without-GF",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KBsGU-without-GF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KBsGU-without-GF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KBsGU-without-GF.json" }),
  ("KBsGU-without-J",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KBsGU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KBsGU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KBsGU-without-J.json" }),
  ("KBsGU-without-ZOff",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KBsGU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KBsGU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KBsGU-without-ZOff.json" }),
  ("KBsValU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KBsValU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KBsValU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KBsValU.json" }),
  ("KBsValU-without-Cn",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KBsValU-without-Cn.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KBsValU-without-Cn.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KBsValU-without-Cn.json" }),
  ("KBsValU-without-J",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KBsValU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KBsValU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KBsValU-without-J.json" }),
  ("KBsValU-without-PinN",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KBsValU-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KBsValU-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KBsValU-without-PinN.json" }),
  ("KBsValU-without-ZOff",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KBsValU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KBsValU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KBsValU-without-ZOff.json" }),
  ("KPnGU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KPnGU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KPnGU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KPnGU.json" }),
  ("KPnGU-without-GF",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KPnGU-without-GF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KPnGU-without-GF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KPnGU-without-GF.json" }),
  ("KPnGU-without-J",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KPnGU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KPnGU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KPnGU-without-J.json" }),
  ("KPnGU-without-ZOff",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KPnGU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KPnGU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KPnGU-without-ZOff.json" }),
  ("KPnValU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KPnValU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KPnValU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KPnValU.json" }),
  ("KPnValU-without-Cn",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KPnValU-without-Cn.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KPnValU-without-Cn.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KPnValU-without-Cn.json" }),
  ("KPnValU-without-J",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KPnValU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KPnValU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KPnValU-without-J.json" }),
  ("KPnValU-without-PinN",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KPnValU-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KPnValU-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KPnValU-without-PinN.json" }),
  ("KPnValU-without-ZOff",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KPnValU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KPnValU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KPnValU-without-ZOff.json" }),
  ("KPsGU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KPsGU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KPsGU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KPsGU.json" }),
  ("KPsGU-without-GF",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KPsGU-without-GF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KPsGU-without-GF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KPsGU-without-GF.json" }),
  ("KPsGU-without-J",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KPsGU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KPsGU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KPsGU-without-J.json" }),
  ("KPsGU-without-ZOff",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KPsGU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KPsGU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KPsGU-without-ZOff.json" }),
  ("KPsValU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KPsValU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KPsValU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KPsValU.json" }),
  ("KPsValU-without-Cn",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KPsValU-without-Cn.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KPsValU-without-Cn.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KPsValU-without-Cn.json" }),
  ("KPsValU-without-J",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KPsValU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KPsValU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KPsValU-without-J.json" }),
  ("KPsValU-without-PinN",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KPsValU-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KPsValU-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KPsValU-without-PinN.json" }),
  ("KPsValU-without-ZOff",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KPsValU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KPsValU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KPsValU-without-ZOff.json" }),
  ("KRrGU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KRrGU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KRrGU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KRrGU.json" }),
  ("KRrGU-without-GF",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KRrGU-without-GF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KRrGU-without-GF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KRrGU-without-GF.json" }),
  ("KRrGU-without-J",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KRrGU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KRrGU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KRrGU-without-J.json" }),
  ("KRrGU-without-ZOff",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KRrGU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KRrGU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KRrGU-without-ZOff.json" }),
  ("KRrValU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KRrValU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KRrValU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KRrValU.json" }),
  ("KRrValU-without-Cn",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KRrValU-without-Cn.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KRrValU-without-Cn.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KRrValU-without-Cn.json" }),
  ("KRrValU-without-J",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KRrValU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KRrValU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KRrValU-without-J.json" }),
  ("KRrValU-without-PinN",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KRrValU-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KRrValU-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KRrValU-without-PinN.json" }),
  ("KRrValU-without-ZOff",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KRrValU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KRrValU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KRrValU-without-ZOff.json" }),
  ("KSfGU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KSfGU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KSfGU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KSfGU.json" }),
  ("KSfGU-without-GF",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KSfGU-without-GF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KSfGU-without-GF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KSfGU-without-GF.json" }),
  ("KSfGU-without-J",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KSfGU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KSfGU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KSfGU-without-J.json" }),
  ("KSfGU-without-ZOff",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KSfGU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KSfGU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KSfGU-without-ZOff.json" }),
  ("KSfValU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KSfValU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KSfValU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KSfValU.json" }),
  ("KSfValU-without-Cn",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KSfValU-without-Cn.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KSfValU-without-Cn.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KSfValU-without-Cn.json" }),
  ("KSfValU-without-J",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KSfValU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KSfValU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KSfValU-without-J.json" }),
  ("KSfValU-without-PinN",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KSfValU-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KSfValU-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KSfValU-without-PinN.json" }),
  ("KSfValU-without-ZOff",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KSfValU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KSfValU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KSfValU-without-ZOff.json" }),
  ("KSpGU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KSpGU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KSpGU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KSpGU.json" }),
  ("KSpGU-without-GF",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KSpGU-without-GF.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KSpGU-without-GF.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KSpGU-without-GF.json" }),
  ("KSpGU-without-J",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KSpGU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KSpGU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KSpGU-without-J.json" }),
  ("KSpGU-without-ZOff",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KSpGU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KSpGU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KSpGU-without-ZOff.json" }),
  ("KSpValU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KSpValU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KSpValU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KSpValU.json" }),
  ("KSpValU-without-Cn",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KSpValU-without-Cn.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KSpValU-without-Cn.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KSpValU-without-Cn.json" }),
  ("KSpValU-without-J",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KSpValU-without-J.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KSpValU-without-J.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KSpValU-without-J.json" }),
  ("KSpValU-without-PinN",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KSpValU-without-PinN.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KSpValU-without-PinN.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KSpValU-without-PinN.json" }),
  ("KSpValU-without-ZOff",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/KSpValU-without-ZOff.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/request-KSpValU-without-ZOff.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-keyed-beside-2026-12-04/artifact-KSpValU-without-ZOff.json" })]

private def accepted (name : String) : Option (List (String × Bool)) :=
  ((controls.lookup name).bind codeRows).map (·.map fun (row, kernel, _) => (row, kernel.isEmpty))

/-- Lean's codes equal the Kernel's on every control row. -/
example : controls.all fun (_, c) => (codeRows c).any (·.all fun (_, kernel, lean) => kernel == lean) := by
  native_decide

/-- Each control rejects every row, and each removal accepts the row only its member rejects, `empty` being
`Cn`'s row and the group control's `J`'s. Removing `Cn` accepts nothing outside `KSp` and `KPn`: where the root holds
something else, a clean no-match reads the fillable `0`, so `PinN`'s `!= 7` rejects it as well. -/
example : controls.all fun (name, _) =>
    match name.splitOn "-without-" with
    | [_] => (accepted name).any (·.all fun (_, ok) => !ok)
    | [base, rule] => (accepted name).any (·.all fun (row, ok) =>
        ok == ((rule != "Cn" || base.startsWith "KSp" || base.startsWith "KPn") &&
          (row == s!"for{rule}" || (row == "empty" && (rule == "Cn" || (base.endsWith "GU" && rule == "J"))))))
    | _ => false := by
  native_decide

example : controls.all fun (_, c) => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

end A12Kernel.Dm.IndexBesideKeyedLocks
