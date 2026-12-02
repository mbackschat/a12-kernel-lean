module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # Enumeration, Boolean, Date, `Length` and value-list leaves across a keyed join

The [capture](../../../evidence/kernel-31.3.1/captures/fc3c-join-other-leaves-2026-12-02/MANIFEST.sha256) gives the
[leaf capture](../../../evidence/kernel-31.3.1/captures/fc3c-join-leaves-2026-11-20/MANIFEST.sha256)'s String-keyed
siblings `R1` and `R2` an Enumeration `E` over `A` and `B`, a Boolean `B` and a Date `D` at
`yyyy-MM-dd` each, and declares one rule in `R1` per model: `E` compared with the partner's by `==` and
`!=`, `B` by `==`, `D` by `<` and `==`, `Length(V) > Length(/P/R2/V)`, and
`FieldFilled(V) And FieldValueIncludedInValueList(/P/R2/V, "ab", "x")`. Its five rows pair the two sides
with values that decide each leaf one way, then the other, give the partner or the error side only its key,
and key the partner apart, so each side is visited unmatched.

Each row's Kernel codes are compared with Lean's, and its acceptance under both relations with
`sampleAcceptance`'s. -/

namespace A12Kernel.Dm.IndexJoinLeafLocks

open Lean CaptureCodes

private def leaves : List Capture :=
  [
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-leaves-2026-12-02/JLEnEq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-leaves-2026-12-02/request-JLEnEq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-leaves-2026-12-02/artifact-JLEnEq.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-leaves-2026-12-02/JLEnNe.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-leaves-2026-12-02/request-JLEnNe.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-leaves-2026-12-02/artifact-JLEnNe.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-leaves-2026-12-02/JLBoEq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-leaves-2026-12-02/request-JLBoEq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-leaves-2026-12-02/artifact-JLBoEq.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-leaves-2026-12-02/JLDaLt.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-leaves-2026-12-02/request-JLDaLt.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-leaves-2026-12-02/artifact-JLDaLt.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-leaves-2026-12-02/JLDaEq.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-leaves-2026-12-02/request-JLDaEq.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-leaves-2026-12-02/artifact-JLDaEq.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-leaves-2026-12-02/JLLen.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-leaves-2026-12-02/request-JLLen.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-leaves-2026-12-02/artifact-JLLen.json" },
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-leaves-2026-12-02/JLList.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-leaves-2026-12-02/request-JLList.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc3c-join-other-leaves-2026-12-02/artifact-JLList.json" } ]

/-- A value comparison of an Enumeration, Boolean or Date pair fires only on a matched pair its values
decide, never against an empty or unmatched side; a `Length` reads an empty or unmatched partner as length
`0`, so it fires there; a value list over the partner fires only on a matched partner holding a listed
value. -/
example : leaves.mapM (fun c => (codeRows c).map (·.map fun (n, k, l) => (n, k, k == l))) =
    some [
      [("match", ["JLEnEq"], true), ("differ", [], true), ("partnerEmpty", [], true), ("errorEmpty", [], true), ("unmatched", [], true)],
      [("match", [], true), ("differ", ["JLEnNe"], true), ("partnerEmpty", [], true), ("errorEmpty", [], true), ("unmatched", [], true)],
      [("match", ["JLBoEq"], true), ("differ", [], true), ("partnerEmpty", [], true), ("errorEmpty", [], true), ("unmatched", [], true)],
      [("match", ["JLDaLt"], true), ("differ", [], true), ("partnerEmpty", [], true), ("errorEmpty", [], true), ("unmatched", [], true)],
      [("match", [], true), ("differ", [], true), ("partnerEmpty", [], true), ("errorEmpty", [], true), ("unmatched", [], true)],
      [("match", ["JLLen"], true), ("differ", [], true), ("partnerEmpty", ["JLLen"], true), ("errorEmpty", [], true), ("unmatched", ["JLLen"], true)],
      [("match", ["JLList"], true), ("differ", [], true), ("partnerEmpty", [], true), ("errorEmpty", [], true), ("unmatched", [], true)]] := by
  native_decide

example : leaves.all fun c => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome := by
  native_decide

end A12Kernel.Dm.IndexJoinLeafLocks
