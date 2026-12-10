module

public import A12Kernel.Reference.Dm.PartialMessageCapture
public meta import A12Kernel.Reference.Dm.PartialMessageCapture

@[expose] public section

/-! # Keyed reads inside function, list and quantifier calls under a partial call against kernel 31.3.1

The [keyed-leaf forcing controls](../../../evidence/kernel-31.3.1/captures/fc10b-keyed-leaves-forcing-2026-12-10/MANIFEST.sha256) each hold one root rule `FieldFilled(V) And (L)`, `L` a tautology over a keyed read `Rows/… For "a"` inside one call, beside the required root Number `M`, `10` in every document, and the fixed group `F`, so full validation rejects every document and a partial call accepts exactly the documents whose call the relevant set leaves UNKNOWN ([checkpoint](../../../docs/sources/fc10b-partial-probes.md#src-fc10b-keyed-leaves-forcing)).

| Controls | Call | What the accepted rows show |
|---|---|---|
| LLen, LDate, LInv | `Length`, `AddDays`, `Invalid(Date(…))` | decided exactly where the keyed read is: the selected row's key and target covered, or a miss under wildcards of both |
| LSum, LMax, LCnt | `Sum`, operand-list `Max`, `NumberOfFilledFields` beside `M` | strict: a covered `M` decides nothing while the keyed operand is UNKNOWN, a count bounded by `M` included |
| LFfv, LFfvM | `FirstFilledValue` | an ordered prefix: a covered filled `M` first decides it under every set, while the keyed operand first must be decided |
| LQAny, LQAll | field quantifiers over two keyed fields | per slot: one covered target decides the call where its value settles it |
| LQGAny | group quantifiers beside `F` | the keyed group's presence is decided on a match from the key column alone and on a miss only under the column wildcards or the group, and a covered filled `F` decides the call |
-/

namespace A12Kernel.Dm.PartialKeyedLeafLocks

open CaptureCodes PartialMessageCapture

private def controls : List (String × Capture) := [
  ("LCnt",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-leaves-forcing-2026-12-10/LCnt.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-leaves-forcing-2026-12-10/request-LCnt.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-leaves-forcing-2026-12-10/artifact-LCnt.json" }),
  ("LDate",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-leaves-forcing-2026-12-10/LDate.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-leaves-forcing-2026-12-10/request-LDate.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-leaves-forcing-2026-12-10/artifact-LDate.json" }),
  ("LFfv",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-leaves-forcing-2026-12-10/LFfv.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-leaves-forcing-2026-12-10/request-LFfv.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-leaves-forcing-2026-12-10/artifact-LFfv.json" }),
  ("LFfvM",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-leaves-forcing-2026-12-10/LFfvM.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-leaves-forcing-2026-12-10/request-LFfvM.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-leaves-forcing-2026-12-10/artifact-LFfvM.json" }),
  ("LInv",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-leaves-forcing-2026-12-10/LInv.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-leaves-forcing-2026-12-10/request-LInv.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-leaves-forcing-2026-12-10/artifact-LInv.json" }),
  ("LLen",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-leaves-forcing-2026-12-10/LLen.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-leaves-forcing-2026-12-10/request-LLen.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-leaves-forcing-2026-12-10/artifact-LLen.json" }),
  ("LMax",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-leaves-forcing-2026-12-10/LMax.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-leaves-forcing-2026-12-10/request-LMax.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-leaves-forcing-2026-12-10/artifact-LMax.json" }),
  ("LQAll",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-leaves-forcing-2026-12-10/LQAll.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-leaves-forcing-2026-12-10/request-LQAll.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-leaves-forcing-2026-12-10/artifact-LQAll.json" }),
  ("LQAny",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-leaves-forcing-2026-12-10/LQAny.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-leaves-forcing-2026-12-10/request-LQAny.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-leaves-forcing-2026-12-10/artifact-LQAny.json" }),
  ("LQGAny",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-leaves-forcing-2026-12-10/LQGAny.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-leaves-forcing-2026-12-10/request-LQGAny.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-leaves-forcing-2026-12-10/artifact-LQGAny.json" }),
  ("LSum",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-leaves-forcing-2026-12-10/LSum.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-leaves-forcing-2026-12-10/request-LSum.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-keyed-leaves-forcing-2026-12-10/artifact-LSum.json" })]

/-- Lean's partial acceptance agrees with the Kernel's on every row, and exactly these rows pass. -/
example : controls.map (fun (name, c) => (name, acceptedPartial c.model c.request c.artifact)) = [
    ("LCnt", ["none-v", "none-k", "none-ks", "none-r1", "none-r12", "a-v", "a-k", "a-ks", "aE-v", "aE-k", "aE-ks", "aS-v", "aS-k", "aS-ks", "b-v", "b-k", "b-ks", "b-r1", "b-r12", "ba-v", "ba-k", "ba-ks", "ba-r1"]),
    ("LDate", ["none-v", "none-k", "none-kn", "none-ks", "none-r1", "none-r12", "a-v", "a-k", "a-kn", "a-ks", "aE-v", "aE-k", "aE-kn", "aE-ks", "aS-v", "aS-k", "aS-kn", "aS-ks", "b-v", "b-k", "b-kn", "b-ks", "b-r1", "b-r12", "ba-v", "ba-k", "ba-kn", "ba-ks", "ba-r1"]),
    ("LFfv", ["none-v", "none-k", "none-ks", "none-r1", "none-r12", "a-v", "a-k", "a-ks", "aE-v", "aE-k", "aE-ks", "aS-v", "aS-k", "aS-ks", "b-v", "b-k", "b-ks", "b-r1", "b-r12", "ba-v", "ba-k", "ba-ks", "ba-r1"]),
    ("LFfvM", []),
    ("LInv", ["none-v", "none-k", "none-kn", "none-ks", "none-r1", "none-r12", "a-v", "a-k", "a-kn", "a-ks", "aE-v", "aE-k", "aE-kn", "aE-ks", "aS-v", "aS-k", "aS-kn", "aS-ks", "b-v", "b-k", "b-kn", "b-ks", "b-r1", "b-r12", "ba-v", "ba-k", "ba-kn", "ba-ks", "ba-r1"]),
    ("LLen", ["none-v", "none-k", "none-kn", "none-r1", "none-r12", "a-v", "a-k", "a-kn", "aE-v", "aE-k", "aE-kn", "aS-v", "aS-k", "aS-kn", "b-v", "b-k", "b-kn", "b-r1", "b-r12", "ba-v", "ba-k", "ba-kn", "ba-r1"]),
    ("LMax", ["none-v", "none-k", "none-ks", "none-r1", "none-r12", "a-v", "a-k", "a-ks", "aE-v", "aE-k", "aE-ks", "aS-v", "aS-k", "aS-ks", "b-v", "b-k", "b-ks", "b-r1", "b-r12", "ba-v", "ba-k", "ba-ks", "ba-r1"]),
    ("LQAll", ["none-v", "none-k", "none-r1", "none-r12", "a-v", "a-k", "a-kn", "a-ks", "aE-v", "aE-k", "aS-v", "aS-k", "aS-ks", "b-v", "b-k", "b-r1", "b-r12", "ba-v", "ba-k", "ba-kn", "ba-ks", "ba-r1"]),
    ("LQAny", ["none-v", "none-k", "none-kn", "none-ks", "none-r1", "none-r12", "a-v", "a-k", "aE-v", "aE-k", "aE-kn", "aE-ks", "aS-v", "aS-k", "aS-kn", "b-v", "b-k", "b-kn", "b-ks", "b-r1", "b-r12", "ba-v", "ba-k", "ba-r1"]),
    ("LQGAny", ["none-v", "none-k", "none-kn", "none-ks", "none-kt", "none-g", "none-r1", "none-r12", "a-v", "aE-v", "aS-v", "b-v", "b-k", "b-kn", "b-ks", "b-kt", "b-g", "b-r1", "b-r12", "ba-v", "ba-r1", "noneF0-v", "noneF0-k", "noneF0-kn", "noneF0-ks", "noneF0-kt", "noneF0-g", "noneF0-r1", "noneF0-r12", "noneF0-vf", "noneF0-kf", "aF0-v", "aF0-vf", "bF0-v", "bF0-k", "bF0-kn", "bF0-ks", "bF0-kt", "bF0-g", "bF0-r1", "bF0-r12", "bF0-vf", "bF0-kf"]),
    ("LSum", ["none-v", "none-k", "none-ks", "none-r1", "none-r12", "a-v", "a-k", "a-ks", "aE-v", "aE-k", "aE-ks", "aS-v", "aS-k", "aS-ks", "b-v", "b-k", "b-ks", "b-r1", "b-r12", "ba-v", "ba-k", "ba-ks", "ba-r1"])].map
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

end A12Kernel.Dm.PartialKeyedLeafLocks
