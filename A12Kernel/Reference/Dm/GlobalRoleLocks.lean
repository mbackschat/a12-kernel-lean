module

public import A12Kernel.Reference.Dm.TemporalDomainLocks
public meta import A12Kernel.Reference.Dm.TemporalDomainLocks

@[expose] public section

/-! # The global role under full validation (FC6)

The [global-role capture](../../../evidence/kernel-31.3.1/captures/fc6-global-role-2026-11-14/MANIFEST.sha256)
pairs two models with their copies declaring no `global` flag: `GFlat`, a required global String `G` at a
non-repeatable root that a rule refuses to see `x`, and `GRow`, a global `F` in a repeatable group's rows
read by two row rules. The flag decides relevance under a partial call only ([spec/10 §5](../../../spec/10-validation-and-polarity.md#5-full-vs-partial-validation)),
so full validation gives every document of a pair the same codes, which the Kernel shows and Lean
reproduces through the document route, both strategies agreeing. -/

namespace A12Kernel.Dm.GlobalRoleLocks

open Lean TemporalDomainLocks

private def controls : List (String × Capture) := [
  ("GFlat",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc6-global-role-2026-11-14/GFlat.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc6-global-role-2026-11-14/request-GFlat.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc6-global-role-2026-11-14/artifact-GFlat.json" }),
  ("GFlatPlain",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc6-global-role-2026-11-14/GFlatPlain.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc6-global-role-2026-11-14/request-GFlatPlain.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc6-global-role-2026-11-14/artifact-GFlatPlain.json" }),
  ("GRow",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc6-global-role-2026-11-14/GRow.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc6-global-role-2026-11-14/request-GRow.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc6-global-role-2026-11-14/artifact-GRow.json" }),
  ("GRowPlain",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc6-global-role-2026-11-14/GRowPlain.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc6-global-role-2026-11-14/request-GRowPlain.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc6-global-role-2026-11-14/artifact-GRowPlain.json" })]

private def allRows : Option (List (String × List (String × String × List String × List String))) :=
  controls.mapM fun (name, capture) => (rows capture).map (name, ·)

/-- Every row of the four models has the Kernel's codes on the Lean document route. -/
example : (allRows.map fun ms => (ms.length, ms.all (·.2.all fun (_, _, k, l) => k == l))) =
    some (4, true) := by
  native_decide

/-- Each global model's rows carry exactly its plain copy's Kernel codes. -/
private def kernelRows : Option (List (List (String × List String))) :=
  allRows.map (·.map fun (_, rs) => rs.map fun (n, _, k, _) => (n, k))

example : kernelRows.map (fun ms => ms[0]? == ms[1]? && ms[2]? == ms[3]?) = some true := by
  native_decide

end A12Kernel.Dm.GlobalRoleLocks
