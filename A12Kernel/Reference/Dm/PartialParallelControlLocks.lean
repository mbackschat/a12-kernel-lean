module

public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # Parallel rules under a partial call against kernel 31.3.1

The [partial parallel controls](../../../evidence/kernel-31.3.1/captures/fc10b-partial-parallel-2026-11-25/MANIFEST.sha256) run one rule per model joining `Demand` and `Supply`,
each of capacity two keyed by a String `Dept` and holding a Number `Head`, reporting on `Demand/Head`, through
`validateFull` and `validatePart` with one relevant set per row
([checkpoint](../../../docs/sources/fc10b-partial-probes.md#src-fc10b-partial-parallel)). Every row's document is
rejected by full validation:

| Control | Mechanism | Accepted under the partial call |
|---|---|---|
| PJPair | `FieldFilled(Demand/Head) And FieldNotFilled(Supply/Head)` | without the index fields, without `Supply/Head`, and without `Supply/Dept`, whose side is then unmatched and unknown |
| PJMiss | the same with the sides swapped, firing at `Demand`'s sentinel | with `Demand`'s one row named, or without `Demand/Dept` |
| PJOr | `FieldFilled(Demand/Head) Or FieldFilled(Supply/Head)` | no row: without `Demand/Dept` both keys fire at `Demand`'s sentinel |
-/

namespace A12Kernel.Dm.PartialParallelControlLocks

open CaptureCodes Lean

private def controls : List (String × Capture) := [
  ("PJPair",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-parallel-2026-11-25/PJPair.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-parallel-2026-11-25/request-PJPair.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-parallel-2026-11-25/artifact-PJPair.json" }),
  ("PJMiss",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-parallel-2026-11-25/PJMiss.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-parallel-2026-11-25/request-PJMiss.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-parallel-2026-11-25/artifact-PJMiss.json" }),
  ("PJOr",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-parallel-2026-11-25/PJOr.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-parallel-2026-11-25/request-PJOr.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-partial-parallel-2026-11-25/artifact-PJOr.json" })]

/-- The rows whose partial call reports no message, or `none` when a row is undecided or Lean disagrees. -/
private def acceptedPartial (c : Capture) : Option (List String) := do
  let acceptance ← SampleAcceptanceCapture.agreedPartial c.model c.request c.artifact
  let request ← (Json.parse c.request).toOption
  let rows ← (request.getObjValAs? (Array Json) "rows").toOption
  let names ← rows.toList.mapM fun row => (row.getObjValAs? String "name").toOption
  pure ((names.zip acceptance).filterMap fun (name, (messageFree, _)) => if messageFree then some name else none)

/-- Lean's partial acceptance agrees with the Kernel's on every row, and full validation's too. -/
example : controls.map (fun (name, c) => (name, acceptedPartial c)) = [
    ("PJPair", some ["noDept", "noSupplyHead", "noSupplyDept"]), ("PJMiss", some ["rows", "noDemandDept"]),
    ("PJOr", some [])] ∧
    controls.all (fun (_, c) => (SampleAcceptanceCapture.agreed c.model c.request c.artifact).isSome) := by
  native_decide

private def sortMessages (messages : List (String × String × String)) : List (String × String × String) :=
  messages.mergeSort fun a b => compare (toString (repr a)) (toString (repr b)) != .gt

/-- Per request row its name and partial messages as code, error pointer and type, Lean's from each checked rule's
partial run and the Kernel's from its partial channel, matched by name; `none` when a byte set does not read, a
document is refused or a rule is not checked. -/
private def partialMessages (c : Capture) :
    Option (List (String × List (String × String × String) × List (String × String × String))) := do
  let dm ← ((parseModelJson c.model).bind (readModel ·)).toOption
  let request ← (Json.parse c.request).toOption
  let artifact ← (Json.parse c.artifact).toOption
  let world ← SampleAcceptanceCapture.requestWorld request
  let acceptance ← prepareAcceptance world dm
  let rules ← acceptance.rules
  let rows ← (request.getObjValAs? (List Json) "rows").toOption
  let observed ← (artifact.getObjValAs? (List Json) "rows").toOption
  rows.mapM fun row => do
    let name ← (row.getObjValAs? String "name").toOption
    let kernel ← observed.find? fun o => (o.getObjValAs? String "name").toOption == some name
    let document ← (row.getObjVal? "documentInline").toOption
    let relevant ← SampleAcceptanceCapture.relevantSet row
    let input ← (readDocument dm document).toOption
    if !input.refusals.isEmpty then none
    let checked ← (checkDocument acceptance.prepared "en_US" input.data).toOption
    let fired ← rules.flatMapM fun rule => (runRulePartial world checked relevant rule).toOption
    let lean := fired.map fun message =>
      let o := observe dm.flat message
      (o.code, o.pointer, o.messageType)
    let engines ← (kernel.getObjValAs? (List Json) "engines").toOption
    let messages ← (engines.head?.bind fun engine => (engine.getObjValAs? (List Json) "partialMessages").toOption)
    let kernelMessages ← messages.mapM fun message => do
      let text := fun key => (message.getObjValAs? String key).toOption
      pure (← text "code", ← text "field", ← text "type")
    pure (name, sortMessages lean, sortMessages kernelMessages)

/-- Every row's partial messages agree by code, error pointer and type, including the two firings at `Demand`'s
sentinel when only `Supply` supplies keys, and some row of each control fires. -/
example : controls.all fun (_, c) => (partialMessages c).any fun rows =>
    rows.all (fun (_, lean, kernel) => lean == kernel) && rows.any (fun (_, _, kernel) => !kernel.isEmpty) := by
  native_decide

end A12Kernel.Dm.PartialParallelControlLocks
