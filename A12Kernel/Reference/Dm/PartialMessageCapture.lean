module

public import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # A captured row's partial messages beside Lean's

The partial-call locks compare a captured row's partial channel with Lean's, rule messages by code, error
pointer and type and generated findings by code, field and rows, where acceptance alone would let two wrong
messages stand for one right one. -/

namespace A12Kernel.Dm.PartialMessageCapture

open CaptureCodes Lean

/-- The rows whose partial call reports no message, or `none` when a row is undecided or Lean disagrees. -/
def acceptedPartial (modelText requestText artifactText : String) : Option (List String) := do
  let acceptance ← SampleAcceptanceCapture.agreedPartial modelText requestText artifactText
  let request ← (Json.parse requestText).toOption
  let rows ← (request.getObjValAs? (Array Json) "rows").toOption
  let names ← rows.toList.mapM fun row => (row.getObjValAs? String "name").toOption
  pure ((names.zip acceptance).filterMap fun (name, (messageFree, _)) => if messageFree then some name else none)

/-- The codes of a partial call's generated findings, which no checked rule reports. -/
def generatedCodes : List String := ["mandatoryField", "uniqueIndex"]

/-- Messages in one canonical order, so two channels compare as multisets. -/
def sortMessages (messages : List (String × String × String)) : List (String × String × String) :=
  messages.mergeSort fun a b => compare (toString (repr a)) (toString (repr b)) != .gt

/-- Per request row its name and partial messages as code, error pointer and type, sorted, Lean's from each checked
rule's partial run and the Kernel's from its partial channel under the model's rule and computation codes,
matched by name; `none` when a byte set does not read, a document is refused or a rule is not checked. Unlike the
replay, which attributes messages per rule, it compares every rule message a row reports; generated findings are
`partialGeneratedFindings`', and a formal finding shows only in acceptance. -/
def partialMessages (modelText requestText artifactText : String) :
    Option (List (String × List (String × String × String) × List (String × String × String))) := do
  let dm ← ((parseModelJson modelText).bind (readModel ·)).toOption
  let request ← (Json.parse requestText).toOption
  let artifact ← (Json.parse artifactText).toOption
  let world ← SampleAcceptanceCapture.requestWorld request
  let locale := (request.getObjValAs? String "locale").toOption.getD "en_US"
  -- The request's declared callbacks, as the acceptance route and the replay apply them.
  let registry ← (DeclaredCallbacks.conditions dm.flat request).toOption
  let acceptance ← prepareAcceptance world dm locale registry
  let rules ← acceptance.rules
  let ruleCodes := dm.rules.map (·.errorCode) ++ dm.computations.map (·.effectiveCode)
  let rows ← (request.getObjValAs? (List Json) "rows").toOption
  let observed ← (artifact.getObjValAs? (List Json) "rows").toOption
  rows.mapM fun row => do
    let name ← (row.getObjValAs? String "name").toOption
    let kernel ← observed.find? fun o => (o.getObjValAs? String "name").toOption == some name
    let document ← (row.getObjVal? "documentInline").toOption
    let relevant ← SampleAcceptanceCapture.relevantSet row
    let input ← (readDocument dm document).toOption
    if !input.refusals.isEmpty then none
    let checked ← (checkDocument acceptance.prepared locale input.data).toOption
    let fired ← rules.flatMapM fun rule => (runRulePartial world checked relevant rule registry).toOption
    let lean := fired.map fun message =>
      let o := observe dm.flat message
      (o.code, o.pointer, o.messageType)
    let engines ← (kernel.getObjValAs? (List Json) "engines").toOption
    let messages ← (engines.head?.bind fun engine => (engine.getObjValAs? (List Json) "partialMessages").toOption)
    let ruleMessages := messages.filter fun message =>
      ruleCodes.contains ((message.getObjValAs? String "code").toOption.getD "")
    let kernelMessages ← ruleMessages.mapM fun message => do
      let text := fun key => (message.getObjValAs? String key).toOption
      pure (← text "code", ← text "field", ← text "type")
    pure (name, sortMessages lean, sortMessages kernelMessages)

/-- A Kernel field pointer's repeatable rows under `model`, `P/S/I[2]/K` naming `[1, 2]` where `S` and `I` repeat:
each segment above the field whose path is a repeatable group's, its index or 1; `none` for an unreadable index. -/
def pointerRows (model : FlatModel) (field : String) : Option (List Nat) := do
  let segments := field.splitOn "/"
  let groups := (List.range (segments.length - 1)).map fun count => segments.take (count + 1)
  groups.filterMapM fun prefixSegments => do
    let names := prefixSegments.map fun segment => (segment.splitOn "[").headD segment
    if model.repeatableGroups.any (·.path == names) then
      match (prefixSegments.getLastD "").splitOn "[" with
      | [_, index] => some <$> (index.dropEnd 1).toString.toNat?
      | _ => pure (some 1)
    else pure none

/-- Findings in one canonical order, so two channels compare as multisets. -/
def sortFindings (findings : List (String × String × List Nat)) : List (String × String × List Nat) :=
  findings.mergeSort fun a b => compare (toString (repr a)) (toString (repr b)) != .gt

/-- A Kernel field pointer's field path without row coordinates, `P/S/I[2]/K` naming `P/S/I/K`. -/
def pointerField (field : String) : String :=
  "/".intercalate ((field.splitOn "/").map fun segment => (segment.splitOn "[").headD segment)

/-- Per request row its name, and the generated `mandatoryField` and `uniqueIndex` findings of its partial call as
code, field path and repeatable rows, Lean's from its partial preliminary's index findings and requirements and the
Kernel's from its partial messages, each row matched by name; `none` when a byte set does not read or a document
is refused. -/
def partialGeneratedFindings (modelText requestText artifactText : String) :
    Option (List (String × List (String × String × List Nat) × List (String × String × List Nat))) := do
  let dm ← ((parseModelJson modelText).bind (readModel ·)).toOption
  let request ← (Json.parse requestText).toOption
  let artifact ← (Json.parse artifactText).toOption
  let world ← SampleAcceptanceCapture.requestWorld request
  let prepared ← (prepareFlatStringContext world builtinStringPatternCompiler dm.flat).toOption
  let rows ← (request.getObjValAs? (List Json) "rows").toOption
  let observed ← (artifact.getObjValAs? (List Json) "rows").toOption
  rows.mapM fun row => do
    let name ← (row.getObjValAs? String "name").toOption
    let kernel ← observed.find? fun o => (o.getObjValAs? String "name").toOption == some name
    let document ← (row.getObjVal? "documentInline").toOption
    let relevant ← SampleAcceptanceCapture.relevantSet row
    let input ← (readDocument dm document).toOption
    if !input.refusals.isEmpty then none
    let checked ← (checkDocument prepared "en_US" input.data).toOption
    let preliminary ← (checked.applyPartialGeneratedPreliminary relevant).toOption
    let fieldPath := fun (address : CellAddr) =>
      ((dm.flat.lookupUniqueId address.field).toOption.map fun decl => "/".intercalate (decl.groupPath ++ [decl.name])).getD ""
    let lean := (preliminary.index.findings.map (fun (finding : IndexPreliminaryFinding) =>
      (match finding.kind with | .mandatory => "mandatoryField" | .unique => "uniqueIndex",
        fieldPath finding.address, finding.address.path)) ++
      (RequiredEvaluation.mandatoryAddresses preliminary.required).map fun (address : CellAddr) =>
        ("mandatoryField", fieldPath address, address.path)).eraseDups
    let engines ← (kernel.getObjValAs? (List Json) "engines").toOption
    let messages ← (engines.head?.bind fun engine => (engine.getObjValAs? (List Json) "partialMessages").toOption)
    let generated := messages.filter fun message =>
      generatedCodes.contains ((message.getObjValAs? String "code").toOption.getD "")
    let kernelFindings ← generated.mapM fun message => do
      let field ← (message.getObjValAs? String "field").toOption
      pure ((← (message.getObjValAs? String "code").toOption), pointerField field, ← pointerRows dm.flat field)
    pure (name, sortFindings lean, sortFindings kernelFindings)

end A12Kernel.Dm.PartialMessageCapture
