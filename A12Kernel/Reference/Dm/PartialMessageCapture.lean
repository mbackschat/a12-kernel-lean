module

public import A12Kernel.Reference.Dm.CaptureCodes

@[expose] public section

/-! # A captured row's partial messages beside Lean's

The partial-call locks compare a captured row's whole partial channel with Lean's, where acceptance alone would
let two wrong messages stand for one right one. -/

namespace A12Kernel.Dm.PartialMessageCapture

open CaptureCodes Lean

/-- The rows whose partial call reports no message, or `none` when a row is undecided or Lean disagrees. -/
def acceptedPartial (modelText requestText artifactText : String) : Option (List String) := do
  let acceptance ← SampleAcceptanceCapture.agreedPartial modelText requestText artifactText
  let request ← (Json.parse requestText).toOption
  let rows ← (request.getObjValAs? (Array Json) "rows").toOption
  let names ← rows.toList.mapM fun row => (row.getObjValAs? String "name").toOption
  pure ((names.zip acceptance).filterMap fun (name, (messageFree, _)) => if messageFree then some name else none)

/-- Messages in one canonical order, so two channels compare as multisets. -/
def sortMessages (messages : List (String × String × String)) : List (String × String × String) :=
  messages.mergeSort fun a b => compare (toString (repr a)) (toString (repr b)) != .gt

/-- Per request row its name and partial messages as code, error pointer and type, sorted, Lean's from each checked
rule's partial run and the Kernel's from its partial channel, matched by name; `none` when a byte set does not
read, a document is refused or a rule is not checked. Unlike the replay, which attributes messages per rule, it
compares a row's whole partial channel, so a lock states every message a row reports. -/
def partialMessages (modelText requestText artifactText : String) :
    Option (List (String × List (String × String × String) × List (String × String × String))) := do
  let dm ← ((parseModelJson modelText).bind (readModel ·)).toOption
  let request ← (Json.parse requestText).toOption
  let artifact ← (Json.parse artifactText).toOption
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

end A12Kernel.Dm.PartialMessageCapture
