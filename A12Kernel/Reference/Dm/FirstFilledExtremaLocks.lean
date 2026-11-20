module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.ComputeCapture
public meta import A12Kernel.Reference.Dm.ComputeCapture
public import A12Kernel.Reference.Dm.Validate
public meta import A12Kernel.Reference.Dm.Validate

@[expose] public section

/-! # `Max` and `Min` over a `FirstFilledValue` of Dates against retained Kernel rows

The [capture](../../../evidence/kernel-31.3.1/captures/first-filled-extrema-2026-11-20/MANIFEST.sha256) holds
one model, `FirstExtrema`: a non-repeatable `Round` with the Dates `Reference`, `Day` and `Spare`, the Numbers
`High` and `Low`, and a repeatable `Checks` of three slots holding a Date `At`. `High` and `Low` compute `1`
where `Max(F, [Reference]) == [Reference]` and `Min(F, [Reference]) == [Reference]` hold, `F` being
`FirstFilledValue(Checks*/At Having FieldFilled(Checks/At))`. Four rules on `Reference` compare an operand-list
extremum over `FirstFilledValue(Day, Spare)` with `[Reference]`: `MaxCheck` and `MinCheck` behind
`FieldFilled(Reference)`, `MaxNot` with `!=`, and `MinSecond` with the selection as the second operand. The rows
leave the selections exhausted, earlier or later than `Reference`, invalid, beside an empty `Reference`, and
reached past an empty first member. Both Kernel strategies agree on each row. -/

namespace A12Kernel.Dm.FirstFilledExtremaLocks

open Lean SampleAcceptanceCapture

/-- The code and message type of each message `doc`'s full validation reports for an authored rule, in
declaration order; `none` when the model, document or a rule is not represented. -/
private def leanMessages (dm : DmModel) (world : World) (doc : Json) : Option (List (String × String)) := do
  if !dm.refusals.isEmpty then none
  let language ← Language.ofCode? dm.conditionLanguage
  let input ← (readDocument dm doc).toOption
  if !input.refusals.isEmpty then none
  let prepared ← (prepareFlatStringContext world builtinStringPatternCompiler dm.flat).toOption
  let checked ← (checkDocument prepared "en_US" input.data).toOption
  let validated ← checked.fullValidationDocument.toOption
  let messages ← dm.rules.mapM fun rule => do
    let checkedRule ← (checkValidationRule dm language rule world).toOption
    let messages ← (runValidationRule world validated checkedRule).toOption
    pure (messages.map fun message => let observed := observe dm.flat message; (observed.code, observed.messageType))
  pure messages.flatten

/-- The code and message type of each message an artifact row reports for an authored rule, in declaration
order; `none` when the engines disagree. -/
private def kernelMessages (dm : DmModel) (row : Json) : Option (List (String × String)) := do
  if (row.getObjValAs? Bool "enginesAgree").toOption != some true then none
  let engine ← (row.getObjValAs? (Array Json) "engines").toOption.bind (·[0]?)
  let messages ← (engine.getObjValAs? (Array Json) "messages").toOption
  let observed ← messages.toList.mapM fun message => do
    pure ((← (message.getObjValAs? String "code").toOption), (← (message.getObjValAs? String "type").toOption))
  pure (dm.rules.flatMap fun rule => observed.filter (·.1 == rule.errorCode))

/-- Whether Lean's rule messages equal the Kernel's on every request row. -/
private def messagesAgreed (modelText requestText artifactText : String) : Bool := Option.isSome do
  let dm ← ((parseModelJson modelText).bind (readModel ·)).toOption
  let request ← (Json.parse requestText).toOption
  let world ← requestWorld request
  let artifact ← (Json.parse artifactText).toOption
  let requested ← (request.getObjValAs? (Array Json) "rows").toOption
  let observed ← (artifact.getObjValAs? (Array Json) "rows").toOption
  requested.toList.mapM fun row => do
    let name ← (row.getObjValAs? String "name").toOption
    let document ← (row.getObjVal? "documentInline").toOption
    let kernelRow ← observed.find? fun o => (o.getObjValAs? String "name").toOption == some name
    if leanMessages dm world document != kernelMessages dm kernelRow then none

/-- An exhausted selection is skipped, so the extremum is `Reference`; a reached invalid member aborts the
computation and silences every rule; an empty `Reference` leaves the extremum the selection alone, which
never equals it. -/
example :
    messagesAgreed (include_str "../../../evidence/kernel-31.3.1/captures/first-filled-extrema-2026-11-20/FirstExtrema.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/first-filled-extrema-2026-11-20/request-FirstExtrema.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/first-filled-extrema-2026-11-20/artifact-FirstExtrema.json") &&
    ComputeCapture.agreed (include_str "../../../evidence/kernel-31.3.1/captures/first-filled-extrema-2026-11-20/FirstExtrema.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/first-filled-extrema-2026-11-20/request-FirstExtrema.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/first-filled-extrema-2026-11-20/artifact-FirstExtrema.json") := by
  native_decide

end A12Kernel.Dm.FirstFilledExtremaLocks
