module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.ParallelValidation
public meta import A12Kernel.Reference.Dm.ParallelValidation
public import A12Kernel.Reference.Dm.Document
public meta import A12Kernel.Reference.Dm.Document
public import A12Kernel.Elaboration.ValidationMessageRendering
public meta import A12Kernel.Elaboration.ValidationMessageRendering

@[expose] public section

/-! # Joins of three and four keyed groups

Reader-to-evaluator replays of every rule of four captured models joining more than two keyed repeatable groups
below one parent: `J3R_DM` and `J3O_DM` of the
[three-group capture](../../../evidence/kernel-31.3.1/captures/fc13-three-group-join-2026-11-25/MANIFEST.sha256),
`J4K_DM` of the [gates capture](../../../evidence/kernel-31.3.1/captures/fc14-three-group-gates-2026-11-25/MANIFEST.sha256)
and `J3P_DM` of the
[partner-control capture](../../../evidence/kernel-31.3.1/captures/fc14-partner-controls-2026-11-25/MANIFEST.sha256).
Each request row's messages are compared with both Kernel 31.3.1 engines' by code, error pointer, message type
and the referenced and fill-to-fix channels. The documents separate a key every group carries, a key one partner
lacks, a key only the partners carry, which binds the error side's sentinel, and a key only the last partner
carries, which binds the sentinel on both sides of the pair
([gates checkpoint](../../../docs/sources/key-join-and-parallel-probes.md#src-three-group-gates),
[partner-control checkpoint](../../../docs/sources/key-join-and-parallel-probes.md#src-partner-controls)).
A further section replays a two-group join beside a starred group nested in its joined side. The last section renders
`J3P_DM`'s partner tokens, whose texts the partner-control capture keeps.
-/

namespace A12Kernel.Dm.ParallelPartnerJoinLocks
open Lean

/-- One captured model, request and artifact, as their retained bytes. -/
private structure Capture where
  model : String
  request : String
  artifact : String

private def j3r : Capture := {
  model := include_str "../../../evidence/kernel-31.3.1/captures/fc13-three-group-join-2026-11-25/J3R_DM.json"
  request := include_str "../../../evidence/kernel-31.3.1/captures/fc13-three-group-join-2026-11-25/request-J3R_DM.json"
  artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc13-three-group-join-2026-11-25/artifact-J3R_DM.json" }

private def j3o : Capture := {
  model := include_str "../../../evidence/kernel-31.3.1/captures/fc13-three-group-join-2026-11-25/J3O_DM.json"
  request := include_str "../../../evidence/kernel-31.3.1/captures/fc13-three-group-join-2026-11-25/request-J3O_DM.json"
  artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc13-three-group-join-2026-11-25/artifact-J3O_DM.json" }

private def j4k : Capture := {
  model := include_str "../../../evidence/kernel-31.3.1/captures/fc14-three-group-gates-2026-11-25/J4K_DM.json"
  request := include_str "../../../evidence/kernel-31.3.1/captures/fc14-three-group-gates-2026-11-25/request-J4K_DM.json"
  artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc14-three-group-gates-2026-11-25/artifact-J4K_DM.json" }

private def j3p : Capture := {
  model := include_str "../../../evidence/kernel-31.3.1/captures/fc14-partner-controls-2026-11-25/J3P_DM.json"
  request := include_str "../../../evidence/kernel-31.3.1/captures/fc14-partner-controls-2026-11-25/request-J3P_DM.json"
  artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc14-partner-controls-2026-11-25/artifact-J3P_DM.json" }

/-- One message: code, error pointer, type and its sorted referenced and fill-to-fix channels. -/
private abbrev Finding := String × String × String × List String × List String

private def sortStrings (texts : List String) : List String := texts.mergeSort (compare · · != .gt)

private def sortFindings (findings : List Finding) : List Finding :=
  findings.mergeSort fun a b => compare (a.1 ++ "@" ++ a.2.1) (b.1 ++ "@" ++ b.2.1) != .gt

private def world : World := { now := { epochMillis := 0 } }

/-- Every authored rule's messages on one document, each rule a checked join; `none` when the document or a
rule is refused or a rule is not a join. -/
private def leanFindings (dm : DmModel) (document : Json) : Option (List Finding) := do
  let input ← (readDocument dm document).toOption
  if !input.refusals.isEmpty then none
  let prepared ← (prepareFlatStringContext world builtinStringPatternCompiler dm.flat).toOption
  let checked ← (checkDocument prepared "en_US" input.data).toOption
  let perRule ← dm.rules.mapM fun rule => do
    let .parallel plan ← (checkValidationRule dm .english rule).toOption | none
    let fired ← (runParallelRuleReferences checked plan).toOption
    fired.mapM fun (message, references) => do
      let references ← references.toOption
      let observed := observe dm.flat message
      let render := fun pointers => sortStrings (pointers.map (renderFieldPointer dm.flat)).eraseDups
      pure (observed.code, observed.pointer, observed.messageType, render references.referenced,
        render references.fillToFix)
  pure (sortFindings perRule.flatten)

/-- One artifact row's first-engine messages, `none` unless both engines agree. -/
private def kernelFindings (row : Json) : Option (List Finding) := do
  if (row.getObjValAs? Bool "enginesAgree").toOption != some true then none
  let engines ← (row.getObjValAs? (Array Json) "engines").toOption
  let engine ← engines[0]?
  let messages ← (engine.getObjValAs? (Array Json) "messages").toOption
  let found ← messages.toList.mapM fun message => do
    let text := fun key => (message.getObjValAs? String key).toOption
    let texts := fun key => (message.getObjValAs? (List String) key).toOption.map sortStrings
    pure (← text "code", ← text "field", ← text "type", ← texts "referenced", ← texts "fillToFix")
  pure (sortFindings found)

/-- Per request row: its name and whether Lean's findings equal the Kernel's; `none` when a byte set does not read. -/
private def agreement (capture : Capture) : Option (List (String × Bool)) := do
  let dm ← (Json.parse capture.model >>= readModel).toOption
  let request ← (Json.parse capture.request).toOption
  let artifact ← (Json.parse capture.artifact).toOption
  let rows ← (request.getObjValAs? (List Json) "rows").toOption
  let kernelRows ← (artifact.getObjValAs? (List Json) "rows").toOption
  (rows.zip kernelRows).mapM fun (row, kernel) => do
    let name ← (row.getObjValAs? String "name").toOption
    let document ← (row.getObjVal? "documentInline").toOption
    pure (name, leanFindings dm document == kernelFindings kernel)

/-- Every row of all four captures agrees: three presences, the three-group list and a pair fire at the keys
their groups carry; an `Or` of two pairs fires for a key one partner lacks, that partner bound at its sentinel;
a key only the partners carry, or only the last partner, fires a negative presence of every side lacking it as an
omission at its sentinel; and a nonrepeatable group's presence beside the join holds where it is filled. -/
example : [j3r, j3o, j4k, j3p].map agreement =
    [some [("keys", true)], some [("keys", true)], some [("four", true), ("noFourth", true)],
      some [("misc", true), ("noMisc", true)]] := by
  native_decide

/-- The replay is not vacuous: each capture's first row has messages on both sides of the comparison. -/
example : [j3r, j3o, j4k, j3p].all fun capture => Id.run do
    let some dm := (Json.parse capture.model >>= readModel).toOption | return false
    let some request := (Json.parse capture.request).toOption | return false
    let some row := (request.getObjValAs? (List Json) "rows").toOption.bind (·.head?) | return false
    let some document := (row.getObjVal? "documentInline").toOption | return false
    return (leanFindings dm document).any (!·.isEmpty) := by
  native_decide

/-! The [nesting capture](../../../docs/sources/key-join-and-parallel-probes.md#src-fc4b-join-beside-nesting) joins
`Demand` and `Supply` on `Dept` beside `Sum(Demand/Lines*/Qty) > 0`, `Lines` nested in `Demand`; its twin `d2tdA`
drops the `Sum` leaf. -/
private def d2td : Capture := {
  model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-join-beside-nesting-2026-12-07/rule-d2td.json"
  request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-join-beside-nesting-2026-12-07/request-rule-d2td.json"
  artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-join-beside-nesting-2026-12-07/artifact-rule-d2td.json" }

private def d2tdA : Capture := {
  model := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-join-beside-nesting-2026-12-07/rule-d2td-A.json"
  request := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-join-beside-nesting-2026-12-07/request-rule-d2td-A.json"
  artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc4b-join-beside-nesting-2026-12-07/artifact-rule-d2td-A.json" }

/-- Per request row, Lean's findings as error pointer and type. -/
private def firings (capture : Capture) : Option (List (List (String × String))) := do
  let dm ← (Json.parse capture.model >>= readModel).toOption
  let rows ← ((Json.parse capture.request).toOption >>= (·.getObjValAs? (List Json) "rows" |>.toOption))
  rows.mapM fun row => do
    let found ← leanFindings dm (← (row.getObjVal? "documentInline").toOption)
    pure (found.map fun (_, pointer, kind, _) => (pointer, kind))

/-- Every row of both models agrees, and the firings separate the star's scope: `d2tdA` fires at every `Demand` row
with a `Supply` partner, while `d2td` fires only where that joined row's own `Lines` sum is positive. `crossLines`
pairs `Demand` `a`, without `Lines`, and leaves `b`, holding a positive `Qty`, unmatched, so `d2td` is silent
there: the star reads the joined row's own `Lines`, not every row's. -/
example : [d2td, d2tdA].map (fun c => (·.map (·.2)) <$> agreement c) =
      List.replicate 2 (some (List.replicate 6 true)) ∧
    [d2td, d2tdA].map firings =
    [some [[("Form/Demand/Head", "OMISSION_ERROR")], [], [], [("Form/Demand/Head", "OMISSION_ERROR")], [], []],
      some [[("Form/Demand/Head", "VALUE_ERROR")], [("Form/Demand/Head", "VALUE_ERROR")],
        [("Form/Demand/Head", "VALUE_ERROR")],
        [("Form/Demand/Head", "VALUE_ERROR"), ("Form/Demand[2]/Head", "VALUE_ERROR")],
        [("Form/Demand/Head", "VALUE_ERROR")], []]] := by
  native_decide

private def renderInputs (dm : DmModel) (document : Document) : ValidationMessageInputs := {
  fieldName := fun field => {
    providerResult := none, modelLabel := none
    debugDisplay := ((dm.flat.fields.find? (·.id == field)).map (·.name)).getD "" }
  fieldValue := fun cell => {
    displayValue := document.rawCells cell
    defaultDisplay := match (dm.flat.fields.find? (·.id == cell.field)).map (·.policy.kind) with
      | some (FieldKind.number _) => "0"
      | _ => "" }
  fieldStoredToken := document.rawCells
  formPointer := fun _ => "" }

/-- Every firing's rendered text for the rule `name` of `J3P_DM` on its first request row, in key order. -/
private def rendered (name : String) : Option (List String) := do
  let dm ← (Json.parse j3p.model >>= readModel).toOption
  let request ← (Json.parse j3p.request).toOption
  let row ← (request.getObjValAs? (List Json) "rows").toOption.bind (·.head?)
  let documentJson ← (row.getObjVal? "documentInline").toOption
  let definition ← dm.rules.find? (·.name == name)
  let (_, template) ← definition.messages.head?
  let input ← (readDocument dm documentJson).toOption
  let prepared ← (prepareFlatStringContext world builtinStringPatternCompiler dm.flat).toOption
  let checked ← (checkDocument prepared "en_US" input.data).toOption
  let preliminary ← checked.applyFullIndexPreliminary.toOption
  let references ← preliminary.messageReferenceInputs.toOption
  let document := input.data.toDocument
  let .parallel parallelRule ← (checkValidationRule dm .english definition).toOption | none
  let checkedTemplate ← (elaborateValidationMessageTemplate dm.flat .english
    (.parallel parallelRule definition.group) template).toOption
  let rows ← (parallelRule.evalDocument preliminary preliminary.messageCacheContext.toOption).toOption
  ((rows.filter fun (fired : ParallelRuleRowOutcome) => fired.outcome.message?.isSome).mapM fun fired =>
    (checkedTemplate.toRenderPlanAt (fired.row.messageContext document prepared "en_US" (some references))
      (renderInputs dm document)).map (·.render.text)).toOption

/-- A partner's row token renders the partner row the join pairs, `Extra`'s second for key A, and its value the
cell there; an unmatched partner's Number value renders its format's default, as an unmatched pair side's does. -/
example : rendered "Tok" = some ["T 2 3."] ∧ rendered "OrVal" = some ["V 3.", "V 0."] := by
  native_decide

/-- `F14_DM` of the gates capture: `Demand`, `Supply`, `Extra` and `Fourth` keyed by a String `Dept`, `Coded` by
a String `Code`, `NumKey` by a Number `Dept`, the unkeyed `Bare`, `Inner` keyed by `Dept` below the unkeyed
repeatable `Frame`, and `Misc/Deep` keyed by `Dept` below the nonrepeatable `Misc`. -/
private def f14 : Option DmModel :=
  (Json.parse (include_str "../../../evidence/kernel-31.3.1/captures/fc14-three-group-gates-2026-11-25/F14_DM.json")
    >>= readModel).toOption

/-- The certificate's answer for `left` and `right` joined beside `partners`: `none` when admitted, else its
refusal. -/
private def certificate (left right : List String) (partners : List (List String)) :
    Option (Option CheckedIndexColumnError) := do
  let dm ← f14
  let group := fun (path : List String) => dm.flat.repeatableGroups.find? (·.path == "Form" :: path)
  let left ← group left
  let right ← group right
  let partners ← partners.mapM group
  pure (match checkParallelIndexGroups dm.flat left right partners with
    | .ok _ => none
    | .error error => some error)

/-- The certificate admits keyed partners of the pair's common outer scope, one below a nonrepeatable sibling
included, and refuses, naming the partner, one keyed under another name or kind, one repeating a joined group,
one below a repeatable frame, and any partner beside a framed pair; an unkeyed partner has no index. -/
example :
    [certificate ["Demand"] ["Supply"] [["Extra"]], certificate ["Demand"] ["Supply"] [["Extra"], ["Fourth"]],
      certificate ["Demand"] ["Supply"] [["Misc", "Deep"]]] = [some none, some none, some none] ∧
    [certificate ["Demand"] ["Supply"] [["Coded"], ["Extra"]], certificate ["Demand"] ["Supply"] [["NumKey"]],
      certificate ["Demand"] ["Supply"] [["Supply"]], certificate ["Demand"] ["Supply"] [["Frame", "Inner"]],
      certificate ["Demand"] ["Frame", "Inner"] [["Extra"]]] =
      [some (some (.incompatibleGroups ["Form", "Demand"] ["Form", "Coded"])),
       some (some (.incompatibleGroups ["Form", "Demand"] ["Form", "NumKey"])),
       some (some (.incompatibleGroups ["Form", "Demand"] ["Form", "Supply"])),
       some (some (.incompatibleGroups ["Form", "Demand"] ["Form", "Frame", "Inner"])),
       some (some (.incompatibleGroups ["Form", "Demand"] ["Form", "Extra"]))] ∧
    certificate ["Demand"] ["Supply"] [["Bare"]] = some (some (.missingIndexField ["Form", "Bare"])) := by
  native_decide

/-- `D14_DM` adds `Dang`, nominating an index field it does not declare. The Kernel reports the model's own
declaration class beside `AllGroupsFilled(Demand, Supply, Extra)` and nothing for the rule, which Lean admits
(gates capture, row `d0`, which the rule-check projection defers since it checks the rule alone). -/
private def d0 : DmRule := {
  group := ["Form"], name := "d0", errorCode := "d0", severity := "ERROR", errorEntityRelPath := "../Demand/Head"
  condition := "AllGroupsFilled(Demand, Supply, Extra)" }

example :
    ((Json.parse (include_str "../../../evidence/kernel-31.3.1/captures/fc14-three-group-gates-2026-11-25/D14_DM.json")
      >>= readModel).toOption.map fun dm => (checkValidationRule dm .english d0).isOk) = some true := by
  native_decide

end A12Kernel.Dm.ParallelPartnerJoinLocks
