module

public import Lean.Data.Json
public import A12Kernel.Reference.Dm.SampleAcceptanceCapture
public import A12Kernel.Reference.Dm.ComputeCapture

@[expose] public section

/-! # Comparing a retained capture's rows with the Lean document route

Lock modules that compare a `kernelProbe` capture row by row share these readers: a capture's retained
bytes, one document validated on the Lean document route, the codes Lean and the Kernel report for it,
and the per-row pairing. They live apart from every lock so that a lock importing them neither waits for
another lock's evaluation nor reruns when another lock's fixtures change.

Lean names one cause for a leading or a trailing blank where the Kernel names `fuehrendesBlank` or
`nachfolgendesBlank`; both readers fold them into `blank`, which decides no acceptance. -/

namespace A12Kernel.Dm.CaptureCodes

open Lean

/-- One captured model, request and artifact, as their retained bytes. -/
structure Capture where
  model : String
  request : String
  artifact : String

/-- The document-independent part of the Lean document route, made once per model: the String context and
every authored rule and computation's generated rule checked. Preparing both for every document made a
many-row lock cost rules × the model's size per row
([performance programme](../../../docs/PLAN.md#performance-and-scalability)). `rules` is `none` when the
condition language is unknown or a rule is refused, which a document then answers only where it reaches its
rules. -/
structure PreparedCodes (dm : DmModel) where
  world : World
  locale : String
  prepared : PreparedFlatStringContext dm.flat builtinStringPatternCompiler
  rules : Option (List (CheckedDmValidationRule dm.flat))
  registry : CustomValidationRegistry dm.flat

/-- Prepare the Lean document route for `dm` in `world`, with the host's custom conditions `registry`;
`none` where every document would be refused before it is read. -/
def prepareCodes (world : World) (dm : DmModel) (registry : CustomValidationRegistry dm.flat := {}) :
    Option (PreparedCodes dm) := do
  let locale ← (localeKey "en_US").toOption
  -- Check the model once for everything elaborated below (`FlatModel.Validity`). The outcome is bound
  -- before the instance so that the compiler cannot copy the check into a loop (LF229).
  let validity := dm.flat.checkValidity
  have : FlatModel.Validity dm.flat := ⟨.pure validity, rfl⟩
  let prepared ← (prepareFlatStringContext world builtinStringPatternCompiler dm.flat).toOption
  let rules := do
    let language ← Language.ofCode? dm.conditionLanguage
    let generated ← dm.computations.mapM (·.generatedRule? language)
    (dm.rules ++ generated).mapM fun rule => (checkValidationRule dm language rule world).toOption
  pure { world, locale, prepared, rules, registry }

/-- One document fully validated on the Lean document route; `none` where Lean refuses it. -/
def PreparedCodes.validated (codes : PreparedCodes dm) (doc : Json) : Option (CheckedDocument dm.flat) := do
  let input ← (readDocument dm doc).toOption
  if !input.refusals.isEmpty then none
  let checked ← (checkDocument codes.prepared codes.locale input.data).toOption
  checked.fullValidationDocument.toOption

/-- `codes` of an already validated document. -/
def PreparedCodes.codesOf (codes : PreparedCodes dm) (validated : CheckedDocument dm.flat) :
    Option (List String) := do
  let findings ← validated.checkedCells.flatMapM fun placement => placement.cell.findings.mapM fun finding =>
    match finding with
    | .leadingOrTrailingSpace => some "blank"
    | .required => some "mandatoryField"
    | other => other.fixedFormalErrorCode? <|>
        recomputedFormalCode dm.flat codes.prepared.patterns placement other
  let rules ← codes.rules
  -- Every rule reads the same staged document, so it is built once rather than once per rule; a rule
  -- refuses wherever staging does, so a model with rules is refused exactly where it was.
  let messages ← if rules.isEmpty then pure [] else do
    let input := FullValidationInput.ofPreliminary (← validated.applyFullIndexPreliminary.toOption)
    rules.flatMapM fun rule =>
      (runValidationRuleWith codes.world input rule (registry := codes.registry)).toOption
  pure (findings ++ messages.map (·.errorCode))

/-- The formal finding codes and then the message codes of the authored rules and of each computation's
generated rule for one document on the Lean document route, a blank as `blank` and a generated requirement
as its `mandatoryField` message, as `sampleAcceptance` runs full validation with the host's custom
conditions. -/
def PreparedCodes.codes (codes : PreparedCodes dm) (doc : Json) : Option (List String) := do
  codes.codesOf (← codes.validated doc)

/-- `codes` with the full index preliminary's generated `mandatoryField` and `uniqueIndex` findings added,
which `codes` leaves out. -/
def PreparedCodes.codesWithIndex (codes : PreparedCodes dm) (doc : Json) : Option (List String) := do
  let validated ← codes.validated doc
  let base ← codes.codesOf validated
  let preliminary ← validated.applyFullIndexPreliminary.toOption
  pure (base ++ preliminary.findings.map (·.kind.errorCode))

/-- The codes of one artifact row's first engine, both blank codes as `blank`; `none` when the engines
disagree. -/
def kernelCodes (row : Json) : Option (List String) := do
  if (row.getObjValAs? Bool "enginesAgree").toOption != some true then none
  let engine ← (row.getObjValAs? (Array Json) "engines").toOption >>= (·[0]?)
  let messages ← (engine.getObjValAs? (Array Json) "messages").toOption
  messages.toList.mapM fun message => do
    let code ← (message.getObjValAs? String "code").toOption
    pure (if code == "fuehrendesBlank" || code == "nachfolgendesBlank" then "blank" else code)

/-- Per row: its name, its one stored value's text (empty for an empty row) and its Kernel and Lean codes,
each sorted, in request order, under the custom conditions and field types the request declares. -/
def rows (w : Capture) : Option (List (String × String × List String × List String)) := do
  let dm ← ((parseModelJson w.model).bind (readModel ·)).toOption
  let request ← (Json.parse w.request).toOption
  let artifact ← (Json.parse w.artifact).toOption
  let world ← SampleAcceptanceCapture.requestWorld request
  let registry ← (DeclaredCallbacks.conditions dm.flat request).toOption
  let _ ← (DeclaredCallbacks.fieldTypes request).toOption
  let requested ← (request.getObjValAs? (Array Json) "rows").toOption
  let observed ← (artifact.getObjValAs? (Array Json) "rows").toOption
  let codes := prepareCodes world dm registry
  requested.toList.mapM fun row => do
    let name ← (row.getObjValAs? String "name").toOption
    let doc ← (row.getObjVal? "documentInline").toOption
    let .obj cells ← (doc.getObjVal? "P").toOption | none
    let text := match cells.toList with
      | [(_, .str text)] => text
      | [(_, value)] => value.compress
      | _ => ""
    let kernelRow ← observed.find? fun o => (o.getObjValAs? String "name").toOption == some name
    let sort (codes : List String) := (codes.toArray.qsort (· < ·)).toList
    pure (name, text, sort (← kernelCodes kernelRow), sort (← codes.bind (·.codes doc)))

/-- Per row of one capture, in request order: its name and its Kernel and Lean codes, each sorted, Lean's with
the full index preliminary's generated findings, which a model nominating no index leaves empty. -/
def codeRows (c : Capture) : Option (List (String × List String × List String)) := do
  let dm ← ((parseModelJson c.model).bind (readModel ·)).toOption
  let request ← (Json.parse c.request).toOption
  let artifact ← (Json.parse c.artifact).toOption
  let world ← SampleAcceptanceCapture.requestWorld request
  let requested ← (request.getObjValAs? (Array Json) "rows").toOption
  let observed ← (artifact.getObjValAs? (Array Json) "rows").toOption
  let sort (l : List String) := (l.toArray.qsort (· < ·)).toList
  let codes := prepareCodes world dm
  requested.toList.mapM fun row => do
    let name ← (row.getObjValAs? String "name").toOption
    let doc ← (row.getObjVal? "documentInline").toOption
    let kernelRow ← observed.find? fun o => (o.getObjValAs? String "name").toOption == some name
    pure (name, sort (← kernelCodes kernelRow), sort (← codes.bind (·.codesWithIndex doc)))

/-- One capture's run, from one Lean run of its model: the names of the rows failing as a whole call; the
non-failing rows' outcomes, all of them and those whose Kernel validation drew no code, the documents Q3
searches; and whether every row's validation codes equal the Kernel's. -/
structure Run where
  raised : List String
  all : List (List ComputedOutcome)
  searched : List (List ComputedOutcome)
  codesAgree : Bool

/-- `none` unless every row agrees with the Kernel's computed outcomes or fails as a whole call on both sides. -/
def run (c : Capture) : Option Run := do
  let rows ← ComputeCapture.agreedOrRaised c.model c.request c.artifact
  let codes ← codeRows c
  let named := codes.zip rows
  pure {
    raised := named.filterMap fun ((name, _, _), row) => if row.isNone then some name else none
    all := rows.filterMap id
    searched := named.filterMap fun ((_, kernel, _), row) => if kernel.isEmpty then row else none
    codesAgree := codes.all fun (_, kernel, lean) => kernel == lean }

end A12Kernel.Dm.CaptureCodes
