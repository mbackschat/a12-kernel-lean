module

public import A12Kernel.Reference.Dm.Model
public import A12Kernel.Reference.Dm.Parser
public import A12Kernel.Reference.Dm.LowerValidation
public import A12Kernel.Elaboration.ValidationMessageTypes

@[expose] public section

/-! # Running a DM model's rules over one document

Each rule is parsed, lowered at its declaring group and assembled with its error field, code and
severity; the checked rule then runs on the iteration plan its condition and error field certify. The
fired messages are projected to what a Kernel `validateFull` observation reports and this project
may compare: the error code, the error entity's pointer, the message type and the severity. Rendered
text is never compared (CLAUDE.md, message catalog rule).

A scalar rule takes the full-validation content gate the once plan applies, the admitted content of
the error field's root instance. Lean's scalar rules otherwise receive that gate from their caller, so
this choice is the replay's and the population replay is what checks it.
-/

namespace A12Kernel.Dm

/-- A fired rule message as the Kernel reports it: code, pointer, `VALUE_ERROR` or
`OMISSION_ERROR`, and severity. -/
structure ObservedMessage where
  code : String
  pointer : String
  messageType : String
  severity : String
  deriving Repr, BEq, Ord, Inhabited

instance : ToString ObservedMessage where
  toString message := s!"{message.code}@{message.pointer}:{message.messageType}/{message.severity}"

/-- The message-parameter terminals a model's condition language selects. -/
def Language.messageKeywordProfile : Language → ValidationMessageKeywordProfile
  | .english => .english
  | .german => .german

def severity? : String → Option ValidationSeverity
  | "ERROR" => some .error
  | "WARNING" => some .warning
  | "INFO" => some .info
  | _ => none

/-- An error-target path read lexically from the rule element, one segment below `group`: each `..`
drops the last segment and each name appends one, so `..` may follow a name and `../../Order` from
`/Order` names `/Order` ([inbound](../../../docs/sources/inbound-handbacks.md#inbound-2026-09-26m-error-target-paths)).
`none` for a path not starting with `..`, an empty segment, or one that climbs to or above the
document, which keep the ordinary path reading. -/
def lexicalErrorPath (group : GroupPath) (text : String) : Option GroupPath := do
  let segments := text.splitOn "/"
  if segments.head? != some ".." then none
  let path ← segments.foldlM (init := group ++ [""]) fun path segment =>
    if segment == ".." then (if path.isEmpty then none else some path.dropLast)
    else if segment.isEmpty then none else some (path ++ [segment])
  if path.isEmpty then none else pure path

/-- The entity an error-entity path names: a field, or else a declared group. The path is relative
to the rule element, so its first `..` climbs from the rule to the group declaring it, and it is
read lexically (`lexicalErrorPath`). A path naming neither keeps the field resolution's refusal.

A lexically read path names the model's own group and field names, which the walk judges and which
may hold a `.`, a `-` or a character the condition lexer has no terminal for beside its path class, so
it is resolved by segment and never lexed: a rule reporting on a field or group whose name holds such a
character draws no lexer class, unlike a computed field
([October 21 letter](../../../docs/sources/inbound-handbacks.md#src-inbound-2026-10-21), §2.13). Only
a path naming no declared entity meets the path grammar. -/
def errorEntityOf (language : Language) (model : FlatModel) [FlatModel.Validity model] (rule : DmRule) :
    Lowering RuleErrorEntity := do
  let lexical := lexicalErrorPath rule.group rule.errorEntityRelPath
  if let some named := lexical then
    if let some declaration := model.fieldAtPath? named then return .field declaration.id
    if model.hasGroupPath named then return .group named
  let text := match lexical with
    | some path => "/" ++ "/".intercalate path
    | none => rule.errorEntityRelPath
  let path ← match parseModelPath language text with
    | .ok path => pure path
    | .error error => refuse "ErrorEntity" (repr error).pretty
  -- The path is written from the element, one step below its group; a relative path without that
  -- step is outside every retained model, so it is refused rather than read at the group.
  if !path.absolute && path.ups == 0 then refuse "ErrorEntity" rule.errorEntityRelPath
  let relative := if path.absolute then path else { path with ups := path.ups - 1 }
  let group? : Option GroupPath := relative.toGroupPath?.bind fun surface =>
    (SurfaceGroupPath.resolveAgainst surface rule.group).toOption.filter model.hasGroupPath
  -- A path of up-steps alone names a group, the rule's own included.
  let some field := relative.toFieldPath? | match group? with
    | some group => pure (.group group)
    | none => refuse "ErrorEntity" rule.errorEntityRelPath
  match model.resolveFieldDeclarationUnchecked rule.group field, group? with
  | .ok declaration, _ => pure (.field declaration.id)
  | .error _, some group => pure (.group group)
  | .error error, none => elaborated "ErrorEntity" (.error error)

/-- The field an error-entity path names, for a carrier that reports on fields only. -/
def errorFieldOf (language : Language) (model : FlatModel) [FlatModel.Validity model] (rule : DmRule) : Lowering FieldId := do
  match ← errorEntityOf language model rule with
  | .field field => pure field
  | .group _ => refuse "ErrorEntity" "group target outside the ordinary rule carrier"

/-- The group an error entity's static reads are judged from: a field's group, or the group itself. -/
def errorGroupOf (model : FlatModel) [FlatModel.Validity model] : RuleErrorEntity → Lowering GroupPath
  | .field field => do
      let declaration ← elaborated "ErrorEntity" (model.lookupUniqueId field)
      pure declaration.groupPath
  | .group path => pure path

/-- The codes a suppression preamble may name; kernel 31.3.1 adds the Enumeration calculation class beside the
scale warning (spec/12 §4; a12-dmkits KF298). -/
def suppressibleWarnings : List String := ["MVK_INVALID_COMPARE_DEC_PLACES", "MVK_ERROR_INVALID_ENUM_CALCULATION"]

/-- Refuse a preamble naming a code it may not suppress, on a rule and a computation alike. -/
def checkSuppressed (suppressed : List String) : Lowering Unit := do
  if suppressed.any (!suppressibleWarnings.contains ·) then
    refuse "SuppressWarning" KernelStaticDiagnostic.invalidSuppressedWarning.kernelCode

/-- Apply the shared syntax and warning-suppression gates before choosing an execution carrier. -/
def parseValidationText (language : Language) (condition : String) : Lowering Text := do
  let text ← match parseText language condition with
    | .ok text => pure text
    | .error error => refuse "Syntax" error.errorClass.code
  if !text.body.parensLegal true then refuse "Syntax" SyntaxErrorClass.unexpectedToken.code
  checkSuppressed text.suppressed
  pure text

/-- A rule-gate refusal's detail, the class the gate draws ahead of the cause. -/
def _root_.A12Kernel.FlatRuleAssemblyError.refusalDetail (error : FlatRuleAssemblyError) : String :=
  classifiedDetail error

/-- Lower and assemble one admitted rule from its parsed `text`, retaining named-type validity
resolution from the supplied world. Replay supplies the same registry used to prepare and evaluate
the document. -/
private def checkRuleWith (useErrorBinding : Bool) (model : DmModel) [FlatModel.Validity model.flat] (language : Language) (rule : DmRule)
    (text : Text) (world : World := { now := { epochMillis := 0 } }) :
    Lowering (CheckedResolvedValidationRule model.flat) := do
  let suppress := text.suppressed.contains "MVK_INVALID_COMPARE_DEC_PLACES"
  -- Static reads use the error field's scope (spec/07 §3); that scope must not create runtime
  -- iteration for a fixed expression reporting below a star (ConstructedDateValidityLocks).
  let admissionGroup ← if useErrorBinding || text.body.needsOrderedAdmission then
      errorGroupOf model.flat (← errorEntityOf language model.flat rule)
    else pure rule.group
  let bindingGroup := if useErrorBinding || text.body.hasHaving then admissionGroup else rule.group
  checkOrderedAdmission model.flat rule.group admissionGroup text.body suppress
  let condition ← lowerCondition model.flat rule.group suppress text.body world bindingGroup
  let errorEntity ← errorEntityOf language model.flat rule
  let some severity := severity? rule.severity | refuse "Severity" rule.severity
  match assembleResolvedValidationRuleFor model.flat condition errorEntity rule.errorCode severity
      { parts := [] } with
  | .ok checked => pure checked
  | .error error => refuse "RuleAssembly" error.refusalDetail

/-- Ordered authored admission uses the error field's scope from the first attempt, including refused reads.
Other rules retain the compatibility fallback; the declaring-group attempt resolves paths at the
declaring group. -/
@[no_expose] def checkRule (model : DmModel) [FlatModel.Validity model.flat] (language : Language) (rule : DmRule)
    (world : World := { now := { epochMillis := 0 } }) :
    Lowering (CheckedResolvedValidationRule model.flat) := do
  -- Admission and parsing do not depend on the attempt, so both attempts share them.
  admitDeclarations [rule.declaration]
  let text ← parseValidationText language rule.condition
  match checkRuleWith false model language rule text world with
  | .ok checked => .ok checked
  | .error refusal =>
      match checkRuleWith true model language rule text world with
      | .ok checked => .ok checked
      | .error boundRefusal =>
          -- A fully lowered row-bound tree reaches the rule gates; its refusal takes precedence
          -- over the declaring-group attempt's unbound read (H10 iteration-guard matrix). So does
          -- a bound refusal past the error field when the declaring-group one is a missing star:
          -- that level is the one the error field binds, so only the bound attempt judges the read
          -- as the Kernel does (spec/07 §3; SumOfProducts rows of inbound 2026-10-18,
          -- SPEC-2026-10-14-08). An error field that does not resolve binds nothing, so the
          -- declaring-group refusal stands.
          if boundRefusal.construct == "RuleAssembly" ||
              (refusal.kernelClass? == some KernelStaticDiagnostic.noWildcard.kernelCode &&
                boundRefusal.construct != "ErrorEntity") then
            .error boundRefusal
          else .error refusal

/-- The retained probe's message-address contract uses canonical text for exact pointers and its tool-owned fallback for partially known pointers (`KernelRuntimeProbe.address`, `A12Pointers.canonical`). A group entity renders its own path bare, its own first row included; a partially known one writes no coordinate for its own level, as the fallback writes none for a pointer's last segment (`formatPointer`). An unresolved root or fixed-group instance makes the pointer partial and writes `-5` at its group, `[1]` at every other nonrepeatable one. -/
def renderPointer (model : FlatModel) [FlatModel.Validity model] (pointer : RulePointer) (unresolvedInstance : Option GroupPath := none) :
    String :=
  match pointer.entity with
  | .group path => renderAt path []
  | .field field => match model.fieldWithId? field with
    | none => s!"#{field}"
    | some declaration => renderAt declaration.groupPath [declaration.name]
where
  renderAt (groupPath : GroupPath) (leaf : List String) : String :=
    let isPartial := unresolvedInstance.isSome || pointer.coordinates.any fun coordinate => match coordinate with
      | .concrete _ => false
      | .wildcard | .unknown | .parallelIteration => true
    let rec walk (prefix_ : GroupPath) (remaining : List String)
        (coordinates : List MessageRepetitionCoordinate) : List String :=
      match remaining with
      | [] => []
      | name :: rest =>
          let path := prefix_ ++ [name]
          if isPartial && leaf.isEmpty && rest.isEmpty then [name]
          else if model.declaresRepeatableGroupAt path then
            let label := match coordinates.head? with
              | some (.concrete index) => if index == 1 && !isPartial then name else s!"{name}[{index}]"
              | some .wildcard => s!"{name}[0]"
              | some .unknown => s!"{name}[-5]"
              | some .parallelIteration => s!"{name}[-6]"
              | none => s!"{name}[?]"
            label :: walk path rest coordinates.tail
          else if unresolvedInstance == some path then s!"{name}[-5]" :: walk path rest coordinates
          else (if isPartial then s!"{name}[1]" else name) :: walk path rest coordinates
    (if isPartial then "/" else "") ++
      "/".intercalate (walk [] groupPath pointer.coordinates ++ leaf)

/-- A field pointer's canonical text, as a message's reference channels carry it. -/
def renderFieldPointer (model : FlatModel) [FlatModel.Validity model] (pointer : MessagePointer) : String :=
  renderPointer model pointer pointer.unresolvedInstance

def observe (model : FlatModel) [FlatModel.Validity model] (message : FlatRuleMessage) : ObservedMessage :=
  { code := message.errorCode, pointer := renderPointer model message.errorAddress
    messageType := match message.messageType with
      | .value => "VALUE_ERROR"
      | .omission => "OMISSION_ERROR"
    severity := match message.severity with
      | .error => "ERROR" | .warning => "WARNING" | .info => "INFO" }

/-- The context full validation evaluates a scalar-plan rule's condition in, over the staged view of
`applyFullIndexPreliminary`. A fixed group operand reads its full-validation slice of the document, as the
addressed numeric route does for the same groups. This context has no error channel, so an addressing
error, which only a group below an unbound repeatable level could raise, reads as an unavailable group,
UNKNOWN rather than a fault. -/
def scalarFullValidationContext (world : World) (checked : CheckedDocument model)
    (selected : SelectedIndexPreliminaries checked := .direct checked) :
    AddressedValidationEvaluationContext model := {
  scalar := {
    fields := checked.flatContext.withWorld world
    groups := fun path => (checked.groupPresenceInput path [] .fullyRelevant false).toOption.map (·.derive) }
  outer := []
  input := .checked checked selected }

/-- A scalar-plan rule's condition verdict in the context `runRuleAt` evaluates it in, before the root
content gate that withholds a condition unable to fire on an empty root (spec/03 §A.4). `.inl` is a
reached temporal fault, which the rule reports as a runtime failure. For the analysis consumer
that separates a reachable condition from a firing rule (U03 Q-002). -/
def scalarConditionVerdict (world : World) (checked : CheckedDocument model)
    (rule : CheckedResolvedValidationRule model) (registry : CustomValidationRegistry model := {}) :
    Except String (Sum ScalarTemporalEvaluationFault Verdict) :=
  match checked.applyFullIndexPreliminary with
  | .error error => .error (repr error).pretty
  | .ok preliminary =>
      let context := rule.withCustomConditions
        (scalarFullValidationContext world preliminary.computationInput) .all registry
      match rule.core.condition.evalAddressedWithRepetitionNotUniqueResult context none with
      | .ok verdict => .ok (.inr verdict)
      | .error (.inr fault) => .ok (.inl fault)
      | .error (.inl error) => .error (repr error).pretty

/-- With the root content gate open, an addressed rule emits exactly what its condition verdict
determines. -/
theorem evalAddressedFullAt_of_gate_open {rule : ResolvedValidationRule model}
    {context : AddressedValidationEvaluationContext model} {hasContent : Bool} {errorPath : List Nat}
    (gate : (hasContent || rule.condition.canFireOnEmpty) = true) :
    rule.evalAddressedFullAt context hasContent errorPath =
      match rule.condition.evalAddressedWithRepetitionNotUniqueResult context none with
      | .ok verdict => pure (rule.emitAt errorPath verdict)
      | .error (.inl error) => throw error
      | .error (.inr _) => pure (rule.emitRuntimeFailureAt errorPath) := by
  have : (!hasContent && !rule.condition.canFireOnEmpty) = false := by
    cases hasContent <;> cases h : rule.condition.canFireOnEmpty <;> simp_all
  simp only [ResolvedValidationRule.evalAddressedFullAt, this]
  rfl

/-- With the root content gate closed, an addressed rule does not fire, whatever its condition's
verdict. -/
theorem evalAddressedFullAt_of_gate_closed {rule : ResolvedValidationRule model}
    {context : AddressedValidationEvaluationContext model} {hasContent : Bool} {errorPath : List Nat}
    (gate : (hasContent || rule.condition.canFireOnEmpty) = false) :
    rule.evalAddressedFullAt context hasContent errorPath = pure .notFired := by
  have : (!hasContent && !rule.condition.canFireOnEmpty) = true := by
    cases hasContent <;> cases h : rule.condition.canFireOnEmpty <;> simp_all
  simp only [ResolvedValidationRule.evalAddressedFullAt, this]
  rfl

/-- Run one checked rule over a checked document on its certified iteration plan, keeping the
environment each message fired at, which its reference channels are projected from. -/
def runRuleAt (world : World) (checked : CheckedDocument model)
    (rule : CheckedResolvedValidationRule model) (registry : CustomValidationRegistry model := {}) :
    Except String (List (Env × FlatRuleMessage)) :=
  match rule.ordinaryIterationPlan with
  | .rows _ =>
      match rule.evalOrdinaryRepeatableFull checked (some world) registry with
      | .ok rows => .ok (rows.filterMap fun (environment, outcome) => outcome.message?.map (environment, ·))
      | .error error => .error (repr error).pretty
  | .once _ =>
      match rule.evalOrdinaryOnceFull checked (some world) registry with
      | .ok (environment, outcome) => .ok (outcome.message?.toList.map (environment, ·))
      | .error error => .error (repr error).pretty
  | .scalar =>
      -- The scalar plan reads full validation's staged view too, as the row and once plans do
      -- (spec/10 §5).
      match checked.applyFullIndexPreliminary with
      | .error error => .error (repr error).pretty
      | .ok preliminary =>
          let checked := preliminary.computationInput
          let context := scalarFullValidationContext world checked
          match rule.ordinaryOnceRootHasContent checked [] with
          | .error error => .error (repr error).pretty
          | .ok hasContent =>
              match rule.evalAddressedFull context hasContent registry with
              | .ok outcome => .ok (outcome.message?.toList.map ([], ·))
              | .error error => .error (repr error).pretty


/-- `runRuleAt` over full validation's inputs built once for the document, for a caller running many
rules over one document. -/
def runRuleAtWith (world : World) (input : FullValidationInput model)
    (rule : CheckedResolvedValidationRule model) (registry : CustomValidationRegistry model := {}) :
    Except String (List (Env × FlatRuleMessage)) :=
  match rule.ordinaryIterationPlan with
  | .rows _ =>
      match rule.evalOrdinaryRepeatableFullWith input (some world) registry with
      | .ok rows => .ok (rows.filterMap fun (environment, outcome) => outcome.message?.map (environment, ·))
      | .error error => .error (repr error).pretty
  | .once _ =>
      match rule.evalOrdinaryOnceFullWith input (some world) registry with
      | .ok (environment, outcome) => .ok (outcome.message?.toList.map (environment, ·))
      | .error error => .error (repr error).pretty
  | .scalar =>
      let checked := input.document
      -- The document's selected index preliminaries, derived once for every rule: without them each keyed
      -- read derived its own from the whole document (scaling guard, 2026-11-16).
      let context := scalarFullValidationContext world checked input.selected
      match rule.ordinaryOnceRootHasContent checked [] with
      | .error error => .error (repr error).pretty
      | .ok hasContent =>
          match rule.evalAddressedFull context hasContent registry with
          | .ok outcome => .ok (outcome.message?.toList.map ([], ·))
          | .error error => .error (repr error).pretty

/-- `runRule` over full validation's inputs built once for the document. -/
def runRuleWith (world : World) (input : FullValidationInput model)
    (rule : CheckedResolvedValidationRule model) (registry : CustomValidationRegistry model := {}) :
    Except String (List FlatRuleMessage) :=
  (runRuleAtWith world input rule registry).map (·.map (·.2))

/-- Run one checked rule over a checked document on its certified iteration plan. -/
def runRule (world : World) (checked : CheckedDocument model)
    (rule : CheckedResolvedValidationRule model) (registry : CustomValidationRegistry model := {}) :
    Except String (List FlatRuleMessage) :=
  (runRuleAt world checked rule registry).map (·.map (·.2))

end A12Kernel.Dm
