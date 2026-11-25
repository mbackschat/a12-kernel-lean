module

public import A12Kernel.Elaboration.ValidationMessageAuthoring
public import A12Kernel.Elaboration.ValidationCondition.Reference

@[expose] public section

namespace A12Kernel

/-- Inputs belonging to one firing row. The prepared checker owns conversion failures; the raw
document preserves category lookup independently of those failures (MainValidatorController.substIndexFieldRef). -/
structure ValidationMessageRowContext (model : FlatModel)
    (compilePattern : StringPatternCompiler) where
  environment : Env
  document : Document
  prepared : PreparedFlatStringContext model compilePattern
  locale : String
  displayEnumerations : Bool := true
  parallelIndexToken : Option String := none
  references : Option MessageReferenceInputs := none
  /-- Levels whose row the firing leaves absent: a parallel join's unmatched side. A read below one
  renders as an absent cell. A parallel caller builds the context with `ResolvedParallelIndexRow.messageContext`. -/
  absentLevels : List RepeatableLevel := []

inductive ValidationMessageRenderingError where
  | environment (error : EnvBindingError)
  | unsupportedIndexType
  | unsupportedDisplayLocale (locale : String)
  | reference (error : ReferenceProjectionError)
  | invalidGroupBinding
  /-- A keyed reference's key selects no row. `toRenderPartAt` renders that value or category empty, so
  the fault never leaves a render plan. -/
  | unresolvedSelection
  /-- An unkeyed read lies below an absent level. `toRenderPartAt` renders that value or category as an
  absent cell's, so the fault never leaves a render plan. -/
  | absentRow
  deriving Repr, DecidableEq

namespace ValidationMessageRowContext

/-- Ordinary iteration reads the declared index address in the current parent; a parallel key
replaces that read. Missing input and present-empty index text both render empty. -/
def indexToken (context : ValidationMessageRowContext model compilePattern)
    (binding : MessageIndexBinding) : Except ValidationMessageRenderingError (Option String) := do
  let token ← match context.parallelIndexToken with
    | some token => pure (some token)
    | none => do
        let path ← (context.environment.pathForScope binding.declaration.repeatableScope).mapError .environment
        pure (context.document.rawCells { field := binding.declaration.id, path })
  pure (token.filter (!·.isEmpty))

/-- Reuse the declaration's formal checker before value conversion. Index substitution suppresses
failed conversion to empty, whereas category substitution only consults its stored-token map. -/
def indexDisplay (context : ValidationMessageRowContext model compilePattern)
    (binding : MessageIndexBinding) (token : String) :
    Except ValidationMessageRenderingError (Option String) := do
  let raw ← match binding.declaration.policy.kind with
    | .string => pure (RawCell.parsed (.str token))
    | .enumeration => pure (RawCell.parsed (.enum token))
    | _ => throw .unsupportedIndexType
  let checked := (context.prepared.checkContext context.locale {
    read := fun field => if field == binding.declaration.id then raw else .empty
  }).read binding.declaration.id
  if !checked.findings.isEmpty then return none
  match binding.declaration.enumeration with
  | none => pure (some token)
  | some source =>
      if !context.displayEnumerations || source.displayFacts.isEmpty then return some token
      if !source.displayFacts.any (·.locale == context.locale) then
        throw (.unsupportedDisplayLocale context.locale)
      pure ((source.displayFacts.find? (fun fact =>
        fact.locale == context.locale && fact.stored == token)).map (·.display))

def groupIndex (context : ValidationMessageRowContext model compilePattern)
    (group : GroupPath) : Except ValidationMessageRenderingError Nat :=
  match model.repeatableGroupAtPath? group with
  | some declaration =>
      if declaration.repeatability.any (· > 1) then
        (context.environment.bindingAt declaration.level).mapError .environment
      else pure 1
  | none => pure 1

def selectedGroupIndex (context : ValidationMessageRowContext model compilePattern)
    (group : GroupPath) (key : CheckedSemanticIndexKey) :
    Except ValidationMessageRenderingError MessageRepetitionCoordinate := do
  let some inputs := context.references | throw (.reference .missingIndexContext)
  let some declaration := model.repeatableGroupAtPath? group
    | throw .invalidGroupBinding
  let some index := declaration.indexField | throw .invalidGroupBinding
  let some indexDeclaration := model.fieldWithId? index | throw .invalidGroupBinding
  let (_, coordinate, _) ← (inputs.resolveIndex declaration indexDeclaration key context.environment).mapError .reference
  pure coordinate

/-- A message reads an unbound level at its first row, whether or not that row exists, while a
duplicate or zero binding stays structural (rules `RS01`, `RS01C` on two documents). -/
private def messageCoordinate (context : ValidationMessageRowContext model compilePattern)
    (level : RepeatableLevel) : Except ValidationMessageRenderingError Nat :=
  if context.absentLevels.contains level then throw .absentRow else
  match context.environment.bindingAt level with
  | .ok coordinate => pure coordinate
  | .error (.missingBinding _) => pure 1
  | .error error => throw (.environment error)

/-- The row a read reference renders. An unkeyed one reads the firing environment's binding of its own
levels, which a parallel caller extends with the joined partner row; a keyed one reads the row its key
selects through the shared message cache
([checkpoint](../../docs/sources/message-parameter-rendering-probes.md#src-message-parameter-rows-k15)).
Levels below the keyed group read like unkeyed ones. That is assumed, not measured: a keyed field of a
deeper group refuses its value statically and renders its name without a row. A key over a root or
fixed-group index selects no repetition, so its name form renders at the firing row as an unkeyed one
does ([single-instance key](../../docs/sources/model-structure-and-declaration-probes.md#src-single-instance-key),
rule `LM1`); its suffixed forms are refused at authoring. -/
@[no_expose] def referencePath (context : ValidationMessageRowContext model compilePattern)
    (reference : CheckedValidationMessageReference model condition) :
    Except ValidationMessageRenderingError (List Nat) := do
  let unkeyed := reference.declaration.repeatableScope.mapM context.messageCoordinate
  match reference.key with
  | none => unkeyed
  | some key =>
      let some inputs := context.references | throw (.reference .missingIndexContext)
      match model.semanticIndexGroupForPath? reference.declaration.groupPath with
      | none => throw .invalidGroupBinding
      | some (.single _ _) => unkeyed
      | some (.repeatable group) =>
          let some index := group.indexField | throw .invalidGroupBinding
          let some indexDeclaration := model.fieldWithId? index | throw .invalidGroupBinding
          match ← (inputs.resolveIndex group indexDeclaration key context.environment).mapError .reference with
          | (parent, .concrete row, _) =>
              let deeper := reference.declaration.repeatableScope.drop (parent.length + 1)
              pure (parent ++ [row] ++ (← deeper.mapM context.messageCoordinate))
          | _ => throw .unresolvedSelection

end ValidationMessageRowContext

/-- The environment a parallel firing renders its message at: every joined row's bindings, so a read
of a partner group renders the joined row rather than the firing row's coordinate
([checkpoint](../../docs/sources/message-parameter-rendering-probes.md#src-message-parameter-rows-k15), rule
`RPar`; [partner-control checkpoint](../../docs/sources/key-join-and-parallel-probes.md#src-partner-controls),
`Tok`). The sides share their outer frame, whose binding is kept once. A side the join leaves
missing binds nothing; `absentLevels` names its level so that a read of it renders an absent cell rather
than that level's first row. -/
def ResolvedParallelIndexRow.messageEnvironment (row : ResolvedParallelIndexRow) : Env :=
  (row.sides.flatMap (·.environment.toList)).foldl
    (fun bound side => bound ++ side.filter fun (level, _) => !bound.any (·.1 == level)) []

/-- The level of each side for which no row carries the joined key. On kernel 31.1.1 a value read there renders
the field format's default, as a missing value does (`0`, `0.00`, the empty text), and an Enumeration's value
and category render empty, under both strategies
([checkpoint](../../docs/sources/message-parameter-rendering-probes.md#src-unmatched-parallel-side)). A side
whose key is duplicated or unavailable also binds no row but is not absent: neither is measured, and it keeps
the unbound level's first-row reading. -/
def ResolvedParallelIndexRow.absentLevels (row : ResolvedParallelIndexRow) : List RepeatableLevel :=
  row.sides.filterMap fun side =>
    if side.environment.isNone && !side.duplicatePointer && side.unavailableKey.isNone then some side.group.level
    else none

/-- The row context a parallel firing renders its message at, built from the joined row alone so that its
bindings and its absent sides cannot be supplied apart. -/
def ResolvedParallelIndexRow.messageContext (row : ResolvedParallelIndexRow) (document : Document)
    (prepared : PreparedFlatStringContext model compilePattern) (locale : String)
    (references : Option MessageReferenceInputs) : ValidationMessageRowContext model compilePattern :=
  { environment := row.messageEnvironment, absentLevels := row.absentLevels, document, prepared, locale, references }

/-- Resolve message coordinates at the firing environment, then substitute opaque display text. -/
def CheckedValidationMessagePart.toRenderPartAt
    (part : CheckedValidationMessagePart model condition)
    (context : ValidationMessageRowContext model compilePattern)
    (inputs : ValidationMessageInputs) : Except ValidationMessageRenderingError MessageRenderPart := do
  match part with
  | .indexField access =>
      let token ← context.indexToken access.binding
      let display ← match access.suffix, token with
        | .value, some token => context.indexDisplay access.binding token
        | _, _ => pure none
      pure (part.toRenderPartWithGroupIndex { inputs with
        fieldValue := fun _ => { displayValue := display, defaultDisplay := "" }
        fieldStoredToken := fun _ => token } (fun _ => 1) (fun _ => []))
  | .group access =>
      match access.key with
      | none =>
          let coordinate ← context.groupIndex access.group
          pure (part.toRenderPartWithGroupIndex inputs (fun _ => coordinate) (fun _ => []))
      | some key =>
          match ← context.selectedGroupIndex access.group key with
          | .concrete coordinate => pure (.group { repetitionIndex := coordinate })
          | .unknown => pure (.text "?")
          | .wildcard | .parallelIteration => throw .invalidGroupBinding
  | .fieldValue reference =>
      -- Kernel 31.1.1 renders a value whose key selects no row as the empty text, beside the rule's own
      -- message (a12-dmkits `MessageParameterRowDiffTest` at `1124b523f`, KF668); 30.8.1 faulted the rule.
      match context.referencePath reference with
      | .ok path => pure (part.toRenderPartWithGroupIndex inputs (fun _ => 1) (fun _ => path))
      | .error .unresolvedSelection => pure (.text "")
      | .error .absentRow =>
          pure (part.toRenderPartWithGroupIndex
            { inputs with fieldValue := fun cell => { inputs.fieldValue cell with displayValue := none } }
            (fun _ => 1) (fun _ => []))
      | .error error => throw error
  | .fieldCategory access =>
      -- A key selecting no row renders an empty category rather than faulting (rule `RMissC`).
      match context.referencePath access.reference with
      | .ok path => pure (part.toRenderPartWithGroupIndex inputs (fun _ => 1) (fun _ => path))
      | .error .unresolvedSelection | .error .absentRow =>
          pure (part.toRenderPartWithGroupIndex { inputs with fieldStoredToken := fun _ => none }
            (fun _ => 1) (fun _ => []))
      | .error error => throw error
  | _ => pure (part.toRenderPartWithGroupIndex inputs (fun _ => 1) (fun _ => []))

def CheckedValidationMessageTemplate.toRenderPlanAt
    (template : CheckedValidationMessageTemplate model condition)
    (context : ValidationMessageRowContext model compilePattern)
    (inputs : ValidationMessageInputs) : Except ValidationMessageRenderingError MessageRenderPlan := do
  pure { parts := ← template.parts.mapM (·.toRenderPartAt context inputs) }

end A12Kernel
