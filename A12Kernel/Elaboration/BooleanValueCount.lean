module

public import A12Kernel.Elaboration.ValueCountAdmission
public import A12Kernel.Semantics.ValueCountInputs
public import A12Kernel.Elaboration.NumericScale
public import A12Kernel.Elaboration.TokenEntityList
public import A12Kernel.Semantics.NumericAggregate

public section
/-! # Checked Boolean/Confirm value counts

This consumer applies the common checked field-entity list to Boolean/Confirm `NumberOfValueInFields`. It reuses the generic value-count fold only after its distinct static family gate: `True` admits Boolean and Confirm, while `False` admits Boolean only. Direct, plain-star, and filtered-star operands project already-checked scalar values to fixed canonical tokens and never re-read stored text or model-declared display tokens.
-/

namespace A12Kernel

/-- A Boolean/Confirm value count uses the common direct/star/group field-list shape before applying its distinct kind gate. -/
abbrev SurfaceBooleanValueCountSource := SurfaceFieldEntitySource

/-- Static failures specific to the Boolean/Confirm value-count family. -/
inductive BooleanValueCountElabError where
  | shape (error : FieldEntityShapeElabError)
  | fieldKindMismatch (path : List String) (expected : Bool)
      (actual : SurfaceScalarKind)
  | having (error : CorrelationElabError)
  /-- A group slot whose recursive subtree declares no field, reached only as `RuleGroup` in a rule declared at an empty repeatable group, since the shared shape refuses an explicit empty starred group first. -/
  | groupExpansionEmpty (path : List String)
  | incoherentCore
  deriving Repr, DecidableEq

/-- Select one declaration admitted by the Boolean/Confirm constant-specific gate. Returning the
    declaration itself lets a group certify that its retained expansion omitted nothing. -/
def FlatFieldDecl.toBooleanValueCountField? (expected : Bool)
    (declaration : FlatFieldDecl) : Option FlatFieldDecl :=
  if booleanValueCountKindAllowed expected declaration.policy.kind then
    some declaration
  else
    none

/-- One checked direct Boolean/Confirm operand. The list's shape decided which reading scope binds its
levels: the rule instance or the computation target. -/
structure CheckedBooleanValueCountField (model : FlatModel)
    (expected : Bool) where
  declaration : FlatFieldDecl
  admitted :
    model.ownsField declaration.toPresenceField = true
  kindAllowed :
    booleanValueCountKindAllowed expected declaration.policy.kind = true

/-- One checked starred Boolean/Confirm operand with its exact optional filter. -/
structure CheckedBooleanValueCountStarSource (model : FlatModel)
    (expected : Bool) where
  source : CheckedStarFieldPath model
  declaringGroup : GroupPath
  bindingGroup : GroupPath := declaringGroup
  filter : Option (CheckedStarHaving model source bindingGroup)
  kindAllowed :
    booleanValueCountKindAllowed expected source.declaration.policy.kind = true

/-- One authored group slot certified as a nonempty recursive expansion whose every declaration is
    admitted by the Boolean constant's kind gate. The authored reference remains the operand;
    `first` and `rest` are the declaration-level certificate used by runtime and consumers. -/
structure CheckedBooleanValueCountGroup (model : FlatModel)
    (expected : Bool) where
  source : CheckedEntityGroupSource model
  first : FlatFieldDecl
  rest : List FlatFieldDecl
  expansionOwned :
    (model.groupSubtreeFields source.groupPath).filterMap
      (FlatFieldDecl.toBooleanValueCountField? expected) = first :: rest
  expansionAllAllowed :
    (model.groupSubtreeFields source.groupPath).all
      (fun declaration =>
        (declaration.toBooleanValueCountField? expected).isSome) = true

namespace CheckedBooleanValueCountGroup

def groupPath (group : CheckedBooleanValueCountGroup model expected) : GroupPath :=
  group.source.groupPath

def isStarred (group : CheckedBooleanValueCountGroup model expected) : Bool :=
  group.source.isStarred

def fields (group : CheckedBooleanValueCountGroup model expected) :
    List FlatFieldDecl :=
  group.first :: group.rest

def referencesField (group : CheckedBooleanValueCountGroup model expected)
    (field : FieldId) : Bool :=
  group.fields.any (·.id == field)

end CheckedBooleanValueCountGroup

/-- The selected extent retains every declaration; the authored constant certifies the whole
Boolean/Confirm expansion before any runtime cell is counted (spec/04 value counts). -/
structure CheckedSelectedBooleanCountEntity (model : FlatModel) (expected : Bool) where
  private mk ::
  source : Sum (CheckedSemanticIndexSource model) (CheckedKeyedEntityExtent model)
  kindAllowed : (match source with
    | .inl source => [source.targetDeclaration]
    | .inr source => source.declarations).all (fun d => booleanValueCountKindAllowed expected d.policy.kind) = true
  nonempty : (match source with
    | .inl source => [source.targetDeclaration]
    | .inr source => source.declarations).isEmpty = false

namespace CheckedSelectedBooleanCountEntity

def declarations (source : CheckedSelectedBooleanCountEntity model expected) : List FlatFieldDecl :=
  match source.source with | .inl source => [source.targetDeclaration] | .inr source => source.declarations

def path (source : CheckedSelectedBooleanCountEntity model expected) : List String :=
  match source.source with | .inl source => source.targetDeclaration.path | .inr source => source.entityPath

def isAlreadyMany (source : CheckedSelectedBooleanCountEntity model expected) : Bool :=
  match source.source with | .inl _ => false | .inr _ => true

def referencesField (source : CheckedSelectedBooleanCountEntity model expected) (field : FieldId) : Bool :=
  match source.source with | .inl source => source.referencesField field | .inr source => source.referencesField field

def certify (expected : Bool)
    (source : Sum (CheckedSemanticIndexSource model) (CheckedKeyedEntityExtent model)) :
    Except BooleanValueCountElabError (CheckedSelectedBooleanCountEntity model expected) := do
  let declarations := match source with | .inl source => [source.targetDeclaration] | .inr source => source.declarations
  if allowed : declarations.all (fun d => booleanValueCountKindAllowed expected d.policy.kind) = true then
    if nonempty : declarations.isEmpty = false then
      pure { source, kindAllowed := allowed, nonempty }
    else throw (.groupExpansionEmpty (match source with | .inl source => source.targetDeclaration.path | .inr source => source.entityPath))
  else
    match declarations.find? (fun d => !booleanValueCountKindAllowed expected d.policy.kind) with
    | some d => throw (.fieldKindMismatch d.path expected d.policy.kind.surfaceKind)
    | none => throw .incoherentCore

end CheckedSelectedBooleanCountEntity

/-- One checked Boolean/Confirm entity-list operand. -/
inductive CheckedBooleanValueCountOperand (model : FlatModel)
    (expected : Bool) where
  | field (source : CheckedBooleanValueCountField model expected)
  | selected (source : CheckedSelectedBooleanCountEntity model expected)
  | star (source : CheckedBooleanValueCountStarSource model expected)
  | group (source : CheckedBooleanValueCountGroup model expected)

namespace CheckedBooleanValueCountOperand

def declarations :
    CheckedBooleanValueCountOperand model expected → List FlatFieldDecl
  | .field source => [source.declaration]
  | .selected source => source.declarations
  | .star source => [source.source.declaration]
  | .group source => source.fields

def directField? :
    CheckedBooleanValueCountOperand model expected → Option FlatFieldDecl
  | .field source => some source.declaration
  | .selected _ | .star _ | .group _ => none

def directFieldId? :
    CheckedBooleanValueCountOperand model expected → Option FieldId
  | .field source => some source.declaration.id
  | .selected _ | .star _ | .group _ => none

def isAlreadyMany : CheckedBooleanValueCountOperand model expected → Bool
  | .field _ => false
  | .selected source => source.isAlreadyMany
  | .star _ | .group _ => true

def groupSlot? : CheckedBooleanValueCountOperand model expected →
    Option (CheckedBooleanValueCountGroup model expected)
  | .group source => some source
  | .field _ | .selected _ | .star _ => none

def hasHaving : CheckedBooleanValueCountOperand model expected → Bool
  | .field _ | .selected _ => false
  | .star source => source.filter.isSome
  | .group _ => false

/-- Whether this slot reads `field`. `filterReads` decides which of a filter's reads count: every
    read for a dependency or pointer, only the marked ones for the rule's error-field gates. -/
def referencesField (checked :
    CheckedBooleanValueCountOperand model expected) (field : FieldId)
    (filterReads : CorrelatedHaving → FieldId → Bool := CorrelatedHaving.referencesField) :
    Bool :=
  match checked with
  | .field source => source.declaration.id == field
  | .selected source => source.referencesField field
  | .star source =>
      source.source.declaration.id == field ||
        match source.filter with
        | none => false
        | some having => filterReads having.condition field
  | .group source => source.referencesField field

end CheckedBooleanValueCountOperand

def firstDuplicateDirectBooleanValueCountField? :
    List (CheckedBooleanValueCountOperand model expected) → Option FieldId
  | operands => firstDuplicateDirectField?
      (fun operand => operand.directFieldId?) operands

private def certifyBooleanValueCountGroup (model : FlatModel)
    (expected : Bool) (source : CheckedEntityGroupSource model) :
    Except BooleanValueCountElabError
      (CheckedBooleanValueCountOperand model expected) :=
  let declarations := model.groupSubtreeFields source.groupPath
  match declarations.find? fun declaration =>
      !booleanValueCountKindAllowed expected declaration.policy.kind with
  | some declaration =>
      throw (.fieldKindMismatch declaration.path expected
        declaration.policy.kind.surfaceKind)
  | none =>
      if hAll : declarations.all
          (fun declaration =>
            (declaration.toBooleanValueCountField? expected).isSome) = true then
        match hExpansion : declarations.filterMap
            (FlatFieldDecl.toBooleanValueCountField? expected) with
        | [] => throw (.groupExpansionEmpty source.groupPath)
        | first :: rest =>
            pure (.group {
              source
              first
              rest
              expansionOwned := hExpansion
              expansionAllAllowed := hAll })
      else
        throw .incoherentCore

private def certifyBooleanValueCountOperand (model : FlatModel) [FlatModel.Validity model]
    (declaringGroup bindingGroup : GroupPath) (expected : Bool) :
    ResolvedFieldEntityOperand model →
      Except BooleanValueCountElabError
        (CheckedBooleanValueCountOperand model expected)
  | .indexed source _ => .selected <$> CheckedSelectedBooleanCountEntity.certify expected (.inl source)
  | .keyed source _ => .selected <$> CheckedSelectedBooleanCountEntity.certify expected (.inr source)
  | .field declaration _ =>
      if hKind :
          booleanValueCountKindAllowed expected declaration.policy.kind = true then
        if hAdmitted :
            model.ownsField declaration.toPresenceField = true then
          pure (.field { declaration, admitted := hAdmitted, kindAllowed := hKind })
        else
          throw .incoherentCore
      else
        throw (.fieldKindMismatch declaration.path expected
          declaration.policy.kind.surfaceKind)
  | .star source _ =>
      if hKind :
          booleanValueCountKindAllowed expected source.declaration.policy.kind =
            true then do
        pure (.star {
          source
          declaringGroup
          bindingGroup
          filter := none
          kindAllowed := hKind })
      else
        throw (.fieldKindMismatch source.declaration.path expected
          source.declaration.policy.kind.surfaceKind)
  | .starHaving source having _ =>
      if hKind :
          booleanValueCountKindAllowed expected source.declaration.policy.kind =
            true then do
        let filter ←
          elaborateStarHavingCore model declaringGroup source having bindingGroup
            |>.mapError .having
        pure (.star {
          source
          declaringGroup
          bindingGroup
          filter := some filter
          kindAllowed := hKind })
      else
        throw (.fieldKindMismatch source.declaration.path expected
          source.declaration.policy.kind.surfaceKind)
  | .group reference =>
      certifyBooleanValueCountGroup model expected (.fixed reference)
  | .starredGroup source =>
      certifyBooleanValueCountGroup model expected (.starred source)
  | .starredGroupPresence source =>
      certifyBooleanValueCountGroup model expected (.starredPresence source)

private def certifyBooleanValueCountOperands (model : FlatModel)
    (declaringGroup bindingGroup : GroupPath) (expected : Bool) :
    List (ResolvedFieldEntityOperand model) →
      Except BooleanValueCountElabError
        (List (CheckedBooleanValueCountOperand model expected))
  | [] => pure []
  | operand :: remaining => do
      pure ((← certifyBooleanValueCountOperand model declaringGroup bindingGroup expected operand) ::
        (← certifyBooleanValueCountOperands model declaringGroup bindingGroup expected remaining))

/-- A model-owned Boolean/Confirm `NumberOfValueInFields` source retaining direct/star/group order and optional per-star filters. -/
structure CheckedBooleanValueCountSource (model : FlatModel) where
  expected : Bool
  first : CheckedBooleanValueCountOperand model expected
  rest : List (CheckedBooleanValueCountOperand model expected)
  modelWellFormed : model.validate.isOk = true
  requiredMultiplicity : (first.isAlreadyMany || !rest.isEmpty) = true
  uniqueDirectOperands :
    firstDuplicateDirectBooleanValueCountField? (first :: rest) = none

/-- The measured one-axis Boolean-group computation shape: a starred group, repeatable or fixed below
    its star, whose every declaration repeats at that one axis and no deeper. The group certificate
    already owns the constant-specific field-kind gate, and a fixed group has its own carrier. -/
def measuredBooleanValueCountStarredGroupShape
    (group : CheckedBooleanValueCountGroup model expected) : Bool :=
  let oneAxis (path : StarPath) :=
    path.axes.length == 1 &&
      (group.fields.all fun declaration =>
        declaration.repeatableScope == path.axes.map (·.level))
  match group.source with
  | .starred source => oneAxis source.path
  | .starredPresence source => oneAxis source.path
  | .fixed _ => false

/-- A measured Boolean-group computation form with one repeatable axis, no deeper repeated
    declaration, and the group certificate's constant-specific field kinds. The fixed below-star
    form joined the repeatable terminal once the Kernel computed it on the expansion account
    ([checkpoint](../../docs/sources/group-list-and-capacity-probes.md#src-below-star-group-computation)). -/
structure CheckedBooleanValueCountStarredGroupSource
    (model : FlatModel) (expected : Bool) where
  group : CheckedBooleanValueCountGroup model expected
  measuredShape : measuredBooleanValueCountStarredGroupShape group = true
  modelWellFormed : model.validate.isOk = true

/-- The measured fixed computation boundary: exactly two direct nonrepeatable declarations in the
    authored terminal group, with Boolean then Confirm for `True` or two Booleans for `False`. -/
def measuredBooleanValueCountFixedGroupShape
    (reference : ResolvedGroupReference)
    (group : CheckedBooleanValueCountGroup model expected) : Bool :=
  group.fields.length == 2 &&
    (group.fields.all fun declaration =>
      declaration.groupPath == reference.path &&
        declaration.repeatableScope.isEmpty) &&
    group.fields.map (·.policy.kind) ==
      if expected then [.boolean, .confirm] else [.boolean, .boolean]

/-- One measured fixed Boolean-group computation. The source equality excludes starred carriers,
    while `measuredShape` keeps recursive and repeatable expansions outside this first runtime slice. -/
structure CheckedBooleanValueCountFixedGroupSource
    (model : FlatModel) (expected : Bool) where
  reference : ResolvedGroupReference
  group : CheckedBooleanValueCountGroup model expected
  sourceOwned : group.source = .fixed reference
  measuredShape :
    measuredBooleanValueCountFixedGroupShape reference group = true
  modelWellFormed : model.validate.isOk = true

abbrev CheckedTrueValueCountStarredGroupSource (model : FlatModel) :=
  CheckedBooleanValueCountStarredGroupSource model true

abbrev CheckedFalseValueCountStarredGroupSource (model : FlatModel) :=
  CheckedBooleanValueCountStarredGroupSource model false

abbrev CheckedTrueValueCountFixedGroupSource (model : FlatModel) :=
  CheckedBooleanValueCountFixedGroupSource model true

abbrev CheckedFalseValueCountFixedGroupSource (model : FlatModel) :=
  CheckedBooleanValueCountFixedGroupSource model false

namespace CheckedBooleanValueCountSource

def operands (checked : CheckedBooleanValueCountSource model) :
    List (CheckedBooleanValueCountOperand model checked.expected) :=
  checked.first :: checked.rest

def bindingScopes (checked : CheckedBooleanValueCountSource model) : List (List RepeatableLevel) :=
  checked.operands.flatMap fun
    | .field source => [source.declaration.repeatableScope]
    | .selected selected => match selected.source with
      | .inl source => source.bindingScopes | .inr source => source.bindingScopes
    | .star source => source.source.bindingScope ::
        (source.filter.toList.flatMap fun filter =>
          (CorrelatedHaving.outerIterationScopes model filter.condition).filterMap id)
    | .group source => [source.source.bindingScope]

def directFields? (checked : CheckedBooleanValueCountSource model) :
    Option (List FlatFieldDecl) :=
  checked.operands.mapM CheckedBooleanValueCountOperand.directField?

def hasHaving (checked : CheckedBooleanValueCountSource model) : Bool :=
  checked.operands.any CheckedBooleanValueCountOperand.hasHaving

end CheckedBooleanValueCountSource

/-- Resolve the common direct/star/group entity-list shape and certify its constant-specific Boolean/Confirm family. -/
def elaborateBooleanValueCountSource (model : FlatModel) [FlatModel.Validity model]
    (declaringGroup : GroupPath) (expected : Bool)
    (authored : SurfaceBooleanValueCountSource) (fixedTargetGroup? : Option GroupPath := none)
    (writtenGroup : GroupPath := declaringGroup) (bindingGroup? : Option GroupPath := none) :
    Except BooleanValueCountElabError
      (CheckedBooleanValueCountSource model) := do
  let bindingGroup? := bindingGroup?.or fixedTargetGroup?
  let shape ←
    elaborateFieldEntityShapeIn model declaringGroup
      (bindingGroup?.map model.repeatableScopeForGroupPath |>.getD [])
      authored (fixedTargetGroup? := fixedTargetGroup?)
      (writtenGroup := writtenGroup)
      (groupReadScope := if bindingGroup?.isSome && fixedTargetGroup?.isNone then .ruleBound else .scalar)
    |>.mapError .shape
  let first ←
    certifyBooleanValueCountOperand model declaringGroup (bindingGroup?.getD declaringGroup) expected shape.first
  let rest ←
    certifyBooleanValueCountOperands model declaringGroup (bindingGroup?.getD declaringGroup) expected shape.rest
  if hMultiplicity : (first.isAlreadyMany || !rest.isEmpty) = true then
    match hDuplicate :
        firstDuplicateDirectBooleanValueCountField? (first :: rest) with
    | some _ => throw .incoherentCore
    | none => pure {
        expected
        first
        rest
        modelWellFormed := shape.modelWellFormed
        requiredMultiplicity := hMultiplicity
        uniqueDirectOperands := hDuplicate }
  else
    throw .incoherentCore

/-- Resolve the measured two-field fixed Boolean/Confirm group computation without widening to a
    recursive, repeatable, starred, or mixed entity-list route. -/
def elaborateBooleanValueCountFixedGroupSource (model : FlatModel)
    (declaringGroup : GroupPath) (expected : Bool)
    (authored : SurfaceGroupReference) :
    Except BooleanValueCountElabError
      (CheckedBooleanValueCountFixedGroupSource model expected) := do
  -- The declaring group, not the target, places a refusal here; no row measures this carrier's
  -- placement ([SG9](../../docs/gaps/paths-and-groups.md)).
  let shape ← elaborateFieldEntityShape model declaringGroup {
    first := .group authored
    rest := [] } (writtenGroup := declaringGroup) |>.mapError .shape
  match shape.first, shape.rest with
  | .group reference, [] =>
      let operand ←
        certifyBooleanValueCountGroup model expected (.fixed reference)
      match operand with
      | .group group =>
          match hSource : group.source with
          | .fixed fixed =>
              if hMeasured :
                  measuredBooleanValueCountFixedGroupShape fixed group = true then
                pure {
                  reference := fixed
                  group
                  sourceOwned := hSource
                  measuredShape := hMeasured
                  modelWellFormed := shape.modelWellFormed }
              else throw .incoherentCore
          | .starred _ | .starredPresence _ => throw .incoherentCore
      | .field _ | .selected _ | .star _ => throw .incoherentCore
  | _, _ => throw .incoherentCore

/-- Resolve the measured two-field fixed `True` Boolean/Confirm group computation. -/
def elaborateTrueValueCountFixedGroupSource (model : FlatModel)
    (declaringGroup : GroupPath) (authored : SurfaceGroupReference) :
    Except BooleanValueCountElabError
      (CheckedTrueValueCountFixedGroupSource model) :=
  elaborateBooleanValueCountFixedGroupSource
    model declaringGroup true authored

/-- Resolve the measured two-field fixed `False` Boolean group computation. -/
def elaborateFalseValueCountFixedGroupSource (model : FlatModel)
    (declaringGroup : GroupPath) (authored : SurfaceGroupReference) :
    Except BooleanValueCountElabError
      (CheckedFalseValueCountFixedGroupSource model) :=
  elaborateBooleanValueCountFixedGroupSource
    model declaringGroup false authored

/-- Resolve one measured Boolean-group value-count computation shape without widening fixed groups, mixed lists, or unmeasured declarations. -/
def elaborateBooleanValueCountStarredGroupSource (model : FlatModel)
    (declaringGroup : GroupPath) (expected : Bool)
    (authored : SurfaceStarGroupPath) :
    Except BooleanValueCountElabError
      (CheckedBooleanValueCountStarredGroupSource model expected) := do
  let source ← match ← elaborateStarredGroupOperandSource model declaringGroup authored
      |>.mapError fun error => .shape (.starredGroup error) with
    | .terminalRepeatable starred => pure (CheckedEntityGroupSource.starred starred)
    | .terminalPresence presence => pure (.starredPresence presence)
  match ← certifyBooleanValueCountGroup model expected source with
  | .group group =>
      if hMeasured : measuredBooleanValueCountStarredGroupShape group = true then
        if hModel : model.validate.isOk = true then
          pure { group, measuredShape := hMeasured, modelWellFormed := hModel }
        else throw .incoherentCore
      else throw .incoherentCore
  | .field _ | .selected _ | .star _ => throw .incoherentCore

/-- Resolve a measured one-axis Boolean/Confirm `True` group computation. -/
def elaborateTrueValueCountStarredGroupSource (model : FlatModel)
    (declaringGroup : GroupPath) (authored : SurfaceStarGroupPath) :
    Except BooleanValueCountElabError
      (CheckedTrueValueCountStarredGroupSource model) :=
  elaborateBooleanValueCountStarredGroupSource
    model declaringGroup true authored

/-- Resolve a measured one-axis Boolean-only `False` group computation. -/
def elaborateFalseValueCountStarredGroupSource (model : FlatModel)
    (declaringGroup : GroupPath) (authored : SurfaceStarGroupPath) :
    Except BooleanValueCountElabError
      (CheckedFalseValueCountStarredGroupSource model) :=
  elaborateBooleanValueCountStarredGroupSource
    model declaringGroup false authored

namespace CheckedSelectedBooleanCountEntity

def sideWith (source : CheckedSelectedBooleanCountEntity model expected) (phase : Phase)
    (document : Document) (outer : Env) (direct : FieldId → CheckedCell)
    (stored : FieldId → Option String) (read : Env → FieldId → CheckedCell)
    (column : SemanticIndexColumnReader) : Except CheckedAddressingError (ResolvedValueListSide .token) :=
  selectedValueListSideWith source.source phase document outer direct stored read column
    (fun _ value => pure (booleanValueCountObservation value))

def sideIn (source : CheckedSelectedBooleanCountEntity model expected) (phase : Phase)
    (document : CheckedDocument model) (outer : Env)
    (selected : SelectedIndexPreliminaries document := .direct document) : Except CheckedAddressingError (ResolvedValueListSide .token) :=
  source.sideWith phase document.source.toDocument outer (document.computationContextAt outer).read
    (document.computationContextAt outer).storedText document.computationFillContext.read
    (document.heldColumnReader selected)

end CheckedSelectedBooleanCountEntity

/-- The group's cells on the reader route, read through a caller-supplied checked-cell view over the
shared group walk `FlatModel.groupOperandReads`, as a Number group's are. -/
def CheckedBooleanValueCountGroup.resolvedSideIn (group : CheckedBooleanValueCountGroup model expected)
    (phase : Phase) (document : Document) (outer : Env) (read : Env → FieldId → CheckedCell) :
    Except StarAddressingError (ResolvedValueListSide .token) := do
  let (reads, hasUninstantiatedTail) ← model.groupOperandReads document outer
    group.source.boundLevelCount group.fields (·.repeatableScope)
  pure { cells := reads.map fun (declaration, environment) =>
           booleanValueCountCellAt phase (read environment declaration.id)
         hasUninstantiatedTail
         hasHaving := false }

/-- Evaluate one certified Boolean group over its checked-document extent. This is the common scan of
    the fixed and starred carriers; the group walk already leaves an over-limit row out of both. -/
def evaluateCheckedBooleanValueCountGroupComputation
    (expected : Bool) (group : CheckedBooleanValueCountGroup model expected)
    (document : CheckedDocument model) (outer : Env) :
    Except CheckedAddressingError NumericOperand := do
  let core ← document.resolveCheckedGroupEntityOperandCore outer
    group.source.boundLevelCount group.fields
  let addressed := core.addressedCells
  let resolved : ResolvedValueListSide .token := {
    cells := addressed.map fun cell =>
      booleanValueCountCellAt .computation cell.cell
    hasUninstantiatedTail := core.hasUninstantiatedTail
    hasHaving := core.hasHaving
    hasNonRelevant := core.hasNonRelevant }
  let side := (ResolvedValueCountSide.empty : ResolvedValueCountSide .token)
    |>.appendResolved resolved
  pure (evalValueCountAggregate (booleanValueCountToken expected) side)

namespace CheckedBooleanValueCountSource

/-- Every Boolean/Confirm value count has the Kernel's fixed integral result scale. -/
def scaleSummary (_checked : CheckedBooleanValueCountSource model) :
    NumericScaleSummary :=
  NumericScaleSummary.field 0

def referencesField (checked : CheckedBooleanValueCountSource model)
    (field : FieldId)
    (filterReads : CorrelatedHaving → FieldId → Bool := CorrelatedHaving.referencesField) :
    Bool :=
  checked.operands.any fun operand => operand.referencesField field filterReads

/-- Evaluate a direct-only checked Boolean/Confirm count without inventing repeatable topology. -/
def evaluateDirectAt? (checked : CheckedBooleanValueCountSource model)
    (phase : Phase) (read : FieldId → CheckedCell) :
    Option NumericOperand := do
  let fields ← checked.directFields?
  pure (evalValueCountAggregate
    (booleanValueCountToken checked.expected) {
      cells := fields.map fun field => {
        cell := booleanValueCountCellAt phase (read field.id)
        selectedByHaving := false }
      hasUninstantiatedTail := false
      hasHaving := false })

end CheckedBooleanValueCountSource

namespace CheckedBooleanValueCountStarredGroupSource

def scaleSummary
    (_checked : CheckedBooleanValueCountStarredGroupSource model expected) :
    NumericScaleSummary :=
  NumericScaleSummary.field 0

def referencesField
    (checked : CheckedBooleanValueCountStarredGroupSource model expected)
    (field : FieldId) : Bool :=
  checked.group.referencesField field

/-- Recover the established full-validation carrier for the same sole starred group. -/
def toCheckedBooleanValueCountSource
    (checked : CheckedBooleanValueCountStarredGroupSource model expected) :
    CheckedBooleanValueCountSource model :=
  { expected
    first := .group checked.group
    rest := []
    modelWellFormed := checked.modelWellFormed
    requiredMultiplicity := by rfl
    uniqueDirectOperands := by rfl }

/-- Checked computation projects the group's in-capacity addressed cells to their canonical Boolean/Confirm tokens. -/
def evaluateCheckedDocumentComputation
    (checked : CheckedBooleanValueCountStarredGroupSource model expected)
    (document : CheckedDocument model) (outer : Env) :
    Except CheckedAddressingError NumericOperand :=
  evaluateCheckedBooleanValueCountGroupComputation expected checked.group document outer

end CheckedBooleanValueCountStarredGroupSource

namespace CheckedBooleanValueCountFixedGroupSource

def scaleSummary
    (_checked : CheckedBooleanValueCountFixedGroupSource model expected) :
    NumericScaleSummary :=
  NumericScaleSummary.field 0

def referencesField
    (checked : CheckedBooleanValueCountFixedGroupSource model expected)
    (field : FieldId) : Bool :=
  checked.group.referencesField field

/-- Checked fixed-group computation classifies every cell of its in-capacity extent. -/
def evaluateCheckedDocumentComputation
    (checked : CheckedBooleanValueCountFixedGroupSource model expected)
    (document : CheckedDocument model) (outer : Env) :
    Except CheckedAddressingError NumericOperand :=
  evaluateCheckedBooleanValueCountGroupComputation expected checked.group document outer

end CheckedBooleanValueCountFixedGroupSource

namespace CheckedBooleanValueCountOperand

private def directSideAt (source : CheckedBooleanValueCountField model expected)
    (phase : Phase) (read : FieldId → CheckedCell) :
    ResolvedValueListSide .token :=
  { cells := [
      booleanValueCountCellAt phase (read source.declaration.id)]
    hasUninstantiatedTail := false
    hasHaving := false }

private def starCellAt
    (source : CheckedBooleanValueCountStarSource model expected)
    (phase : Phase) (read : Env → FieldId → CheckedCell)
    (environment : Env) : ValueListCell .token :=
  booleanValueCountCellAt phase
    (source.source.contextualizeCell environment
      (read environment source.source.declaration.id))

/-- Resolve one Boolean/Confirm slot for full validation through the existing topology and optional checked filter. -/
def resolvedValidationSide
    (checked : CheckedBooleanValueCountOperand model expected)
    (document : Document) (outer : Env)
    (directRead : FieldId → CheckedCell)
    (starRead : Env → FieldId → CheckedCell)
    (world : Option World := none) :
    Except StarAddressingError (ResolvedValueListSide .token) :=
  match checked with
  | .selected source => throw (.unsupportedGroupOperand source.path)
  | .field source => pure (directSideAt source .validation directRead)
  | .star source =>
      source.source.resolvedOptionalValidationHavingValueListSide (world := world) (traversalMode := .dense)
        document outer source.filter starRead
        (starCellAt source .validation starRead)
  | .group source =>
      .error (.unsupportedGroupOperand source.groupPath)

/-- Resolve one Boolean/Confirm slot at computation phase, a star over its in-capacity extent ([checkpoint](../../docs/sources/computation-scheduling-probes.md#src-row-star-scans)). Filtered stars preserve one-kept-successor selection and stop on the first reached filter or value poison. -/
def resolvedComputationSide
    (checked : CheckedBooleanValueCountOperand model expected)
    (document : Document) (outer : Env)
    (directRead : FieldId → CheckedCell)
    (filterRead starRead : Env → FieldId → CheckedCell)
    (world : Option World := none)
    (selectedRead : CheckedSelectedBooleanCountEntity model expected → Except StarAddressingError (ResolvedValueListSide .token) :=
      fun source => .error (.unsupportedGroupOperand source.path))
    (filterStoredText : Env → FieldId → Option String := fun _ _ => none)
    (filterNumberText : Env → FieldId → Option String := fun _ _ => none) :
    Except StarAddressingError
      (Sum (ResolvedValueListSide .token) NumericOperand) :=
  match checked with
  | .selected source => .inl <$> selectedRead source
  | .field source =>
      pure (.inl (directSideAt source .computation directRead))
  | .star source => do
      let resolved ← source.source.path.resolveInCapacity document outer
      match source.filter with
      | none =>
          pure (.inl (resolved.toResolvedSide
            (starCellAt source .computation starRead)))
      | some having =>
          let traversal ← model.filterTraversalIn source.source.path
            document outer .dense
          let filterContext := ({ read := model.filterRead document filterRead, storedText := filterStoredText, numberText := filterNumberText, world } : CorrelationContext).withModelComputationGroups model document
          let consume := fun cells environment =>
            match starCellAt source .computation (model.filterRead document starRead) environment with
            | .unknown cause => .inr cause
            | cell => .inl (cell :: cells)
          match ← (having.condition.scanComputation filterContext outer consume
              traversal.candidates [] traversal.occupancy).mapError (fun
                | .calendarUnavailable => .unsupportedDateCalendar
                | .valueFailure => .temporalValueFailure
                | .worldUnavailable => .worldUnavailable
                | .typeValidityValueFailure => .typeValidityValueFailure
                | .stringExpressionUnavailable => .stringExpressionUnavailable
                | .storedTextUnavailable fieldId => .storedTextUnavailable fieldId
                | .groupUnavailable path => .unsupportedGroupOperand path) with
          | .exhausted reversed =>
              pure (.inl {
                cells := reversed.reverse
                hasUninstantiatedTail := resolved.domain.hasOpenTail
                hasHaving := true })
          | .terminated cause | .poison cause =>
              pure (.inr (.unknown cause))
  | .group source => .inl <$> source.resolvedSideIn .computation document outer starRead

/-- Resolve one Boolean/Confirm slot from the immutable checked document and project its addressed cells only after topology and filter selection succeed.

    A group slot projects its declared-capacity extent, starred or not: kernel 30.8.1 answers `0` for
    `NumberOfValueInFields(True In G)` when the only `true` cell sits beyond its group's declared
    repeatability, and `1` on the control one index lower
    ([checkpoint](../../docs/sources/inbound-group-operand-batches.md#src-group-operand-capacity-consumer-sweep)),
    and the starred form answers the same way on its own
    [probe](../../docs/sources/group-and-iteration-probes.md#src-starred-group-operand-extent). A
    starred Boolean field likewise projects only its in-capacity rows under both Boolean
    constants ([checkpoint](../../docs/sources/group-and-iteration-probes.md#src-boolean-starred-field-capacity)),
    and the distinct Confirm carrier does the same under `True`
    ([checkpoint](../../docs/sources/group-and-iteration-probes.md#src-confirm-starred-field-capacity)).
    The filtered forms apply the same projection to the result of their structural
    `CurrentRepetition` filter
    ([checkpoint](../../docs/sources/group-and-iteration-probes.md#src-filtered-starred-field-capacity)). -/
def resolvedCheckedValidationSide
    (checked : CheckedBooleanValueCountOperand model expected)
    (document : CheckedDocument model) (outer : Env)
    (world : Option World := none)
    (selected : SelectedIndexPreliminaries document := .direct document) :
    Except CheckedAddressingError (ResolvedValueListSide .token) := do
  let core ← match checked with
    | .selected source => return ← source.sideIn .validation document outer selected
    | .field source =>
        document.resolveCheckedDirectEntityOperandCoreAt outer source.declaration.id
    | .star source =>
        source.source.resolveCheckedValidationEntityOperandCore (world := world) (traversalMode := .dense) document outer
          (source.filter.map (·.condition))
    | .group source =>
        document.resolveCheckedGroupEntityOperandCore outer
          source.source.boundLevelCount source.fields
  let addressed := match checked with
    | .group _ => core.inCapacityAddressedCells
    | .star _ => core.inCapacityAddressedCells
    | .field _ | .selected _ => core.addressedCells
  pure {
    cells := addressed.map fun cell =>
      booleanValueCountCellAt .validation cell.cell
    hasUninstantiatedTail := core.hasUninstantiatedTail
    hasHaving := core.hasHaving
    hasNonRelevant := core.hasNonRelevant }

end CheckedBooleanValueCountOperand

namespace CheckedBooleanValueCountSource

/-- Full validation preserves authored slot order, omitted tails, and per-filter match provenance. -/
def evaluateValidation (checked : CheckedBooleanValueCountSource model)
    (document : Document) (outer : Env)
    (directRead : FieldId → CheckedCell)
    (starRead : Env → FieldId → CheckedCell)
    (world : Option World := none) :
    Except StarAddressingError NumericOperand :=
  evalResolvedValueCountOperands
    (booleanValueCountToken checked.expected) checked.operands fun operand => do
      pure (.inl (← operand.resolvedValidationSide (world := world) document outer
        directRead starRead))

/-- Full validation over the immutable checked document reuses the common addressed entity core before applying Boolean/Confirm classification. -/
def evaluateCheckedDocumentValidation
    (checked : CheckedBooleanValueCountSource model)
    (document : CheckedDocument model) (outer : Env)
    (world : Option World := none)
    (selected : SelectedIndexPreliminaries document := .direct document) :
    Except CheckedAddressingError NumericOperand :=
  evalResolvedValueCountOperands
    (booleanValueCountToken checked.expected) checked.operands fun operand => do
      pure (.inl (←
        operand.resolvedCheckedValidationSide (world := world) document outer (selected := selected)))

/-- Computation uses the same checked source and tally while retaining computation-phase filter and value poison. -/
def evaluateComputation (checked : CheckedBooleanValueCountSource model)
    (document : Document) (outer : Env)
    (directRead : FieldId → CheckedCell)
    (filterRead starRead : Env → FieldId → CheckedCell)
    (world : Option World := none)
    (selectedRead : CheckedSelectedBooleanCountEntity model checked.expected → Except StarAddressingError (ResolvedValueListSide .token) :=
      fun source => .error (.unsupportedGroupOperand source.path))
    (filterStoredText : Env → FieldId → Option String := fun _ _ => none)
    (filterNumberText : Env → FieldId → Option String := fun _ _ => none) :
    Except StarAddressingError NumericOperand :=
  evalResolvedValueCountOperands
    (booleanValueCountToken checked.expected) checked.operands fun operand =>
      operand.resolvedComputationSide (world := world) document outer directRead
        filterRead starRead (selectedRead := selectedRead) (filterStoredText := filterStoredText) (filterNumberText := filterNumberText)

end CheckedBooleanValueCountSource

end A12Kernel
