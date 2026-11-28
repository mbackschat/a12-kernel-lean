module

public import A12Kernel.Elaboration.YearlessDateRangeOverlap

public section

/-! # Checked plural DateRange overlap

This boundary owns static admission and checked-document assembly for `AtLeastOneDateRangeOverlaps`,
the genuinely scalar-versus-list overlap operator. It is separate from the any-pair singular operator
because the two retain different sources, different refusal classes, and a different scan: the scalar
is resolved first and an unusable scalar leaves every list operand unread. Shared certification,
the format/year agreement gate, and pure overlap truth stay with their owners in
`A12Kernel.Elaboration.DateRangeOverlap` and `A12Kernel.Semantics.DateRangeOverlapOperators`.
-/

namespace A12Kernel

/-! ## Checked `AtLeastOneDateRangeOverlaps` source admission -/

inductive DateRangeOverlapSourceRole where
  | scalar
  | list
  deriving Repr, DecidableEq

/-- Static refusal while certifying the plural scalar-versus-list DateRange overlap source. -/
inductive AtLeastOneDateRangeOverlapsElabError where
  | shape (error : FieldEntityShapeElabError)
  | scalarStarred (path : List String)
  | scalarFilteredStarred (path : List String)
  | scalarGroup (path : GroupPath)
  | scalarRootGroup (path : GroupPath)
  | scalarVaryingBaseType (path : List String)
  /-- An `In` list operand whose base type differs from the scalar's. -/
  | listVaryingBaseType (path : List String)
  | measuredNumberPairNotDateRange (scalarPath listPath : List String)
  | sourceNotDateRange (role : DateRangeOverlapSourceRole)
      (path : List String) (actual : SurfaceScalarKind)
  | unsupportedPolicy (role : DateRangeOverlapSourceRole)
      (path : List String) (format separator : String)
  | unsupportedReadForm (role : DateRangeOverlapSourceRole)
      (path : List String) (form : FieldEntityReadForm)
  | groupExpansionEmpty (path : GroupPath)
  | groupExpansionNotDateRange (path : GroupPath)
  | dateWithAndWithoutYear
  | yearInterpretationNotSupported (role : DateRangeOverlapSourceRole)
      (path : List String)
  | having (error : CorrelationElabError)
  | incoherentCore
  deriving Repr, DecidableEq

namespace AtLeastOneDateRangeOverlapsElabError

/-- Project only the two exact operator-specific diagnostic rows plus the shared shape classes. Every other local refusal remains deliberately unmapped. -/
def diagnostic? : AtLeastOneDateRangeOverlapsElabError →
    Option KernelStaticDiagnostic
  | .shape error => error.diagnostic?
  -- The scalar slot rejects **every** non-scalar form with this one class: plain star, filtered
  -- star, fixed group, starred group and the presence terminal, each measured against the same form
  -- admitted in the `In` slot
  -- ([checkpoint](../../docs/sources/static-admission-and-class-probes.md#src-daterange-scalar-slot-rejects-every-nonscalar-form)).
  -- The paired slots are what make it a property of the slot rather than of the form.
  | .scalarStarred _ | .scalarFilteredStarred _ | .scalarGroup _ =>
      some .invalidParameterForDateRangeComparison
  | .scalarVaryingBaseType _ | .listVaryingBaseType _ => some .varyingTypesNotAllowed
  | .measuredNumberPairNotDateRange _ _ => some .noDateRange
  | .dateWithAndWithoutYear => some .dateWithAndWithoutYear
  | .yearInterpretationNotSupported _ _ => some .invalidDateRangeFormat
  | .having error => error.diagnostic?
  | .sourceNotDateRange _ _ _ | .unsupportedPolicy _ _ _ _
  | .unsupportedReadForm _ _ _ | .groupExpansionEmpty _
  | .groupExpansionNotDateRange _ | .scalarRootGroup _ | .incoherentCore => none

end AtLeastOneDateRangeOverlapsElabError

/-- One group-scope list slot whose complete recursive expansion is nonempty and uses the supported DateRange policies. -/
structure CheckedDateRangeEntityGroup (model : FlatModel) where
  source : CheckedEntityGroupSource model
  first : CheckedCanonicalDateRangeField
  rest : List CheckedCanonicalDateRangeField
  expansionOwned :
    (model.groupSubtreeFields source.groupPath).filterMap
      (fun declaration => (certifyCanonicalDateRangeField declaration).toOption) =
        first :: rest
  expansionAllDateRange :
    (model.groupSubtreeFields source.groupPath).all
      (fun declaration =>
        (certifyCanonicalDateRangeField declaration).toOption.isSome) = true

/-- One certified list-side field, star, or recursively expanded group operand. -/
inductive CheckedAtLeastOneDateRangeOverlapsListOperand (model : FlatModel) where
  | field (source : CheckedSingularDateRangesOverlapOperand model)
  | group (source : CheckedDateRangeEntityGroup model)
  | keyed (source : CheckedKeyedEntityExtent model)
      (first : CheckedCanonicalDateRangeField) (rest : List CheckedCanonicalDateRangeField)

namespace CheckedAtLeastOneDateRangeOverlapsListOperand

def hasHaving : CheckedAtLeastOneDateRangeOverlapsListOperand model → Bool
  | .field source => source.hasHaving
  | .group _ | .keyed .. => false

/-- Whether every declaration this operand retains has a supported policy. A group operand expands only through the exact canonical certification, so its whole expansion is exact. -/
def policySupported : CheckedAtLeastOneDateRangeOverlapsListOperand model → Bool
  | .field source => source.policySupported
  | .group source =>
      (source.first :: source.rest).all fun field =>
        (DateRangeFormat.ofPolicy? field.policy).isSome
  | .keyed _ first rest => (first :: rest).all fun field =>
      (DateRangeFormat.ofPolicy? field.policy).isSome

/-- The declarations this operand contributes, in the operand's own order. -/
def fields : CheckedAtLeastOneDateRangeOverlapsListOperand model →
    List FlatFieldDecl
  | .field source => [source.declaration]
  | .group source => (source.first :: source.rest).map (·.declaration)
  | .keyed _ first rest => (first :: rest).map (·.declaration)

end CheckedAtLeastOneDateRangeOverlapsListOperand

/-- Parser-independent scalar-versus-list source. The scalar retains the broad entity spelling long enough to project the measured starred-scalar diagnostic; checked construction narrows it to one stored or selected field. -/
structure SurfaceAtLeastOneDateRangeOverlapsSource where
  scalar : SurfaceFieldEntityOperand
  list : SurfaceFieldEntitySource
  deriving Repr, DecidableEq

/-- One certified plural scalar declaration: the canonical exact policy, or one fragment profile the checked model resolves. Its source retains selection separately, so this certificate needs no star or group arm. -/
inductive CheckedAtLeastOneDateRangeOverlapsScalar (model : FlatModel) where
  | canonical (source : CheckedCanonicalDateRangeField)
  | fragmentField (source : CheckedDirectDateRangeOverlapFragmentField model)

namespace CheckedAtLeastOneDateRangeOverlapsScalar

/-- The authored declaration behind the scalar. -/
def declaration : CheckedAtLeastOneDateRangeOverlapsScalar model → FlatFieldDecl
  | .canonical source => source.declaration
  | .fragmentField source => source.declaration

/-- Whether the retained scalar declaration satisfies the exact canonical policy or one direct fragment profile valid for the checked model. -/
def policySupported : CheckedAtLeastOneDateRangeOverlapsScalar model → Bool
  | .canonical source => (DateRangeFormat.ofPolicy? source.policy).isSome
  | .fragmentField source => source.profile.accepts model source.format

end CheckedAtLeastOneDateRangeOverlapsScalar

/-- A model-checked scalar-versus-list source. The shared shape spans both sides, so exact duplication or overlap between the scalar and any list operand is rejected once. -/
structure CheckedAtLeastOneDateRangeOverlapsSource (model : FlatModel) where
  private mk ::
  shape : CheckedFieldEntityShape model
  scalar : CheckedAtLeastOneDateRangeOverlapsScalar model
  scalarSelection? : Option (CheckedSemanticIndexSource model) := none
  first : CheckedAtLeastOneDateRangeOverlapsListOperand model
  rest : List (CheckedAtLeastOneDateRangeOverlapsListOperand model)

namespace CheckedAtLeastOneDateRangeOverlapsSource

def operands (checked : CheckedAtLeastOneDateRangeOverlapsSource model) :
    List (CheckedAtLeastOneDateRangeOverlapsListOperand model) :=
  checked.first :: checked.rest

def hasHaving (checked : CheckedAtLeastOneDateRangeOverlapsSource model) : Bool :=
  checked.operands.any CheckedAtLeastOneDateRangeOverlapsListOperand.hasHaving

end CheckedAtLeastOneDateRangeOverlapsSource

/-- Re-label one singular-operator refusal for the plural operator's side that produced it. Both sides share every operand cause, so the role is the only difference and the shared causes stay one list. -/
private def pluralOperandError (role : DateRangeOverlapSourceRole) :
    DateRangesOverlapElabError → AtLeastOneDateRangeOverlapsElabError
  | .sourceNotDateRange path actual => .sourceNotDateRange role path actual
  | .unsupportedPolicy path format separator =>
      .unsupportedPolicy role path format separator
  | .unsupportedReadForm path form => .unsupportedReadForm role path form
  | .yearInterpretationNotSupported path =>
      .yearInterpretationNotSupported role path
  | .having error => .having error
  | .shape _ | .groupsNotAllowed _ | .dateWithAndWithoutYear |
      .incoherentCore => .incoherentCore

private def certifyPluralDateRangeField (role : DateRangeOverlapSourceRole)
    (declaration : FlatFieldDecl) :
    Except AtLeastOneDateRangeOverlapsElabError
      CheckedCanonicalDateRangeField :=
  (certifyCanonicalDateRangeField declaration).mapError fun
    | .notDateRange path actual =>
        .sourceNotDateRange role path actual.surfaceKind
    | .unsupportedPolicy path format separator =>
        .unsupportedPolicy role path format separator
    | .incoherentCore => .incoherentCore

/-- Certify the scalar as the exact canonical policy, falling back to a direct fragment profile the model resolves. Only an unsupported canonical policy opens that fallback: any other canonical refusal, and every refusal the fragment route raises on its own, is reported as itself rather than replaced by the policy cause. -/
private def certifyPluralScalar (model : FlatModel) (declaration : FlatFieldDecl) :
    Except AtLeastOneDateRangeOverlapsElabError
      (CheckedAtLeastOneDateRangeOverlapsScalar model) :=
  match certifyPluralDateRangeField .scalar declaration with
  | .ok canonical => pure (.canonical canonical)
  | .error (.unsupportedPolicy _ _ _ _) =>
      (.fragmentField <$>
        certifyDirectDateRangeOverlapFragmentField model declaration)
        |>.mapError (pluralOperandError .scalar)
  | .error canonicalError => throw canonicalError

private def certifyAtLeastOneDateRangeOverlapScalarShape :
    ResolvedFieldEntityOperand model →
      Except AtLeastOneDateRangeOverlapsElabError
        FlatFieldDecl
  | .indexed source _ => pure source.targetDeclaration
  | .keyed source _ => match source.target with
      | .star _ => throw (.scalarStarred source.entityPath)
      | .group path | .starredGroup path => throw (.scalarGroup path)
  | .field declaration .stored => pure declaration
  | .field declaration form =>
      throw (.unsupportedReadForm .scalar declaration.path form)
  | .star source _ => throw (.scalarStarred source.declaration.path)
  | .starHaving source _ _ =>
      throw (.scalarFilteredStarred source.declaration.path)
  | .group reference => throw (.scalarGroup reference.path)
  | .starredGroup source => throw (.scalarGroup source.group.path)
  | .starredGroupPresence source => throw (.scalarGroup source.groupPath)

private def certifyDateRangeEntityGroup (model : FlatModel)
    (source : CheckedEntityGroupSource model) :
    Except AtLeastOneDateRangeOverlapsElabError
      (CheckedDateRangeEntityGroup model) :=
  if hAll : (model.groupSubtreeFields source.groupPath).all
      (fun declaration =>
        (certifyCanonicalDateRangeField declaration).toOption.isSome) = true then
    match hOwned : (model.groupSubtreeFields source.groupPath).filterMap
        (fun declaration =>
          (certifyCanonicalDateRangeField declaration).toOption) with
    | [] => throw (.groupExpansionEmpty source.groupPath)
    | first :: rest => pure {
        source
        first
        rest
        expansionOwned := hOwned
        expansionAllDateRange := hAll }
  else
    throw (.groupExpansionNotDateRange source.groupPath)

private def certifyAtLeastOneDateRangeOverlapsListOperand (model : FlatModel) [FlatModel.Validity model]
    (declaringGroup : GroupPath) (operand : ResolvedFieldEntityOperand model)
    (bindingGroup : GroupPath := declaringGroup) :
      Except AtLeastOneDateRangeOverlapsElabError
        (CheckedAtLeastOneDateRangeOverlapsListOperand model) := match operand with
  | .keyed source _ => do
      let fields ← source.declarations.mapM (certifyPluralDateRangeField .list)
      match fields with
      | [] => throw (.groupExpansionEmpty source.entityPath)
      | first :: rest => pure (.keyed source first rest)
  | .group reference =>
      .group <$> certifyDateRangeEntityGroup model (.fixed reference)
  | .starredGroup source =>
      .group <$> certifyDateRangeEntityGroup model (.starred source)
  | .starredGroupPresence source =>
      .group <$> certifyDateRangeEntityGroup model (.starredPresence source)
  | operand =>
      .field <$> (certifySingularDateRangesOverlapOperand model declaringGroup operand bindingGroup
        |>.mapError (pluralOperandError .list))

private def certifyAtLeastOneDateRangeOverlapsListOperands (model : FlatModel) [FlatModel.Validity model]
    (declaringGroup : GroupPath) (operands : List (ResolvedFieldEntityOperand model))
    (bindingGroup : GroupPath := declaringGroup) :
      Except AtLeastOneDateRangeOverlapsElabError
        (List (CheckedAtLeastOneDateRangeOverlapsListOperand model)) :=
  operands.mapM (fun operand => certifyAtLeastOneDateRangeOverlapsListOperand model declaringGroup operand bindingGroup)

/-- A starred operand naming a root group. The Kernel's root test reads the group's full name and
    ignores the star, so the plural operator holds a starred root back wherever it holds a fixed one. -/
private def starredRootPath? : ResolvedFieldEntityOperand model → Option GroupPath
  | .starredGroup source => if source.group.path.length == 1 then some source.group.path else none
  | .starredGroupPresence source => if source.groupPath.length == 1 then some source.groupPath else none
  | _ => none

/-- The `In` list checked as an entity list of its own, ahead of the scalar beside it: its duplicates
and containments first, then its star-blind root test, returning the list's operands for the base-type
match against the scalar that follows. Duplicates across the two sides wait for the shared shape over
both, so a root-only list holding the scalar draws the root class, a list whose own members overlap
draws that overlap ahead of the scalar's duplicate, and a list member of another base type draws the
base-type class ahead of the scalar's duplicate. That is the order the value-list quantifiers ask
([§6](../../spec/06-strings-and-enumerations.md), [inbound](../../docs/sources/inbound-handbacks.md#inbound-2026-09-25g-value-list-order)),
measured on this operator
([checkpoint](../../docs/sources/group-list-and-capacity-probes.md#src-count-placement-overlap-list-grid)). -/
private def checkAtLeastOneDateRangeOverlapValueList (model : FlatModel) [FlatModel.Validity model]
    (declaringGroup : GroupPath) (scope : List RepeatableLevel) (list : SurfaceFieldEntitySource)
    (writtenGroup : GroupPath) (fixedTargetGroup? : Option GroupPath) :
    Except FieldEntityShapeElabError (List (ResolvedFieldEntityOperand model)) := do
  let shape ← elaborateFieldEntityShapeIn model declaringGroup scope list .soleAllowed fixedTargetGroup? writtenGroup
  if let some root := (shape.first :: shape.rest).findSome? starredRootPath? then
    throw (.rootGroupOperand root)
  pure (shape.first :: shape.rest)

/-- Read every operand, then ask the scalar's root, base-type and slot gates, then resolve both sides as one nonempty entity sequence so cross-side duplicate and overlap checks remain shared. Then walk every field for its kind and year interpretation, ask the format/year agreement gate, and finally certify the supported DateRange policies. -/
def elaborateAtLeastOneDateRangeOverlapsSourceIn (model : FlatModel) [FlatModel.Validity model]
    (declaringGroup : GroupPath) (scope : List RepeatableLevel)
    (authored : SurfaceAtLeastOneDateRangeOverlapsSource) (writtenGroup : GroupPath := declaringGroup)
    (fixedTargetGroup? : Option GroupPath := none) :
    Except AtLeastOneDateRangeOverlapsElabError
      (CheckedAtLeastOneDateRangeOverlapsSource model) :=
  match model.validated with
  | .error error => .error (.shape (.resolve error))
  | .ok () => do
      -- Every operand is read before the scalar slot's gate: the Kernel's read of a later
      -- operand, in either slot, answers ahead of it
      -- ([inbound](../../docs/sources/inbound-handbacks.md#inbound-2026-09-26h-list-reads)).
      let scalarOperand ←
        resolveFieldEntityListOperandIn model declaringGroup scope authored.scalar
            (fixedTargetGroup? := fixedTargetGroup?) (writtenGroup := writtenGroup)
          |>.mapError .shape
      let _ ← resolveFieldEntityOperands model declaringGroup scope fixedTargetGroup? writtenGroup
          (authored.list.first :: authored.list.rest)
        |>.mapError .shape
      -- The Kernel's checker asks its root and base-type gates over the scalar before the slot
      -- gate; the base-type order is measured
      -- ([checkpoint](../../docs/sources/static-admission-and-class-probes.md#src-daterange-scalar-slot-rejects-every-nonscalar-form)),
      -- the root gate's is read, so it claims no class, for a starred root as for a fixed one.
      if let some root := scalarOperand.rootGroupPath? <|> starredRootPath? scalarOperand then
        throw (.scalarRootGroup root)
      if let some path := fieldListBaseTypeMismatch? [scalarOperand] then
        throw (.scalarVaryingBaseType path)
      let scalarDeclaration ← certifyAtLeastOneDateRangeOverlapScalarShape scalarOperand
      let listOperands ←
        checkAtLeastOneDateRangeOverlapValueList model declaringGroup scope authored.list writtenGroup fixedTargetGroup?
          |>.mapError .shape
      if let some path := fieldListBaseTypeMismatch? (scalarOperand :: listOperands) then
        throw (.listVaryingBaseType path)
      let shape ← elaborateFieldEntityShapeIn model declaringGroup scope {
          first := authored.scalar
          rest := authored.list.first :: authored.list.rest
        } (fixedTargetGroup? := fixedTargetGroup?) (writtenGroup := writtenGroup) |>.mapError .shape
      match shape.rest with
      | [] => throw .incoherentCore
      | listFirst :: listRest => do
          match listFirst, listRest with
          | .field listed .stored, [] =>
              if scalarDeclaration.policy.kind.surfaceKind == .number &&
                  listed.policy.kind.surfaceKind == .number then
                throw (.measuredNumberPairNotDateRange
                  scalarDeclaration.path listed.path)
          | _, _ => pure ()
          -- The shared field walk answers ahead of the format/year agreement gate; the scalar's own
          -- certification below never asks the year interpretation, so the walk is its only refusal.
          (walkDateRangeOverlapFields [shape.first]).mapError (pluralOperandError .scalar)
          (walkDateRangeOverlapFields shape.rest).mapError (pluralOperandError .list)
          if !dateRangeOverlapFormatAgreement model (shape.first :: shape.rest) then
            throw .dateWithAndWithoutYear
          let scalar ← certifyPluralScalar model scalarDeclaration
          let first ← certifyAtLeastOneDateRangeOverlapsListOperand model
            declaringGroup listFirst (fixedTargetGroup?.getD declaringGroup)
          let rest ← certifyAtLeastOneDateRangeOverlapsListOperands model
            declaringGroup listRest (fixedTargetGroup?.getD declaringGroup)
          pure {
            shape, scalar, first, rest
            scalarSelection? := match scalarOperand with
              | .indexed source _ => some source
              | _ => none }

/-- The scalar instance: a source read where the reading rule iterates no level. -/
def elaborateAtLeastOneDateRangeOverlapsSource (model : FlatModel)
    (declaringGroup : GroupPath)
    (authored : SurfaceAtLeastOneDateRangeOverlapsSource) :
    Except AtLeastOneDateRangeOverlapsElabError
      (CheckedAtLeastOneDateRangeOverlapsSource model) :=
  elaborateAtLeastOneDateRangeOverlapsSourceIn model declaringGroup [] authored

/-- One admitted unconfigured yearless plural source: the shared entity-list shape over the scalar
and list operands together, beside the certified scalar and the certified list. The scalar is a
stored or selected field, never a star, filter, or group. -/
structure CheckedYearlessAtLeastOneDateRangeOverlapsSource (model : FlatModel)
    where
  private mk ::
  shape : CheckedFieldEntityShape model
  scalar : CheckedYearlessDateRangeOverlapField model
  scalarSelection? : Option (CheckedSemanticIndexSource model) := none
  first : CheckedYearlessDateRangeOverlapOperand model
  rest : List (CheckedYearlessDateRangeOverlapOperand model)

namespace CheckedYearlessAtLeastOneDateRangeOverlapsSource

/-- Every certified list operand in authored order. The scalar stays separate, because this scan is
scalar-versus-list rather than any-pair. -/
def operands (checked : CheckedYearlessAtLeastOneDateRangeOverlapsSource model) :
    List (CheckedYearlessDateRangeOverlapOperand model) :=
  checked.first :: checked.rest

end CheckedYearlessAtLeastOneDateRangeOverlapsSource

/-- Read every operand, then gate the scalar shape, then ask the list's gates and resolve both sides as
one entity sequence so the shared duplicate and overlap checks stay cross-side, then walk every field
for its kind and year interpretation, then certify every operand as unconfigured yearless. `scope` is the reading rule's iteration scope, so an unstarred operand on either side may
sit inside a level the rule iterates. -/
def elaborateYearlessAtLeastOneDateRangeOverlapsSourceIn (model : FlatModel) [FlatModel.Validity model]
    (declaringGroup : GroupPath) (scope : List RepeatableLevel)
    (authored : SurfaceAtLeastOneDateRangeOverlapsSource) (writtenGroup : GroupPath := declaringGroup)
    (fixedTargetGroup? : Option GroupPath := none) :
    Except YearlessDateRangesOverlapElabError
      (CheckedYearlessAtLeastOneDateRangeOverlapsSource model) := do
  let scalarOperand ←
    resolveFieldEntityListOperandIn model declaringGroup scope authored.scalar
        (fixedTargetGroup? := fixedTargetGroup?) (writtenGroup := writtenGroup)
      |>.mapError fun error => .source (.shape error)
  -- As on the canonical route, every operand is read before the scalar's own gate.
  let _ ← resolveFieldEntityOperands model declaringGroup scope fixedTargetGroup? writtenGroup
      (authored.list.first :: authored.list.rest)
    |>.mapError fun error => .source (.shape error)
  let scalarDeclaration ←
    match scalarOperand with
    | .indexed source _ => pure source.targetDeclaration
    | .keyed source _ => throw (.pluralScalarNotDirect source.entityPath)
    | .field declaration .stored => pure declaration
    | .field declaration form => throw (.unsupportedReadForm declaration.path form)
    | .star source _ => throw (.pluralScalarNotDirect source.declaration.path)
    | .starHaving source _ _ => throw (.pluralScalarNotDirect source.declaration.path)
    | .group reference => throw (.pluralScalarNotDirect reference.path)
    | .starredGroup source => throw (.pluralScalarNotDirect source.group.path)
    | .starredGroupPresence source => throw (.pluralScalarNotDirect source.groupPath)
  let listOperands ←
    checkAtLeastOneDateRangeOverlapValueList model declaringGroup scope authored.list writtenGroup fixedTargetGroup?
      |>.mapError fun error => .source (.shape error)
  if let some path := fieldListBaseTypeMismatch? (scalarOperand :: listOperands) then
    throw (.listVaryingBaseType path)
  let shape ← elaborateFieldEntityShapeIn model declaringGroup scope {
      first := authored.scalar
      rest := authored.list.first :: authored.list.rest
    } (fixedTargetGroup? := fixedTargetGroup?) (writtenGroup := writtenGroup) |>.mapError fun error => .source (.shape error)
  -- Every list gate answers ahead of the scalar's year interpretation, and the field walk ahead of
  -- this route's own yearless refusal
  -- ([checkpoint](../../docs/sources/group-list-and-capacity-probes.md#src-overlap-field-walk-order)).
  (walkDateRangeOverlapFields (shape.first :: shape.rest)).mapError .source
  if !dateRangeOverlapFormatAgreement model (shape.first :: shape.rest) then
    throw (.source .dateWithAndWithoutYear)
  let scalar ← certifyYearlessDateRangeOverlapField model scalarDeclaration
  match shape.rest with
  | [] => throw (.source .incoherentCore)
  | listFirst :: listRest => do
      let first ← certifyYearlessDateRangeOverlapOperand model declaringGroup
        listFirst (fixedTargetGroup?.getD declaringGroup)
      let rest ← listRest.mapM
        (fun operand => certifyYearlessDateRangeOverlapOperand model declaringGroup operand (fixedTargetGroup?.getD declaringGroup))
      pure {
        shape, scalar, first, rest
        scalarSelection? := match scalarOperand with
          | .indexed source _ => some source
          | _ => none }

/-! ## Checked plural-overlap assembly -/

/-- The separately resolved scalar retains its checked declaration, selection identity and
addressed cell or selection observation beside the pure scalar slot. -/
structure ResolvedCheckedAtLeastOneDateRangeOverlapScalar
    (model : FlatModel) where
  private mk ::
  source : CheckedAtLeastOneDateRangeOverlapsScalar model
  selection? : Option (CheckedSemanticIndexSource model)
  core : ResolvedDateRangeOverlapCore
  semantic : ResolvedDateRangeSlot

/-- One resolved list operand retains its authored field/group boundary and complete addressed extent beside the pure scan input. -/
structure ResolvedCheckedAtLeastOneDateRangeOverlapListOperand
    (model : FlatModel) where
  private mk ::
  source : CheckedAtLeastOneDateRangeOverlapsListOperand model
  core : ResolvedDateRangeOverlapCore
  semantic : ResolvedDateRangeOperand

private def resolveCheckedAtLeastOneDateRangeOverlapScalar
    (source : CheckedAtLeastOneDateRangeOverlapsScalar model)
    (document : CheckedDocument model) (outer : Env)
    (selected : SelectedIndexPreliminaries document)
    (selection? : Option (CheckedSemanticIndexSource model) := none) :
    Except DateRangesOverlapEvaluationError
      (ResolvedCheckedAtLeastOneDateRangeOverlapScalar model) := do
  let core ← (match selection? with
    | some selection => resolveSelectedOverlapCore selection document outer selected
    | none => .addressed <$> document.resolveCheckedDirectEntityOperandCoreAt outer
        source.declaration.id) |>.mapError .addressing
  let operand ← checkedDateRangeOperandSemantic core
  match operand.slots with
  | [semantic] => pure { source, selection?, core, semantic }
  | slots => throw (.incoherentDirectOperand slots.length)

namespace CheckedAtLeastOneDateRangeOverlapsListOperand

/-- Resolve one admitted list operand without erasing its authored field/group boundary, filter provenance, or checked group extent. -/
def resolveCheckedValidation
    (source : CheckedAtLeastOneDateRangeOverlapsListOperand model)
    (document : CheckedDocument model) (outer : Env)
    (world : Option World := none)
    (selected : SelectedIndexPreliminaries document := .direct document) :
    Except DateRangesOverlapEvaluationError
      (ResolvedCheckedAtLeastOneDateRangeOverlapListOperand model) :=
  match source with
  | .keyed selection first rest => do
      let core ← resolveKeyedOverlapCore selection document outer selected |>.mapError .addressing
      pure {
        source := .keyed selection first rest
        core
        semantic := ← checkedDateRangeOperandSemantic core }
  | .field fieldSource => do
      let core ← (fieldSource.resolveValidationCore (world := world) (traversalMode := .sparse) document outer
        (selected := selected)) |>.mapError .addressing
      let semantic ← checkedDateRangeOperandSemantic core
      pure {
        source := .field fieldSource
        core
        semantic }
  | .group groupSource => do
      let declarations :=
        (groupSource.first :: groupSource.rest).map (·.declaration)
      let core ← document.resolveCheckedGroupEntityOperandCore outer
        groupSource.source.boundLevelCount declarations
        |>.mapError .addressing
      let slots ← core.addressedCells.mapM checkedDateRangeSlot
      pure {
        source := .group groupSource
        core := .addressed core
        semantic := { slots, hasFilter := false } }

end CheckedAtLeastOneDateRangeOverlapsListOperand

/-- Rich resolved plural-overlap query result. The checked source keeps every authored list boundary even when an empty `operands` list records scalar-first termination; reached operands remain in authored order. -/
structure CheckedAtLeastOneDateRangeOverlapsResult (model : FlatModel) where
  private mk ::
  source : CheckedAtLeastOneDateRangeOverlapsSource model
  scalar : ResolvedCheckedAtLeastOneDateRangeOverlapScalar model
  operands : List (ResolvedCheckedAtLeastOneDateRangeOverlapListOperand model)

namespace CheckedAtLeastOneDateRangeOverlapsResult

/-- Evaluate the established scalar-versus-list scan over the resolved checked source. -/
def verdict (result : CheckedAtLeastOneDateRangeOverlapsResult model) : Verdict :=
  evalAtLeastOneDateRangeOverlaps result.scalar.semantic
    (result.operands.map (·.semantic))

end CheckedAtLeastOneDateRangeOverlapsResult

namespace CheckedAtLeastOneDateRangeOverlapsSource

private def resolveUntilFirstOverlap
    (scalar : ResolvedDateRangeSlot)
    (document : CheckedDocument model) (outer : Env)
    (selected : SelectedIndexPreliminaries document)
    (world : Option World := none) :
    List (CheckedAtLeastOneDateRangeOverlapsListOperand model) →
      Except DateRangesOverlapEvaluationError
        (List (ResolvedCheckedAtLeastOneDateRangeOverlapListOperand model))
  | [] => pure []
  | source :: remaining => do
      let resolved ← source.resolveCheckedValidation (world := world) document outer (selected := selected)
      match evalAtLeastOneDateRangeOverlaps scalar [resolved.semantic] with
      | .fired _ => pure [resolved]
      | _ => pure (resolved ::
          (← resolveUntilFirstOverlap (world := world) scalar document outer selected remaining))

/-- Resolve the scalar first, then resolve authored list operands against the same immutable checked document only through the first overlap. -/
def evaluateCheckedDocument
    (checked : CheckedAtLeastOneDateRangeOverlapsSource model)
    (document : CheckedDocument model) (outer : Env)
    (world : Option World := none)
    (selected : SelectedIndexPreliminaries document := .direct document) :
    Except DateRangesOverlapEvaluationError
      (CheckedAtLeastOneDateRangeOverlapsResult model) := do
  let scalar ←
    resolveCheckedAtLeastOneDateRangeOverlapScalar checked.scalar document outer selected
      checked.scalarSelection?
  match scalar.semantic with
  | .skipped => pure { source := checked, scalar, operands := [] }
  | .kept _ => do
      let operands ←
        resolveUntilFirstOverlap (world := world) scalar.semantic document outer selected checked.operands
      pure { source := checked, scalar, operands }

end CheckedAtLeastOneDateRangeOverlapsSource

end A12Kernel
