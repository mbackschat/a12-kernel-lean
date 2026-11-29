module

public import A12Kernel.Elaboration.CheckedStarDocument
public import A12Kernel.Elaboration.CheckedStarShape
public import A12Kernel.Elaboration.FieldEntityList
public import A12Kernel.Elaboration.FilledFieldGroupCount
public import A12Kernel.Elaboration.FilledFieldStarCount
public import A12Kernel.Semantics.FieldIdsOf

@[expose] public section

/-! # Carrier-owned `FirstFilledValue` sources

Payload declarations determine carrier agreement, while key/index declarations remain scheduling
and eager formal-input dependencies. Selected entity lists bind against the computed target's scope;
legacy plain lists and sibling stars retain their established certificates. Source-order presence
and poison follow the common first-filled mechanism in `spec/07` §5 and selection in `spec/08` §4.
-/

namespace A12Kernel

/-- An authored `FirstFilledValue` source: one starred path or an entity list. -/
inductive SurfaceFirstFilledSource where
  | star (path : SurfaceStarFieldPath)
  | list (source : SurfaceFieldEntitySource)
  deriving Repr, DecidableEq

/-- Every cell the scan may reach, in authored order, and whether a star's declared extent runs past
its instantiated rows, which a token scan reads as an omitted tail; a list has none. -/
structure ResolvedFirstFilledSource where
  cells : List CheckedAddressedCell
  hasOpenTail : Bool

/-- Project selection poison through each carrier's existing result type. Structural faults remain
outside this projection and cannot be confused with a semantic clear. -/
def evaluateFirstFilledSource (result : Except FormalCause ResolvedFirstFilledSource)
    (poison : FormalCause → α) (scan : ResolvedFirstFilledSource → α) : α :=
  match result with
  | .error cause => poison cause
  | .ok resolved => scan resolved

/-- Stored scalar, ordinary extent and selected operands retain selection certificates separately from
payload declarations: index and key dependencies need not have the payload's kind (spec/08 §4).
Ordinary star and group slots retain their established extent certificates (spec/07 §5). -/
inductive FirstFilledFieldOperand (model : FlatModel) where
  | field (declaration : FlatFieldDecl)
  | indexed (source : CheckedSemanticIndexSource model)
  | keyed (source : CheckedKeyedEntityExtent model)
  | star (source : CheckedFilledFieldStarSource model)
  | group (source : CheckedFilledFieldCountGroupSource model)

namespace FirstFilledFieldOperand

def declarations : FirstFilledFieldOperand model → List FlatFieldDecl
  | .field declaration => [declaration]
  | .indexed source => [source.targetDeclaration]
  | .keyed source => source.declarations
  | .star source => [source.source.declaration]
  | .group source => source.declarations

def referencesWith (operand : FirstFilledFieldOperand model) (field : FieldId)
    (filterReads : CorrelatedHaving → Bool) : Bool :=
  match operand with
  | .field declaration => declaration.id == field
  | .indexed source => source.referencesField field
  | .keyed source => source.referencesField field
  | .star source => source.source.declaration.id == field ||
      source.filter.any (fun having => filterReads having.condition)
  | .group source => source.declarations.any (·.id == field)

def referencesField (operand : FirstFilledFieldOperand model) (field : FieldId) : Bool :=
  operand.referencesWith field (·.referencesField field)

/-- The fields `referencesWith` reads whatever the filters read, `none` for a filtered star. -/
def fieldIds? : FirstFilledFieldOperand model → Option (List FieldId)
  | .field declaration => some [declaration.id]
  | .indexed source => some source.fieldIds
  | .keyed source => some source.fieldIds
  | .star source => if source.filter.isNone then some [source.source.declaration.id] else none
  | .group source => some (source.declarations.map (·.id))

theorem referencesWith_eq_fieldIds {operand : FirstFilledFieldOperand model} {ids : List FieldId}
    (listed : operand.fieldIds? = some ids) (field : FieldId) (filterReads : CorrelatedHaving → Bool) :
    operand.referencesWith field filterReads = ids.contains field := by
  cases operand with
  | field declaration => cases listed; simp [referencesWith, FieldId.beq_eq_decide_symm]
  | indexed source => cases listed; exact source.referencesField_eq_fieldIds field
  | keyed source => cases listed; exact source.referencesField_eq_fieldIds field
  | star source =>
      cases filter : source.filter with
      | none =>
          simp [fieldIds?, filter] at listed; subst listed
          simp [referencesWith, filter, FieldId.beq_eq_decide_symm]
      | some _ => simp [fieldIds?, filter] at listed
  | group source => cases listed; exact any_beq_eq_contains_map source.declarations (·.id) field

/-- `fieldIds?` widened to a filtered star whose filter lists its producers. -/
def filteredIds? (havingIds? : CorrelatedHaving → Option (List FieldId))
    : FirstFilledFieldOperand model → Option (List FieldId)
  | .star source => match source.filter with
    | none => some [source.source.declaration.id]
    | some having => (source.source.declaration.id :: ·) <$> havingIds? having.condition
  | operand => operand.fieldIds?

theorem referencesWith_eq_filteredIds {havingIds? : CorrelatedHaving → Option (List FieldId)}
    {operand : FirstFilledFieldOperand model} {ids : List FieldId}
    (listed : operand.filteredIds? havingIds? = some ids) (field : FieldId) (filterReads : CorrelatedHaving → Bool)
    (filterAgree : ∀ having havingIds, havingIds? having = some havingIds → filterReads having = havingIds.contains field) :
    operand.referencesWith field filterReads = ids.contains field := by
  cases operand
  case star source =>
    simp only [filteredIds?] at listed
    cases filtered : source.filter with
    | none =>
        simp only [filtered, Option.some.injEq] at listed; subst listed
        simp [referencesWith, filtered, FieldId.beq_eq_decide_symm]
    | some having =>
        simp only [filtered] at listed
        cases filterIds : havingIds? having.condition with
        | none => simp [filterIds] at listed
        | some filterListed =>
            simp only [filterIds, Option.map_some, Option.some.injEq, Functor.map] at listed
            subst listed
            simp only [referencesWith, filtered, Option.any_some, filterAgree _ _ filterIds, List.contains_cons]
            simp [FieldId.beq_eq_decide_symm, eq_comm]
  all_goals exact referencesWith_eq_fieldIds (by simpa only [filteredIds?] using listed) field filterReads

end FirstFilledFieldOperand

/-- Legacy star/direct lists and target-bound mixed lists share carrier-specific scans. -/
inductive FirstFilledFieldSource (model : FlatModel) where
  | star (source : CheckedStarFieldPath model)
  | list (fields : List FlatFieldDecl)
  | selected (operands : List (FirstFilledFieldOperand model))

namespace FirstFilledFieldSource

/-- Payload declarations alone determine carrier agreement. -/
def declarations : FirstFilledFieldSource model → List FlatFieldDecl
  | .star source => [source.declaration]
  | .list fields => fields
  | .selected operands => operands.flatMap (·.declarations)

def referencesWith (source : FirstFilledFieldSource model) (field : FieldId)
    (filterReads : CorrelatedHaving → Bool) : Bool :=
  match source with
  | .selected operands => operands.any (·.referencesWith field filterReads)
  | source => source.declarations.any (·.id == field)

def referencesField (source : FirstFilledFieldSource model) (field : FieldId) : Bool :=
  source.referencesWith field (·.referencesField field)

/-- The fields `referencesWith` reads whatever the filters read, where every operand lists its own. -/
def fieldIds? : FirstFilledFieldSource model → Option (List FieldId)
  | .selected operands => fieldIdsOfAll? FirstFilledFieldOperand.fieldIds? operands
  | .star source => some [source.declaration.id]
  | .list fields => some (fields.map (·.id))

theorem referencesWith_eq_fieldIds {source : FirstFilledFieldSource model} {ids : List FieldId}
    (listed : source.fieldIds? = some ids) (field : FieldId) (filterReads : CorrelatedHaving → Bool) :
    source.referencesWith field filterReads = ids.contains field := by
  cases source with
  | selected operands =>
      exact any_eq_of_fieldIdsOfAll?_at field
        (fun _ _ operandListed => FirstFilledFieldOperand.referencesWith_eq_fieldIds operandListed field filterReads)
        listed
  | star source => cases listed; simp [referencesWith, declarations, FieldId.beq_eq_decide_symm]
  | list fields =>
      cases listed
      exact any_beq_eq_contains_map fields (·.id) field

/-- Selected lists have already passed the shared authored arity and binding gates. -/
def admittedShape : FirstFilledFieldSource model → Bool
  | .star source => source.isDirectSingleStar
  | .list fields => decide (2 ≤ fields.length) && fields.all (·.repeatableScope.isEmpty)
  | .selected _ => true

/-- `fieldIds?` widened to filtered stars whose filters list their producers. -/
def filteredIds? (havingIds? : CorrelatedHaving → Option (List FieldId))
    : FirstFilledFieldSource model → Option (List FieldId)
  | .selected operands => fieldIdsOfAll? (FirstFilledFieldOperand.filteredIds? havingIds?) operands
  | source => source.fieldIds?

theorem referencesWith_eq_filteredIds {havingIds? : CorrelatedHaving → Option (List FieldId)}
    {source : FirstFilledFieldSource model} {ids : List FieldId}
    (listed : source.filteredIds? havingIds? = some ids) (field : FieldId) (filterReads : CorrelatedHaving → Bool)
    (filterAgree : ∀ having havingIds, havingIds? having = some havingIds → filterReads having = havingIds.contains field) :
    source.referencesWith field filterReads = ids.contains field := by
  cases source
  case selected operands =>
    exact any_eq_of_fieldIdsOfAll?_at field
      (fun _ _ operandListed => FirstFilledFieldOperand.referencesWith_eq_filteredIds operandListed field filterReads
        filterAgree) listed
  all_goals exact referencesWith_eq_fieldIds (by simpa only [filteredIds?] using listed) field filterReads

end FirstFilledFieldSource

inductive FirstFilledListElabError where
  | shape (cause : FieldEntityShapeElabError)
  | group (cause : FilledFieldCountGroupElabError)
  | having (cause : CorrelationElabError)
  | unsupportedOperand
  deriving Repr, DecidableEq

structure CheckedFirstFilledFieldList (model : FlatModel) (declaringGroup : GroupPath) where
  source : FirstFilledFieldSource model
  declaringGroupValid : GroupPath.isValid declaringGroup = true

/-- Resolve against the computed target's binding scope. Spec/07 §5 and spec/08 §4 use the
extent's declaration order; Having captures the target binding independently of lexical origin. -/
def elaborateFirstFilledFieldList (model : FlatModel) [FlatModel.Validity model] (declaringGroup writtenGroup : GroupPath)
    (authored : SurfaceFieldEntitySource) :
    Except FirstFilledListElabError (CheckedFirstFilledFieldList model declaringGroup) := do
  let shape ← (elaborateFieldEntityShapeIn model declaringGroup
    (model.repeatableScopeForGroupPath writtenGroup) authored .manyRequired
    (some writtenGroup) writtenGroup).mapError .shape
  let group (source : CheckedEntityGroupSource model) :=
    (FirstFilledFieldOperand.group <$>
      CheckedFilledFieldCountGroupSource.ofResolved model source).mapError FirstFilledListElabError.group
  let operands ← shape.operands.mapM fun
    | .field declaration .stored => pure (FirstFilledFieldOperand.field declaration)
    | .indexed source .stored => pure (.indexed source)
    | .keyed source .stored => pure (.keyed source)
    | .star source .stored => pure (.star (.plain declaringGroup source))
    | .starHaving source having .stored =>
        (FirstFilledFieldOperand.star <$> CheckedFilledFieldStarSource.withHaving model
          declaringGroup writtenGroup source having writtenGroup).mapError .having
    | .group reference => group (.fixed reference)
    | .starredGroup source => group (.starred source)
    | .starredGroupPresence source => group (.starredPresence source)
    | _ => throw .unsupportedOperand
  if hValid : GroupPath.isValid declaringGroup = true then
    let fields := operands.filterMap fun | .field field => some field | _ => none
    let source := if fields.length == operands.length && fields.all (·.repeatableScope.isEmpty)
      then FirstFilledFieldSource.list fields else .selected operands
    pure { source, declaringGroupValid := hValid }
  else throw .unsupportedOperand

end A12Kernel
