module

public import A12Kernel.Elaboration.EnumerationComputationResult
public import A12Kernel.Elaboration.CheckedStarDocument
public import A12Kernel.Elaboration.SelectedTokenEntity
public import A12Kernel.Elaboration.StaticDiagnostic
public import A12Kernel.Elaboration.StarEnumerationValueList
public import A12Kernel.Semantics.FirstFilledValue
public import A12Kernel.Elaboration.Flat.FieldsAmong
public import A12Kernel.Semantics.FieldIdsOf
import all A12Kernel.Elaboration.SelectedTokenEntity

@[expose] public section

/-! # Checked Enumeration-target `FirstFilledValue`

This capsule adds the aggregate source admitted by the ordinary closed-Enumeration target gate. The common field-list shape owns cardinality and repeated-operand precedence; exact stored/category projections own domain compatibility; the shared first-filled scan owns value, empty, and target-poison behavior; and the computation-phase `Having` traversal preserves filter poison plus the runtime iterator's one-kept-candidate lookahead.

A self-read is classified by its **reading mode** rather than by the authored shape around it. Measured compatible stored-direct lists of two or three fields project the ordinary Kernel self-reference class in every target position; a compatible two-entry list carrying a category projection of the target projects the distinct category-target class in either operand order, whatever the other entry reads — another projection, a plain read of a different field, or a plain read of the same field. Wider, incompatible, starred, and filtered shapes retain the local refusal without an external class.
-/

namespace A12Kernel

/-- One direct, index-selected, or optionally filtered starred Enumeration/category source in an Enumeration-target `FirstFilledValue`. -/
inductive SurfaceEnumerationFirstFilledOperand where
  | field (operand : SurfaceTextFieldOperand)
  | indexed (source : SurfaceSemanticIndex) (form : FieldEntityReadForm)
  | keyed (source : SurfaceKeyedEntityExtent) (form : FieldEntityReadForm)
  | star (path : SurfaceStarFieldPath)
      (projectionRef : EnumerationProjectionRef := .stored)
      (having : Option SurfaceCorrelatedHaving := none)
  deriving Repr, DecidableEq

/-- A nonempty authored Enumeration/category `FirstFilledValue` source. -/
structure SurfaceEnumerationFirstFilledSource where
  first : SurfaceEnumerationFirstFilledOperand
  rest : List SurfaceEnumerationFirstFilledOperand
  deriving Repr, DecidableEq

namespace SurfaceEnumerationFirstFilledOperand

/-- Lower one slot to the shared entity-list surface, retaining the reading form so the shared repeated-operand gate keeps a stored read and a category projection of one field apart. -/
def toFieldEntityOperand : SurfaceEnumerationFirstFilledOperand →
    SurfaceFieldEntityOperand
  | .indexed source form => .indexed source form
  | .keyed source form => .keyed source form
  | .field (.direct path) => .field path .stored
  | .field (.category path category) => .field path (.projected category)
  | .star path projection none => .star path (match projection with
      | .stored => .stored | .category name => .projected name)
  | .star path projection (some having) => .starHaving path having (match projection with
      | .stored => .stored | .category name => .projected name)

end SurfaceEnumerationFirstFilledOperand

namespace SurfaceEnumerationFirstFilledSource

def toFieldEntitySource (source : SurfaceEnumerationFirstFilledSource) :
    SurfaceFieldEntitySource :=
  {
    first := source.first.toFieldEntityOperand
    rest := source.rest.map (·.toFieldEntityOperand)
  }

end SurfaceEnumerationFirstFilledSource

/-- Recover every declaration-owned Enumeration projection; a String slot cannot disappear
from an assignment's whole-domain compatibility check (spec/09 computation source compatibility). -/
def CheckedSelectedTokenEntity.enumerationProjections? (source : CheckedSelectedTokenEntity model) :
    Option (List CheckedEnumerationProjection) :=
  source.slots.mapM fun slot => match slot.operand with
    | .string _ => none
    | .enumeration operand => model.checkedEnumerationOperandIn? slot.declaration.repeatableScope operand

/-- One checked source slot tied to the exact validated model, reading scope, and selected Enumeration projection. -/
inductive CheckedEnumerationFirstFilledOperand (model : FlatModel)
    (scope : List RepeatableLevel) where
  | field (path : List String) (operand : FlatEnumerationOperand)
      (projection : CheckedEnumerationProjection)
      (owned : model.checkedEnumerationOperandIn? scope operand = some projection)
  | star (source : CheckedStarEnumerationSource model)
  | selected (source : CheckedSelectedTokenEntity model)
      (projections : List CheckedEnumerationProjection)
      (owned : source.enumerationProjections? = some projections)

namespace CheckedEnumerationFirstFilledOperand

def directFieldId? : CheckedEnumerationFirstFilledOperand model scope →
    Option FieldId
  | .field _ operand _ _ => some operand.field.id
  | .star _ | .selected .. => none

/-- The identity this family's repeated-operand rule compares. It matches the shared gate's identity: a stored read and a category projection of one field are two operands, so only a same-form repeat is a duplicate. -/
def operandIdentity? : CheckedEnumerationFirstFilledOperand model scope →
    Option (FieldId × EnumerationProjectionRef)
  | .field _ operand _ _ => some (operand.field.id, operand.projectionRef)
  | .star _ | .selected .. => none

def isStar : CheckedEnumerationFirstFilledOperand model scope → Bool
  | .field .. | .selected .. => false
  | .star _ => true

def isAlreadyMany : CheckedEnumerationFirstFilledOperand model scope → Bool
  | .field .. => false
  | .star _ => true
  | .selected source .. => source.isAlreadyMany

def path : CheckedEnumerationFirstFilledOperand model scope → List String
  | .field path _ _ _ => path
  | .star source => source.source.declaration.path
  | .selected source .. => source.path

def projections : CheckedEnumerationFirstFilledOperand model scope →
    List CheckedEnumerationProjection
  | .field _ _ projection _ => [projection]
  | .star source => [source.operand]
  | .selected _ projections _ => projections

/-- Complete operand inventories include index/key reads, even when the value scan stops early. Selected slots inventory the model declarations; a filtered star keeps its source before filter-only fields. -/
def fieldDependencies : CheckedEnumerationFirstFilledOperand model scope →
    List FieldId
  | .field _ source _ _ => [source.field.id]
  | .selected source .. => (model.fields.filter (fun field => source.referencesField field.id)).map (·.id)
  | .star source =>
      source.source.declaration.id ::
        (source.filter.map (fun having => having.condition.fieldIds)).getD []

/-- `fieldDependencies` reading a selected operand's fields from the model's tables in declaration order
(`FlatModel.fieldsAmong`): testing every model field per operand made planning a model with an Enumeration
`FirstFilledValue` per block grow with its size squared (scaling guard, 2026-11-29). -/
def fieldDependenciesFast : CheckedEnumerationFirstFilledOperand model scope → List FieldId
  | .selected source .. => (model.fieldsAmong (selectionFieldIds source.source)).map (·.id)
  | operand => operand.fieldDependencies

@[csimp] theorem fieldDependencies_eq_fast : @fieldDependencies = @fieldDependenciesFast := by
  funext model scope operand
  cases operand with
  | selected source _ _ =>
      show _ = (model.fieldsAmong (selectionFieldIds source.source)).map (·.id)
      rw [model.fieldsAmong_eq]
      exact congrArg _ (List.filter_congr fun field _ => referencesField_eq_selectionFieldIds source.source field.id)
  | _ => rfl

def referencesWith (operand : CheckedEnumerationFirstFilledOperand model scope)
    (field : FieldId) (filterReads : CorrelatedHaving → Bool) : Bool :=
  match operand with
  | .field _ source _ _ => source.field.id == field
  | .selected .. => operand.fieldDependencies.contains field
  | .star source => source.source.declaration.id == field ||
      source.filter.any (fun having => filterReads having.condition)

/-- The fields `referencesWith` reads whatever the filters read, unless a star's filter reads some. -/
def fieldIds? : CheckedEnumerationFirstFilledOperand model scope → Option (List FieldId)
  | .star source => if source.filter.isNone then some [source.source.declaration.id] else none
  | operand => some operand.fieldDependencies

theorem referencesWith_eq_fieldIds {operand : CheckedEnumerationFirstFilledOperand model scope}
    {ids : List FieldId} (listed : operand.fieldIds? = some ids) (field : FieldId)
    (filterReads : CorrelatedHaving → Bool) : operand.referencesWith field filterReads = ids.contains field := by
  cases operand with
  | field _ source _ _ =>
      simp only [fieldIds?, Option.some.injEq] at listed; subst listed
      simp [referencesWith, fieldDependencies, FieldId.beq_eq_decide_symm]
  | selected source _ _ =>
      simp only [fieldIds?, Option.some.injEq] at listed; subst listed; rfl
  | star source =>
      simp only [fieldIds?] at listed
      cases filtered : source.filter with
      | none =>
          simp only [filtered, Option.isNone_none, ↓reduceIte, Option.some.injEq] at listed; subst listed
          simp [referencesWith, filtered, FieldId.beq_eq_decide_symm]
      | some _ => simp [filtered] at listed

/-- `fieldIds?` widened to a filtered star whose filter lists its producers. -/
def filteredIds? (havingIds? : CorrelatedHaving → Option (List FieldId))
    : CheckedEnumerationFirstFilledOperand model scope → Option (List FieldId)
  | .star source => match source.filter with
    | none => some [source.source.declaration.id]
    | some having => (source.source.declaration.id :: ·) <$> havingIds? having.condition
  | operand => operand.fieldIds?

theorem referencesWith_eq_filteredIds {havingIds? : CorrelatedHaving → Option (List FieldId)}
    {operand : CheckedEnumerationFirstFilledOperand model scope}
    {ids : List FieldId} (listed : operand.filteredIds? havingIds? = some ids) (field : FieldId)
    (filterReads : CorrelatedHaving → Bool)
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

def referencesField (operand : CheckedEnumerationFirstFilledOperand model scope)
    (field : FieldId) : Bool :=
  operand.referencesWith field (·.referencesField field)

private def isStoredDirect : CheckedEnumerationFirstFilledOperand model scope → Bool
  | .field _ source _ _ =>
      match source.projectionRef with
      | .stored => true
      | .category _ => false
  | .star _ | .selected .. => false

private def isCategory : CheckedEnumerationFirstFilledOperand model scope → Bool
  | .field _ source _ _ =>
      match source.projectionRef with
      | .stored => false
      | .category _ => true
  | .star _ | .selected .. => false

private def isSelected : CheckedEnumerationFirstFilledOperand model scope → Bool
  | .selected .. => true
  | .field .. | .star _ => false

def allowedFor (operand : CheckedEnumerationFirstFilledOperand model scope)
    (target : CheckedEnumerationProjection) : Bool :=
  operand.projections.all (·.compatibleWithTarget target)

end CheckedEnumerationFirstFilledOperand

def firstDuplicateDirectEnumerationFirstFilledField? :
    List (CheckedEnumerationFirstFilledOperand model scope) → Option FieldId
  | [] => none
  | operand :: remaining =>
      match operand.operandIdentity? with
      | none => firstDuplicateDirectEnumerationFirstFilledField? remaining
      | some identity =>
          if remaining.any fun candidate =>
              candidate.operandIdentity? == some identity then
            some identity.1
          else
            firstDuplicateDirectEnumerationFirstFilledField? remaining

/-- How a computation reads its own computed field. The Kernel classifies a
target self-read by this **reading mode** rather than by the authored shape
around it, and a projected read pre-empts a plain one wherever both occur. -/
private inductive EnumerationTargetReadMode where
  /-- Every occurrence of the target reads its stored value directly. -/
  | plain
  /-- Some occurrence of the target reads it through a category projection. -/
  | projected
  deriving Repr, DecidableEq

/-- The checked source retains the common aggregate shape plus its reading scope, compatibility, and target-reference certificates. -/
structure CheckedEnumerationFirstFilledSource (model : FlatModel)
    (scope : List RepeatableLevel) where
  first : CheckedEnumerationFirstFilledOperand model scope
  rest : List (CheckedEnumerationFirstFilledOperand model scope)
  modelWellFormed : model.validate.isOk = true
  /-- `soleAllowed` only for a plain keyed scalar read lowered as a one-operand scan. -/
  arity : EntityListArity := .manyRequired
  requiredMultiplicity : (arity.allowsSole || first.isAlreadyMany || !rest.isEmpty) = true
  uniqueDirectOperands :
    firstDuplicateDirectEnumerationFirstFilledField? (first :: rest) = none

namespace CheckedEnumerationFirstFilledSource

def operands (source : CheckedEnumerationFirstFilledSource model scope) :
    List (CheckedEnumerationFirstFilledOperand model scope) :=
  source.first :: source.rest

/-- Complete checked-plan field inventory follows authored slots and each slot’s owned dependency order. Runtime may stop before later operands or filter reads. -/
def fieldDependencies (source : CheckedEnumerationFirstFilledSource model scope) :
    List FieldId :=
  (source.operands.flatMap (fun operand => operand.fieldDependencies)).eraseDups

def referencesWith (source : CheckedEnumerationFirstFilledSource model scope)
    (field : FieldId) (filterReads : CorrelatedHaving → Bool) : Bool :=
  source.operands.any (·.referencesWith field filterReads)

/-- The fields `referencesWith` reads whatever the filters read, where every operand lists its own. -/
def fieldIds? (source : CheckedEnumerationFirstFilledSource model scope) : Option (List FieldId) :=
  fieldIdsOfAll? CheckedEnumerationFirstFilledOperand.fieldIds? source.operands

theorem referencesWith_eq_fieldIds {source : CheckedEnumerationFirstFilledSource model scope}
    {ids : List FieldId} (listed : source.fieldIds? = some ids) (field : FieldId)
    (filterReads : CorrelatedHaving → Bool) : source.referencesWith field filterReads = ids.contains field :=
  any_eq_of_fieldIdsOfAll?_at field
    (fun _ _ operandListed => CheckedEnumerationFirstFilledOperand.referencesWith_eq_fieldIds operandListed field
      filterReads) listed

/-- `fieldIds?` widened to filtered stars whose filters list their producers: the list answers every
filter-reads test answering as those lists, the plan's read and producer tests among them. -/
def filteredIds? (havingIds? : CorrelatedHaving → Option (List FieldId))
    (source : CheckedEnumerationFirstFilledSource model scope) : Option (List FieldId) :=
  fieldIdsOfAll? (CheckedEnumerationFirstFilledOperand.filteredIds? havingIds?) source.operands

theorem referencesWith_eq_filteredIds {havingIds? : CorrelatedHaving → Option (List FieldId)}
    {source : CheckedEnumerationFirstFilledSource model scope}
    {ids : List FieldId} (listed : source.filteredIds? havingIds? = some ids) (field : FieldId)
    (filterReads : CorrelatedHaving → Bool)
    (filterAgree : ∀ having havingIds, havingIds? having = some havingIds → filterReads having = havingIds.contains field) :
    source.referencesWith field filterReads = ids.contains field :=
  any_eq_of_fieldIdsOfAll?_at field
    (fun _ _ operandListed => CheckedEnumerationFirstFilledOperand.referencesWith_eq_filteredIds operandListed field
      filterReads filterAgree) listed

def referencesField (source : CheckedEnumerationFirstFilledSource model scope)
    (field : FieldId) : Bool :=
  source.referencesWith field (·.referencesField field)

def allowedFor (source : CheckedEnumerationFirstFilledSource model scope)
    (target : CheckedEnumerationProjection) : Bool :=
  source.operands.all (fun operand => operand.allowedFor target)

/-- Whether the source is two stored direct reads, the list in which a repeatable target's self-read
was measured whatever the other entry's domain (rows `uf13`–`uf15` of the
[row-target batch](../../evidence/kernel-30.8.1/captures/k22-static-s3-2026-10-24/)); unlike the
fixed target's denominator below, an incompatible partner is inside it. -/
@[no_expose] def isStoredDirectPair
    (source : CheckedEnumerationFirstFilledSource model scope) : Bool :=
  source.operands.length == 2 && source.operands.all (·.isStoredDirect)

/-- Fold the reading mode over the operands that actually name the computed
field, then keep only the externally measured denominator around it.

The class is decided by *how* the target is read, so one category occurrence
selects the projected mode however the rest of the list reads. The surrounding
bound is the measured one and differs per mode: compatible stored-direct lists
were measured at length two and three, while a list carrying a projection was
measured at length two only. A keyed or indexed read of another field ahead of
a stored-direct self-read was measured at length two (`semantic-index-reads-2026-10-14`
row `p11`); the reversed order and a selected self-read stay outside it. A star never contributes a mode, and an incompatible source stays
outside the denominator entirely.

Every two-entry pairing this fold classifies is externally measured, including
the one whose plain entry names a *different* field: such a read is inert for
this class, so the pair reports the projected class in either operand order.
That row exists because the composition it replaced, that an other-field read
contributes nothing and therefore only the projected self-read decides, reads as
settled without having been measured. -/
private def measuredTargetReadMode?
    (source : CheckedEnumerationFirstFilledSource model scope)
    (targetField : FieldId) (target : CheckedEnumerationProjection) :
    Option EnumerationTargetReadMode :=
  let operands := source.operands
  let selfReads := operands.filter fun operand => operand.referencesField targetField
  if !source.allowedFor target then
    none
  else if selfReads.any (fun operand => operand.isCategory) then
    if operands.length == 2 && operands.all (fun operand => operand.isStoredDirect || operand.isCategory) then
      some .projected
    else
      none
  else if selfReads.any (fun operand => operand.isStoredDirect) then
    if (operands.length == 2 || operands.length == 3) &&
        operands.all (fun operand => operand.isStoredDirect) then
      some .plain
    else match operands with
      | [selected, direct] =>
          if selected.isSelected && !selected.referencesField targetField &&
              direct.isStoredDirect && direct.referencesField targetField then some .plain else none
      | _ => none
  else
    none

end CheckedEnumerationFirstFilledSource

inductive EnumerationFirstFilledComputationElabError where
  | target (error : EnumerationComputationElabError)
  | shape (error : FieldEntityShapeElabError)
  | directSource (error : ElabError)
  | selectedSource (error : TokenEntityGroupError)
  | selectedNotEnumeration (path : List String)
  | starSource (error : StarEnumerationValueListElabError)
  | sourceIncompatible (sourcePath targetPath : List String)
  | targetSelfReference (field : FieldId)
  | targetSelfReferenceAtPlainRead (field : FieldId)
  | targetSelfReferenceAtProjectedRead (field : FieldId)
  | incoherentCore
  deriving Repr, DecidableEq

namespace EnumerationFirstFilledComputationElabError

/-- The Enumeration assignment gate retains the calculation class for a String source or a source domain that cannot fit the target (spec/09 computation source compatibility). Other operand-kind failures retain their earlier gate. -/
def calculationRefusal? : EnumerationFirstFilledComputationElabError → Option CalculationRefusal
  | .directSource (.textFieldOperandKindMismatch _ .string)
  | .starSource (.fieldNotEnumeration _ .string)
  | .sourceIncompatible _ _ => some .invalidEnumCalculation
  | _ => none

/-- Project the two measured self-read modes to their distinct Kernel diagnostic
classes. A self-reference outside the measured denominator stays local. -/
def targetDiagnostic? :
    EnumerationFirstFilledComputationElabError →
      Option KernelStaticDiagnostic
  | .targetSelfReferenceAtPlainRead _ =>
      some .errorReferenceToCalculatedField
  | .targetSelfReferenceAtProjectedRead _ =>
      some .errorSemanticIndexOrCategoryForErrorField
  | _ => none

end EnumerationFirstFilledComputationElabError

private def certifyDirectEnumerationFirstFilledOperand
    (model : FlatModel) (scope : List RepeatableLevel)
    (declaration : FlatFieldDecl)
    (projectionRef : EnumerationProjectionRef) :
    Except EnumerationFirstFilledComputationElabError
      (CheckedEnumerationFirstFilledOperand model scope) :=
  match declaration.policy.kind, declaration.enumeration with
  | .enumeration, some source =>
      match elaborateEnumeration source with
      | .error _ => throw .incoherentCore
      | .ok checked =>
          match checkEnumerationProjection checked projectionRef with
          | .error error =>
              throw (.directSource (.enumerationOperand declaration.path error))
          | .ok projection =>
              let operand : FlatEnumerationOperand := {
                field := { id := declaration.id }
                projectionRef
                projection := projection.projection
              }
              match hOwned : model.checkedEnumerationOperandIn? scope operand with
              | none => throw .incoherentCore
              | some modelProjection =>
                  pure (.field declaration.path operand modelProjection hOwned)
  | actual, _ =>
      throw (.directSource
        (.textFieldOperandKindMismatch declaration.path actual.surfaceKind))

private def certifySelectedEnumerationFirstFilledOperand
    (source : Sum (CheckedSemanticIndexSource model) (CheckedKeyedEntityExtent model))
    (form : FieldEntityReadForm) :
    Except EnumerationFirstFilledComputationElabError (CheckedEnumerationFirstFilledOperand model scope) := do
  let selected ← CheckedSelectedTokenEntity.certify source form.projectionRef |>.mapError .selectedSource
  match owned : selected.enumerationProjections? with
  | none => throw (.selectedNotEnumeration selected.path)
  | some projections => pure (.selected selected projections owned)

private def certifyEnumerationFirstFilledOperand
    (declaringGroup bindingGroup : GroupPath) (scope : List RepeatableLevel) :
    ResolvedFieldEntityOperand model → SurfaceEnumerationFirstFilledOperand →
      Except EnumerationFirstFilledComputationElabError
        (CheckedEnumerationFirstFilledOperand model scope)
  | .indexed source form, .indexed _ _ => certifySelectedEnumerationFirstFilledOperand (.inl source) form
  | .keyed source form, .keyed _ _ => certifySelectedEnumerationFirstFilledOperand (.inr source) form
  | .field declaration form, .field _ =>
      certifyDirectEnumerationFirstFilledOperand model scope declaration
        (match form with
          | .stored => .stored
          | .projected category => .category category)
  | .star source _, .star _ projectionRef _ =>
      do pure (.star (← certifyStarEnumerationSource declaringGroup source
        projectionRef none bindingGroup |>.mapError .starSource))
  | .starHaving source having _, .star _ projectionRef _ =>
      do pure (.star (← certifyStarEnumerationSource declaringGroup source
        projectionRef (some having) bindingGroup |>.mapError .starSource))
  | _, _ => throw .incoherentCore

private def certifyEnumerationFirstFilledOperands
    (declaringGroup bindingGroup : GroupPath) (scope : List RepeatableLevel) :
    List (ResolvedFieldEntityOperand model) →
      List SurfaceEnumerationFirstFilledOperand →
      Except EnumerationFirstFilledComputationElabError
        (List (CheckedEnumerationFirstFilledOperand model scope))
  | [], [] => pure []
  | resolved :: resolvedRest, authored :: authoredRest => do
      pure ((← certifyEnumerationFirstFilledOperand declaringGroup bindingGroup scope resolved authored) ::
        (← certifyEnumerationFirstFilledOperands declaringGroup bindingGroup scope resolvedRest authoredRest))
  | _, _ => throw .incoherentCore

/-- `targetGroup` places source refusals; `bindingGroup` supplies captured filter rows.
The addressed carrier keeps its diagnostic-placement boundary separate from actual target scope (spec/07 §3). -/
@[no_expose] def elaborateEnumerationFirstFilledSource
    (model : FlatModel) [FlatModel.Validity model] (declaringGroup : GroupPath)
    (scope : List RepeatableLevel)
    (authored : SurfaceEnumerationFirstFilledSource) (targetGroup : GroupPath)
    (bindingGroup : GroupPath := targetGroup) (arity : EntityListArity := .manyRequired) :
    Except EnumerationFirstFilledComputationElabError
      (CheckedEnumerationFirstFilledSource model scope) := do
  let shape ← elaborateFieldEntityShapeIn model declaringGroup scope
      authored.toFieldEntitySource arity (writtenGroup := targetGroup)
    |>.mapError .shape
  let first ← certifyEnumerationFirstFilledOperand declaringGroup bindingGroup scope shape.first authored.first
  let rest ← certifyEnumerationFirstFilledOperands declaringGroup bindingGroup scope shape.rest authored.rest
  if hMultiplicity : (arity.allowsSole || first.isAlreadyMany || !rest.isEmpty) = true then
    match hDuplicate :
        firstDuplicateDirectEnumerationFirstFilledField? (first :: rest) with
    | some _ => throw .incoherentCore
    | none =>
        pure {
          first
          rest
          modelWellFormed := shape.modelWellFormed
          arity
          requiredMultiplicity := hMultiplicity
          uniqueDirectOperands := hDuplicate
        }
  else
    throw .incoherentCore

/-- One checked aggregate assignment into an ordinary closed-Enumeration target. -/
structure CheckedEnumerationFirstFilledComputationOperation
    (model : FlatModel) where
  target : CheckedEnumerationComputationTarget model
  source : CheckedEnumerationFirstFilledSource model []
  sourceAllowed : source.allowedFor target.projection = true
  targetNotReferenced : source.referencesWith target.field (·.forbidsTarget target.field) = false

/-- Check shape and exact Enumeration/category compatibility before runtime. -/
@[no_expose] def elaborateEnumerationFirstFilledComputation
    (model : FlatModel) [FlatModel.Validity model] (declaringGroup : GroupPath) (targetField : FieldId)
    (authored : SurfaceEnumerationFirstFilledSource) (arity : EntityListArity := .manyRequired) :
    Except EnumerationFirstFilledComputationElabError
      (CheckedEnumerationFirstFilledComputationOperation model) := do
  let target ← elaborateEnumerationComputationTarget model targetField
    |>.mapError .target
  -- The target's group places a refusal, as on every measured computation carrier
  -- ([checkpoint](../../docs/sources/group-list-and-capacity-probes.md#src-walk-batch-reading-scope)).
  let source ← elaborateEnumerationFirstFilledSource model declaringGroup [] authored
    target.path.dropLast (arity := arity)
  if hReference : source.referencesWith target.field (·.forbidsTarget target.field) = true then
    match source.measuredTargetReadMode? target.field target.projection with
    | some .plain => throw (.targetSelfReferenceAtPlainRead target.field)
    | some .projected => throw (.targetSelfReferenceAtProjectedRead target.field)
    | none => throw (.targetSelfReference target.field)
  else if hAllowed : source.allowedFor target.projection = true then
    pure {
      target
      source
      sourceAllowed := hAllowed
      targetNotReferenced := by
        cases hValue : source.referencesWith target.field (·.forbidsTarget target.field) with
        | false => rfl
        | true => exact False.elim (hReference hValue)
    }
  else
    match source.operands.find? fun operand =>
        !operand.allowedFor target.projection with
    | some operand =>
        throw (.sourceIncompatible operand.path target.path)
    | none => throw .incoherentCore

private def scanEnumerationFirstFilledStar
    (source : CheckedStarEnumerationSource model)
    (read : Env → FieldId → RawCell) (environments : List Env)
    (state : FirstFilledScanState) :
    FirstFilledScanState ⊕ FirstFilledTokenResult :=
  match scanFirstFilledItems (source.valueListCellAt .computation read)
      environments state with
  | .inl next => .inl next
  | .inr result => .inr result.asToken

/-- Consume a filtered star through the computation iterator's one-kept-candidate lookahead. Filter poison is terminal; target classification remains stop-at-first. -/
private def scanFilteredEnumerationFirstFilledStar (document : Document)
    (source : CheckedStarEnumerationSource model)
    (having : CheckedStarHaving model source.source source.bindingGroup)
    (filterRead : Env → FieldId → CheckedCell)
    (starRead : Env → FieldId → RawCell) (outer : Env)
    (resolved : ResolvedStarTopology) (candidates : List Env) (state : FirstFilledScanState)
    (world : Option World := none) :
    Except CorrelationRuntimeFault (FirstFilledScanState ⊕ FirstFilledTokenResult) := do
  let inCapacity := SlotSet.of resolved.environments
  match ← scanFilteredComputationFirstFilled having.condition
      (({ read := model.filterRead document filterRead, world } : CorrelationContext).withModelComputationGroups model document) outer
      (fun row => if inCapacity.contains row then source.valueListCellAt .computation starRead row else .empty)
      candidates resolved.domain.hasOpenTail state with
  | .inl next => pure (.inl next)
  | .inr result => pure (.inr result.asToken)

private def scanEnumerationFirstFilledOperand
    (document : Document) (outer : Env) (direct : FlatContext)
    (filterRead : Env → FieldId → CheckedCell)
    (starRead : Env → FieldId → RawCell) (state : FirstFilledScanState) :
    CheckedEnumerationFirstFilledOperand model [] →
      Except StarAddressingError
        (FirstFilledScanState ⊕ FirstFilledTokenResult)
  | .selected source .. => throw (.unsupportedGroupOperand source.path)
  | .field _ operand _ _ =>
      match state.step ((FlatTextFieldOperand.enumeration operand).checkedValueListCellAt
          .computation (direct.read operand.field.id)) with
      | .continue next => pure (.inl next)
      | .done result => pure (.inr result.asToken)
  | .star source => do
      let resolved ← source.source.path.resolveInCapacity document outer
      match source.filter with
      | none =>
          pure (scanEnumerationFirstFilledStar source starRead resolved.environments
            (state.enterSelection resolved.environments.isEmpty
              resolved.domain.hasOpenTail false))
      | some having => do
          let candidates ← model.filterEnvironmentsIn source.source.path
            document outer
          (scanFilteredEnumerationFirstFilledStar document (world := direct.world) source having filterRead
            starRead outer resolved candidates state).mapError (fun
              | .calendarUnavailable => .unsupportedDateCalendar
              | .valueFailure => .temporalValueFailure
              | .worldUnavailable => .worldUnavailable
              | .typeValidityValueFailure => .typeValidityValueFailure
              | .stringExpressionUnavailable => .stringExpressionUnavailable
              | .storedTextUnavailable fieldId => .storedTextUnavailable fieldId
              | .groupUnavailable path => .unsupportedGroupOperand path)

private def scanEnumerationFirstFilledOperands
    (document : Document) (outer : Env) (direct : FlatContext)
    (filterRead : Env → FieldId → CheckedCell)
    (starRead : Env → FieldId → RawCell) :
    List (CheckedEnumerationFirstFilledOperand model []) → FirstFilledScanState →
      Except StarAddressingError FirstFilledTokenResult
  | [], _ => pure .noValue
  | operand :: remaining, state => do
      match ← scanEnumerationFirstFilledOperand document outer direct filterRead
          starRead state operand with
      | .inl next =>
          scanEnumerationFirstFilledOperands document outer direct filterRead starRead
            remaining next
      | .inr result => pure result

namespace CheckedEnumerationFirstFilledSource

/-- Lazily resolve and scan checked operands in authored order at computation phase. -/
@[no_expose] def evaluate (source : CheckedEnumerationFirstFilledSource model [])
    (document : Document) (outer : Env) (directRead : RawFlatContext)
    (filterRead : Env → FieldId → CheckedCell)
    (starRead : Env → FieldId → RawCell)
    (world : Option World := none) :
    Except StarAddressingError FirstFilledTokenResult :=
  scanEnumerationFirstFilledOperands document outer { (model.checkContext directRead) with world }
    filterRead starRead source.operands {}

private def checkedDirectCellAt (document : CheckedDocument model)
    (read : CellAddr → Except CheckedDocumentError CheckedCell)
    (environment : Env) (operand : FlatEnumerationOperand) :
    Except CheckedAddressingError (ValueListCell .token) := do
  let cell ← document.checkedCellWithRead read environment operand.field.id
  pure ((FlatTextFieldOperand.enumeration operand).checkedValueListCellAt
    .computation cell)

private def checkedStarCellAt (document : CheckedDocument model)
    (read : CellAddr → Except CheckedDocumentError CheckedCell)
    (environment : Env) (source : CheckedStarEnumerationSource model) :
    Except CheckedAddressingError (ValueListCell .token) := do
  let cell ← document.checkedCellWithRead read environment
    source.source.declaration.id
  pure (source.operand.projection.asValueListCell
    (observeCell .computation cell))

private def scanCheckedDocumentOperand
    (document : CheckedDocument model)
    (read : CellAddr → Except CheckedDocumentError CheckedCell) (outer : Env)
    (state : FirstFilledScanState)
    (world : Option World := none) (columns : SemanticIndexColumnReader) :
    CheckedEnumerationFirstFilledOperand model scope →
      Except CheckedAddressingError
        (FirstFilledScanState ⊕ FirstFilledTokenResult)
  | .selected source .. => do
      let side ← source.sideWith .computation document.readDocument outer
        (document.computationCellAt read outer) (document.storedTextWithRead read outer)
        (document.computationCellAt read) columns
      match scanFirstFilledItems id side.cells
          (state.enterSelection side.cells.isEmpty side.hasUninstantiatedTail side.hasHaving) with
      | .inl next => pure (.inl next)
      | .inr result => pure (.inr result.asToken)
  | .field _ operand _ _ => do
      match state.step (← checkedDirectCellAt document read outer operand) with
      | .continue next => pure (.inl next)
      | .done result => pure (.inr result.asToken)
  | .star source => do
      let resolved ←
        (source.source.path.resolveInCapacity document.readDocument outer)
          |>.mapError .addressing
      match source.filter with
      | none =>
          match ← scanFirstFilledItemsResolving
              (fun environment => checkedStarCellAt document read environment source)
              resolved.environments
              (state.enterSelection resolved.environments.isEmpty
                resolved.domain.hasOpenTail false) with
          | .inl next => pure (.inl next)
          | .inr result => pure (.inr result.asToken)
      | some having => do
          let read := document.filterReadWith read
          let candidates ← source.source.filterEnvironments document outer false
          match ← scanFilteredComputationFirstFilledResolving having.condition
              (document.resolvingCorrelationContextWithRead (world := world) read) outer
              (fun environment => checkedStarCellAt document read environment source)
              candidates resolved.domain.hasOpenTail state with
          | .inl next => pure (.inl next)
          | .inr result => pure (.inr result.asToken)

private def scanCheckedDocumentOperands
    (document : CheckedDocument model)
    (read : CellAddr → Except CheckedDocumentError CheckedCell) (outer : Env)
    (world : Option World := none) (columns : SemanticIndexColumnReader) :
    List (CheckedEnumerationFirstFilledOperand model scope) → FirstFilledScanState →
      Except CheckedAddressingError FirstFilledTokenResult
  | [], _ => pure .noValue
  | operand :: remaining, state => do
      match ← scanCheckedDocumentOperand (world := world) document read outer state columns operand with
      | .inl next =>
          scanCheckedDocumentOperands (world := world) document read outer columns remaining next
      | .inr result => pure result

/-- Evaluate the checked Enumeration/category source through one exact-address read view. Exact reads and resolving filters share the view while topology remains owned by the immutable checked document. -/
@[no_expose] def evaluateCheckedDocumentWithRead
    (source : CheckedEnumerationFirstFilledSource model scope)
    (document : CheckedDocument model)
    (read : CellAddr → Except CheckedDocumentError CheckedCell) (outer : Env)
    (world : Option World := none) (columns : SemanticIndexColumnReader := document.resolveSemanticIndexColumnWith read) :
    Except CheckedAddressingError FirstFilledTokenResult :=
  scanCheckedDocumentOperands (world := world) document read outer columns source.operands {}

/-- Evaluate the checked Enumeration/category source against one immutable checked document. -/
def evaluateCheckedDocument
    (source : CheckedEnumerationFirstFilledSource model scope)
    (document : CheckedDocument model) (outer : Env)
    (world : Option World := none) :
    Except CheckedAddressingError FirstFilledTokenResult :=
  source.evaluateCheckedDocumentWithRead (world := world) document document.read outer

end CheckedEnumerationFirstFilledSource

namespace CheckedEnumerationFirstFilledComputationOperation

def referencesWith (operation : CheckedEnumerationFirstFilledComputationOperation model) (field : FieldId)
    (filterReads : CorrelatedHaving → Bool) : Bool :=
  operation.source.referencesWith field filterReads

def referencesField (operation : CheckedEnumerationFirstFilledComputationOperation model) (field : FieldId) : Bool :=
  operation.referencesWith field (·.referencesField field)

/-- Project the shared first-filled computation result into the common Enumeration target result. -/
def evaluate (operation : CheckedEnumerationFirstFilledComputationOperation model)
    (document : Document) (outer : Env) (directRead : RawFlatContext)
    (filterRead : Env → FieldId → CheckedCell)
    (starRead : Env → FieldId → RawCell)
    (world : Option World := none) :
    Except StarAddressingError StringTargetOutcome := do
  let selected ← operation.source.evaluate (world := world) document outer directRead
    filterRead starRead
  pure selected.asComputationResult.asExactStringTargetOutcome

/-- Execute the existing checked first-filled scan over the immutable source topology and caller-supplied computation overlay, then classify its exact token against that immutable source target through the established model-certified Enumeration result. Structural star-addressing failure remains outside the result. -/
def executeResult
    (operation : CheckedEnumerationFirstFilledComputationOperation model)
    (input : CheckedDocument model) (outer : Env)
    (directRead : RawFlatContext)
    (filterRead : Env → FieldId → CheckedCell)
    (starRead : Env → FieldId → RawCell)
    (residualMessages : List ResidualMessage)
    (world : Option World := none) :
    Except StarAddressingError
      (EnumerationComputationRunView model ResidualMessage) := do
  let selected ← operation.source.evaluate (world := world) input.readDocument outer
    directRead filterRead starRead
  pure (EnumerationComputationRunView.fromTokenResult operation.target input
    residualMessages selected.asComputationResult)

end CheckedEnumerationFirstFilledComputationOperation

end A12Kernel
