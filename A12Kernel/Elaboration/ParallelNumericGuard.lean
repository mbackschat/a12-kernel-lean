module

public import A12Kernel.Elaboration.ParallelInstanceView
public import A12Kernel.Elaboration.ComputationNumericGuard
public import A12Kernel.Elaboration.CheckedGroupPresence

@[expose] public section

/-! # Guards of a key-joined Number computation

A joined computation evaluates its guard once per target row, with the partner row its key matches
bound beside it. The guard is therefore checked against the instance view of the joined groups,
where the ordinary guard elaborators accept partner fields as fixed reads, and it evaluates over
the joined cells by field identity (spec/09 §5; parallel-guard capture, 2026-10-14).

A group that strictly contains a joined group is not part of the join, so its presence keeps the
model's own content: its fixed fields and every instantiated descendant row. That account is the
ordinary one at the common outer binding; the retained capture shows only rows where both accounts
hold, so it remains an assumption beside its evidence item in the gap register.
-/

namespace A12Kernel

/-- The only part of a guard computation scheduling consumes: each leaf's positive or negative
group reference, with the connective structure that decides protection. Every leaf becomes a
predicate leaf carrying that reference, so the scheduling queries read it back with `id`. -/
abbrev ComputationProtectionLeaf := Option (GroupPresenceOperator × ResolvedGroupReference)

abbrev ComputationProtectionView := ComputationConditionOf Empty ComputationProtectionLeaf

def CheckedComputationCondition.protectionView (condition : CheckedComputationCondition model) :
    ComputationProtectionView :=
  condition.map fun
    | .predicate source => .predicate source.groupReference?
    | leaf => .predicate leaf.groupReference?

/-- Whether `group` strictly contains a joined group, so that the join does not narrow it. -/
def GroupPath.enclosesAny (group : GroupPath) (joined : List GroupPath) : Bool :=
  joined.any fun path => group.isPrefixOf path && group != path

/-- One authored guard leaf of a joined computation, kept with the model that certified it. -/
inductive ParallelNumericGuardPart (model : FlatModel) (joined : List GroupPath) where
  /-- Certified against the instance view, so a plain read of a joined group takes the partner row;
  it evaluates over the joined row's cells. -/
  | view (condition : CheckedComputationCondition (model.parallelInstanceView joined))
  /-- Certified against the model at the target row. A starred, keyed or filtered leaf, which the
  view cannot certify, keeps its ordinary meaning there and reads the whole document
  ([joined-carrier checkpoint](../../docs/sources/key-join-and-parallel-probes.md#src-joined-carrier-admission)). -/
  | ordinary (condition : CheckedComputationCondition model)
  /-- Certified against the model at a row of the joined partner `group`, as a leaf keyed by a
  partner field is; it evaluates at the partner row the target's key matches (joined-carrier-limits
  capture, `Cp03`, 2026-10-14). When none does it evaluates at an uninstantiated row of the group,
  whose fields read empty; the capture's row without a partner clears under that account and under
  one where the partner decides nothing, so it does not separate them. -/
  | partner (group : GroupPath) (condition : CheckedComputationCondition model)

/-- The reads a joined guard evaluates over: the joined row's cells by field identity, the document
at the target row, which carries the world a clock-reading leaf needs in every part, and the
document at each joined partner group's row. -/
structure ParallelNumericGuardContext where
  joinedRead : FieldId → CheckedCell
  ordinary : NumericComputationEvaluationContext
  partnerAt : GroupPath → Option NumericComputationEvaluationContext := fun _ => none

/-- The joined row's cells under the document's world: the context a joined operation and a view
part read through. -/
def ParallelNumericGuardContext.joinedScalar (context : ParallelNumericGuardContext) :
    ScalarComputationContext :=
  { read := context.joinedRead, world := context.ordinary.scalar.world }

/-- The computation read at one row of `document`: a target row, or a partner group's row, which is
`CheckedDocument.keyOnlyEnvironment?`'s uninstantiated free row where the key matches none. A cell of a row the
document does not instantiate reads clean empty, the account that free row takes, where the document's own read
reports it malformed. Under that malformed read a guard leaf keyed by a partner field poisoned where the Kernel
reads a clean no-match ([Q3 M2 capture](../../docs/sources/fc1b-computation-table-probes.md#src-q3-m2-capture),
`QJoinThree`'s `Jg`), and so did a joined String, Date or Enumeration copy of an unmatched partner, which the
Kernel clears for its readers ([Q3 M2c-2 capture](../../docs/sources/fc1b-computation-table-probes.md#src-q3-m2c2-capture),
`QR28`'s `Sl` and `Sk`). Only a read already malformed consults the row inventory. -/
def CheckedDocument.freeRowReadAt (document : CheckedDocument model) (environment : Env) (field : FieldId) :
    CheckedCell :=
  let cell := (document.computationContextAt environment).read field
  if cell == malformedCheckedCell && !document.computationFillContext.rowsPresent environment field then
    checkAdmittedRawCell .empty
  else cell

/-- The ordinary computation context at one row of `document`, with its own world, reading through
`freeRowReadAt`. -/
def CheckedDocument.parallelGuardContextAt (document : CheckedDocument model) (environment : Env) :
    NumericComputationEvaluationContext :=
  let reads := document.computationFillContext
  let scalar := document.computationContextAt environment
  { scalar := { scalar with read := document.freeRowReadAt environment }
    document := reads.document,
    outer := environment
    filterRead := reads.read, filterStoredText := reads.storedText, filterNumberText := reads.numberText
    starRead := reads.read, starStoredText := reads.storedText
    indexColumn? := some (document.resolveSemanticIndexColumnWith document.read) }

/-- `parallelGuardContextAt` with its keyed reads answered from `selected`'s column lookups per parent
(`CheckedDocument.parallelGuardContextAtWith_eq`): built per target row over the default reader, a guard leaf's keyed read
derived its index preliminary per read. -/
def CheckedDocument.parallelGuardContextAtWith (document : CheckedDocument model)
    (selected : SelectedIndexPreliminaries document) (environment : Env) : NumericComputationEvaluationContext :=
  { document.parallelGuardContextAt environment with indexColumn? := some (document.heldColumnReader selected) }

theorem CheckedDocument.parallelGuardContextAtWith_eq (document : CheckedDocument model)
    (selected : SelectedIndexPreliminaries document) :
    document.parallelGuardContextAtWith selected = document.parallelGuardContextAt := by
  funext environment
  simp only [parallelGuardContextAtWith, parallelGuardContextAt, heldColumnReader_eq,
    resolveSemanticIndexColumnWith_selected]

namespace ParallelNumericGuardPart

def referencesField : ParallelNumericGuardPart model joined → FieldId → Bool
  | .view condition, field => condition.referencesField field
  | .ordinary condition, field | .partner _ condition, field => condition.referencesField field

def forbidsTarget : ParallelNumericGuardPart model joined → FieldId → Bool
  | .view condition, field => condition.forbidsTarget field
  | .ordinary condition, field | .partner _ condition, field => condition.forbidsTarget field

def requiresProducer (part : ParallelNumericGuardPart model joined) (consumer producer : FieldId)
    (producerProtected : ResolvedGroupReference → Bool) : Bool :=
  match part with
  | .view condition => condition.requiresProducer consumer producer producerProtected
  | .ordinary condition | .partner _ condition =>
      condition.requiresProducer consumer producer producerProtected

/-- The fields the part reads, `referencesField`'s support, where its condition lists them. -/
def fieldIds? : ParallelNumericGuardPart model joined → Option (List FieldId)
  | .view condition => condition.fieldIds?
  | .ordinary condition | .partner _ condition => condition.fieldIds?

theorem fieldIds?_agree : FieldIdsAgree (referencesField (model := model) (joined := joined)) fieldIds? := by
  intro part ids listed field
  cases part with
  | view condition => exact CheckedComputationCondition.fieldIds?_agree condition ids listed field
  | ordinary condition | partner _ condition => exact CheckedComputationCondition.fieldIds?_agree condition ids listed field

/-- The producers the part requires under every protection, where its condition lists them. -/
def producerIds? : ParallelNumericGuardPart model joined → Option (List FieldId)
  | .view condition => condition.producerIds?
  | .ordinary condition | .partner _ condition => condition.producerIds?

theorem requiresProducer_eq_producerIds {part : ParallelNumericGuardPart model joined} {ids : List FieldId}
    (listed : part.producerIds? = some ids) (consumer producer : FieldId)
    (producerProtected : ResolvedGroupReference → Bool) :
    part.requiresProducer consumer producer producerProtected = ids.contains producer := by
  cases part with
  | view condition => exact condition.requiresProducer_eq_producerIds listed consumer producer producerProtected
  | ordinary condition | partner _ condition =>
      exact condition.requiresProducer_eq_producerIds listed consumer producer producerProtected

def protectionView : ParallelNumericGuardPart model joined → ComputationProtectionView
  | .view condition => condition.protectionView
  | .ordinary condition | .partner _ condition => condition.protectionView

/-- Whether evaluation reads the field among the joined row's cells. Group presence reads its
content fields; its complete member inventory stays a dependency of `referencesField` only. An
ordinary part reads the document instead, so it adds no cell and no route to the join. -/
def readsJoinedField : ParallelNumericGuardPart model joined → FieldId → Bool
  | .view condition, field => condition.anyLeaf fun
      | .groupPresence _ source => source.content.fields.contains field
      | leaf => CheckedComputationCondition.referencesField (.leaf leaf) field
  | .ordinary _, _ | .partner .., _ => false

/-- The fields `readsJoinedField` accepts, where the part lists them. -/
def joinedFieldIds? : ParallelNumericGuardPart model joined → Option (List FieldId)
  | .view condition => ConditionTree.fieldIdsWith? (fun
      | .groupPresence _ source => some source.content.fields
      | leaf => CheckedComputationCondition.fieldIds? (.leaf leaf)) condition
  | .ordinary _ | .partner .. => some []

theorem readsJoinedField_eq_joinedFieldIds {part : ParallelNumericGuardPart model joined} {ids : List FieldId}
    (listed : part.joinedFieldIds? = some ids) (field : FieldId) : part.readsJoinedField field = ids.contains field := by
  cases part with
  | view condition =>
      refine ConditionTree.anyLeaf_eq_fieldIdsWith_at field (fun leaf leafIds leafListed => ?_) listed
      cases leaf
      case groupPresence =>
        simp only [Option.some.injEq] at leafListed; subst leafListed; rfl
      all_goals exact CheckedComputationCondition.fieldIds?_agree _ _ leafListed field
  | ordinary _ | partner _ _ =>
      simp only [joinedFieldIds?, Option.some.injEq] at listed; subst listed; rfl

/-- Whether a field of `group` itself is admitted. -/
def partnerAdmitted (model : FlatModel) (group : GroupPath) (admits : FieldId → Bool) : Bool :=
  model.fields.any fun declaration => declaration.groupPath == group && admits declaration.id

/-- `partnerAdmitted` over the group's subtree, read from the model's tables: a joined computation's guard
tested every model field per partner part (scaling guard, 2026-11-29). -/
def partnerAdmittedFast (model : FlatModel) (group : GroupPath) (admits : FieldId → Bool) : Bool :=
  (model.groupSubtreeFields group).any fun declaration => declaration.groupPath == group && admits declaration.id

@[csimp] theorem partnerAdmitted_eq_fast : @partnerAdmitted = @partnerAdmittedFast := by
  funext model group admits
  unfold partnerAdmitted partnerAdmittedFast FlatModel.groupSubtreeFields
  rw [List.any_filter]
  congr 1
  funext declaration
  by_cases same : declaration.groupPath = group
  · subst same
    simp [(GroupPath.isPrefixOf_iff_prefix _ _).mpr (List.prefix_refl declaration.groupPath)]
  · simp [same]

/-- Whether every model field a view leaf reads is admitted. -/
def viewReadsAdmitted {model : FlatModel} (joined : List GroupPath)
    (leaf : ComputationConditionLeaf (CheckedNumericComputationAtom (model.parallelInstanceView joined))
      (CheckedComputationPredicate (model.parallelInstanceView joined))) (admits : FieldId → Bool) : Bool :=
  model.fields.all fun declaration =>
    !CheckedComputationCondition.referencesField (model := model.parallelInstanceView joined)
      (.leaf leaf) declaration.id || admits declaration.id

/-- `viewReadsAdmitted` over the fields a listing leaf names, read from the model's tables: a joined
computation's guard tested every model field per leaf (scaling guard, 2026-11-29). -/
def viewReadsAdmittedFast {model : FlatModel} (joined : List GroupPath)
    (leaf : ComputationConditionLeaf (CheckedNumericComputationAtom (model.parallelInstanceView joined))
      (CheckedComputationPredicate (model.parallelInstanceView joined))) (admits : FieldId → Bool) : Bool :=
  match CheckedComputationCondition.fieldIds? (model := model.parallelInstanceView joined) (.leaf leaf) with
  | some ids => (model.fieldsAmong ids).all (admits ·.id)
  | none => model.fields.all fun declaration =>
      !CheckedComputationCondition.referencesField (model := model.parallelInstanceView joined)
        (.leaf leaf) declaration.id || admits declaration.id

@[csimp] theorem viewReadsAdmitted_eq_fast : @viewReadsAdmitted = @viewReadsAdmittedFast := by
  funext model joined leaf admits
  unfold viewReadsAdmitted viewReadsAdmittedFast
  split
  · next ids listed =>
      rw [FlatModel.fieldsAmong_eq, List.all_filter]
      congr 1
      funext declaration
      rw [CheckedComputationCondition.fieldIds?_agree _ ids listed declaration.id]
  · rfl

/-- A view part reads direct cells only, each one admitted by `admits`. Starred, indexed, keyed
and filtered sources need an extent the joined row does not supply; group presence below a joined
group needs no row topology because the view has none there. Its predicate set is the one the
parallel-guard capture measured: field-fill lists, temporal comparisons and scalar value lists. An
ordinary part was certified at the target row and needs nothing from the join; a partner part
needs its group joined, which a route admitting one of the group's own fields shows. -/
def admitted (part : ParallelNumericGuardPart model joined) (admits : FieldId → Bool) : Bool :=
  match part with
  | .ordinary _ => true
  | .partner group _ => partnerAdmitted model group admits
  | .view condition =>
      let reads := fun (leaf : ComputationConditionLeaf _ _) => viewReadsAdmitted joined leaf admits
      condition.allLeaves fun leaf => match leaf with
        | .fieldFilled field | .fieldNotFilled field => admits field
        | .text comparison | .scalar comparison => comparison.fieldIds.all admits
        | .fieldFill _ sources => sources.all fun
            | .direct field => admits field
            | .expanded .. => false
        | .groupPresence _ source => source.starPath.isNone &&
            (source.content.rowLevels.isEmpty || source.reference.path.enclosesAny joined) &&
            source.content.fields.all admits
        | .numeric comparison => reads leaf && (comparison.left.atoms ++ comparison.right.atoms).all fun
            | .numeric (.field _) | .numeric (.temporalFieldPart ..) | .numeric (.stringLength _)
            | .numeric (.aggregate ..) => true
            | _ => false
        | .predicate (.fieldFill _ source) => reads leaf && source.source.operands.all fun
            | .field _ => true
            | _ => false
        | .predicate (.temporal _) | .predicate (.scalarValueList ..) => reads leaf
        | .predicate _ => false

/-- A view part sees only the joined row's cells, and the document only for the row topology an
enclosing group's presence consults. An ordinary part sees the document at the target row, a partner
part at its group's row; a partner group the execution bound no row for is a structural failure. -/
def eval (part : ParallelNumericGuardPart model joined) (context : ParallelNumericGuardContext) :
    Except CheckedComputationConditionError ComputationConditionResult :=
  match part with
  | .view condition =>
      let row := context.ordinary.outer
      condition.evalCheckedIn {
        scalar := { context.joinedScalar with row }
        document := context.ordinary.document, outer := row
        filterRead := fun _ => context.joinedRead, starRead := fun _ => context.joinedRead }
  | .ordinary condition => condition.evalCheckedIn context.ordinary
  | .partner group condition => match context.partnerAt group with
      | some partnerContext => condition.evalCheckedIn partnerContext
      | none => throw (.primitive .groupContextRequired)

end ParallelNumericGuardPart

private def graftProtection : ConditionTree (ParallelNumericGuardPart model joined) → ComputationProtectionView
  | .leaf part => part.protectionView
  | .and left right => .and (graftProtection left) (graftProtection right)
  | .or left right => .or (graftProtection left) (graftProtection right)

/-- A joined computation's guard: the authored connective tree over parts. -/
structure ParallelNumericGuard (model : FlatModel) where
  joined : List GroupPath
  condition : ConditionTree (ParallelNumericGuardPart model joined)

namespace ParallelNumericGuard

/-- A model-checked guard that joins no group, such as one over target-row or common-frame fields.
With nothing joined the view is the model itself, so the guard reads the joined cells as before. -/
def ofUnjoined (condition : CheckedComputationCondition model) : ParallelNumericGuard model :=
  { joined := [], condition := .leaf (.view condition) }

def referencesField (guard : ParallelNumericGuard model) (field : FieldId) : Bool :=
  guard.condition.anyLeaf (·.referencesField field)

def forbidsTarget (guard : ParallelNumericGuard model) (field : FieldId) : Bool :=
  guard.condition.anyLeaf (·.forbidsTarget field)

def requiresProducer (guard : ParallelNumericGuard model) (consumer producer : FieldId)
    (producerProtected : ResolvedGroupReference → Bool) : Bool :=
  guard.condition.anyLeaf (·.requiresProducer consumer producer producerProtected)

/-- The fields the guard reads, where every part lists its own. -/
def fieldIds? (guard : ParallelNumericGuard model) : Option (List FieldId) :=
  guard.condition.fieldIdsWith? ParallelNumericGuardPart.fieldIds?

theorem fieldIds?_agree : FieldIdsAgree (referencesField (model := model)) fieldIds? := fun guard =>
  ConditionTree.fieldIdsWith?_agree ParallelNumericGuardPart.fieldIds?_agree guard.condition

/-- The producers the guard requires under every protection, where every part lists them. -/
def producerIds? (guard : ParallelNumericGuard model) : Option (List FieldId) :=
  guard.condition.fieldIdsWith? ParallelNumericGuardPart.producerIds?

theorem requiresProducer_eq_producerIds {guard : ParallelNumericGuard model} {ids : List FieldId}
    (listed : guard.producerIds? = some ids) (consumer producer : FieldId)
    (producerProtected : ResolvedGroupReference → Bool) :
    guard.requiresProducer consumer producer producerProtected = ids.contains producer :=
  ConditionTree.anyLeaf_eq_fieldIdsWith_at producer
    (fun _ _ partListed => ParallelNumericGuardPart.requiresProducer_eq_producerIds partListed _ _ _) listed

@[no_expose] def protectionView (guard : ParallelNumericGuard model) : ComputationProtectionView :=
  graftProtection guard.condition

def readsField (guard : ParallelNumericGuard model) (field : FieldId) : Bool :=
  guard.condition.anyLeaf (·.readsJoinedField field)

/-- The fields `readsField` accepts, where every part lists them. -/
def joinedReadIds? (guard : ParallelNumericGuard model) : Option (List FieldId) :=
  guard.condition.fieldIdsWith? ParallelNumericGuardPart.joinedFieldIds?

theorem readsField_eq_joinedReadIds {guard : ParallelNumericGuard model} {ids : List FieldId}
    (listed : guard.joinedReadIds? = some ids) (field : FieldId) : guard.readsField field = ids.contains field :=
  ConditionTree.anyLeaf_eq_fieldIdsWith_at field
    (fun _ _ partListed => ParallelNumericGuardPart.readsJoinedField_eq_joinedFieldIds partListed field) listed

/-- Whether a leaf is certified at a row of the joined partner `group`, keyed by a partner field. -/
def keysPartner (guard : ParallelNumericGuard model) (group : GroupPath) : Bool :=
  guard.condition.anyLeaf fun | .partner partner _ => partner == group | _ => false

def admitted (guard : ParallelNumericGuard model) (admits : FieldId → Bool) : Bool :=
  guard.condition.allLeaves (·.admitted admits)

def eval (guard : ParallelNumericGuard model) (context : ParallelNumericGuardContext) :
    Except CheckedComputationConditionError ComputationConditionResult :=
  guard.condition.evalComputationExcept (·.eval context)

end ParallelNumericGuard

/-- The instance view of `joined`, its check read from the model's, which a step or guard leaf certifies
against. -/
structure JoinedInstanceView (model : FlatModel) (joined : List GroupPath) where
  view : FlatModel
  isView : view = model.parallelInstanceView joined
  check : {outcome // outcome = view.checkValidity}

/-- The view built for `joined`. -/
def FlatModel.joinedInstanceView (model : FlatModel) [FlatModel.Validity model] (joined : List GroupPath) :
    JoinedInstanceView model joined :=
  ⟨_, rfl, model.joinedCheck joined⟩

/-- The view's check, which a caller installs with `have`: as an instance, its head matched any model's search
and stalled one over a model still being inferred. -/
@[instance_reducible] def JoinedInstanceView.validity (view : JoinedInstanceView model joined) : FlatModel.Validity view.view :=
  ⟨.pure view.check.1, view.check.2⟩

/-- The indexed groups above `target`'s innermost indexed group, which its joined groups omit. -/
def FlatModel.joinedViewKey (model : FlatModel) (target : FlatFieldDecl) : List GroupPath :=
  ((model.indexedAncestorGroups target).dropLast).map (·.path)

/-- The model's indexed groups but those `above` lists, in model order. Those of `model.joinedViewKey target`
are the groups one joined row of `target` binds: the target's innermost indexed group and every other indexed
repeatable group outside the target's enclosing frames. Which of them a guard may read is decided afterwards by
the checked routes, so the view only lifts their repetition. -/
def FlatModel.joinedGroupsBesides (model : FlatModel) (above : List GroupPath) : List GroupPath :=
  (model.repeatableGroups.filter fun group => group.indexField.isSome && !above.contains group.path).map (·.path)

/-- One joined group list and instance view per joined set a model's targets can have, each built when first
read. Every target directly in sibling indexed groups joins every indexed group, so listing them and building
their view per step copied the model's groups and fields per step: a joined Number computation per block
planned in 4.0 and 15.4G instructions beyond the model without it at 256 and 512 blocks (scaling guard with
such a computation, 2026-11-29). -/
structure JoinedViews (model : FlatModel) where
  table : FirstByKey (List GroupPath) (List GroupPath × Thunk (Σ joined, JoinedInstanceView model joined))

/-- The views of `model`, keyed by the indexed groups above each indexed group, and by none. -/
def JoinedViews.of (model : FlatModel) [FlatModel.Validity model] : JoinedViews model :=
  let keys := [] :: (model.repeatableGroups.filter (·.indexField.isSome)).map fun group =>
    (((model.groupsAbove group.path).filter (·.indexField.isSome)).dropLast).map (·.path)
  ⟨.of (fun key => (hash key).toNat) (·.1) (keys.map fun key =>
    (key, Thunk.mk fun _ => let joined := model.joinedGroupsBesides key; ⟨joined, model.joinedInstanceView joined⟩))⟩

/-- The groups `target` joins, `model.joinedGroupsBesides (model.joinedViewKey target)`, with their instance
view, from the table where it holds them. -/
def JoinedViews.joinedFor [FlatModel.Validity model] (views : JoinedViews model) (target : FlatFieldDecl) :
    Σ joined, JoinedInstanceView model joined :=
  let key := model.joinedViewKey target
  match views.table.find? key with
  | some entry => entry.2.get
  | none => let joined := model.joinedGroupsBesides key; ⟨joined, model.joinedInstanceView joined⟩

/-- Check one guard leaf against the instance view of `joined`. A group strictly containing a
joined group regains the model's content and members, which the view would have narrowed to one row. -/
def FlatModel.elaborateParallelNumericGuardLeaf (model : FlatModel) {joined : List GroupPath}
    (joinedView : JoinedInstanceView model joined) (declaringGroup targetGroup : GroupPath)
    (surface : SurfaceComputationConditionOf SurfaceNumericComputationAtom SurfaceComputationPredicate) :
    Except CheckedComputationConditionElabError (CheckedComputationCondition (model.parallelInstanceView joined)) := do
  have := joinedView.validity
  let condition ← joinedView.isView ▸ joinedView.view.elaborateCheckedComputationCondition declaringGroup targetGroup
    surface
  pure (condition.map fun
    | .groupPresence operator source =>
        if source.reference.path.enclosesAny joined then
          .groupPresence operator { source with
            content := model.computationGroupSource source.reference.path
            members := (model.groupSubtreeFields source.reference.path).map (·.id) }
        else .groupPresence operator source
    | leaf => leaf)

/-- Choose one guard leaf's part from its checks. The view's reading wins when the joined row can
evaluate it. A leaf the view refuses, or certifies only as a kind the joined row cannot evaluate
such as a pattern, takes its ordinary reading at the target row when it has one, and otherwise
its reading at the first partner group's row that certifies it; failing all, the view's account
stands, so its refusal or its later route refusal is reported. -/
def ParallelNumericGuardPart.choose
    (view : Except ε (CheckedComputationCondition (model.parallelInstanceView joined)))
    (ordinary : Unit → Except ε (CheckedComputationCondition model))
    (partners : Unit → List (GroupPath × (Unit → Except ε (CheckedComputationCondition model)))) :
    Except ε (ParallelNumericGuardPart model joined) :=
  -- The fallbacks and their list are thunks: checked eagerly, every leaf was checked at every partner group,
  -- which a joined computation's guard lists as every other indexed group, so a guarded joined computation per
  -- block planned in its blocks squared (scaling guard, 2026-11-29).
  let fallback (_ : Unit) : Option (ParallelNumericGuardPart model joined) := match ordinary () with
    | .ok checked => some (.ordinary checked)
    | .error _ => (partners ()).findSome? fun (group, check) => match check () with
        | .ok checked => some (.partner group checked)
        | .error _ => none
  match view with
  | .ok condition =>
      if (ParallelNumericGuardPart.view condition).admitted (fun _ => true) then .ok (.view condition)
      else .ok ((fallback ()).getD (.view condition))
  | .error refusal => match fallback () with
      | some part => .ok part
      | none => .error refusal

end A12Kernel
