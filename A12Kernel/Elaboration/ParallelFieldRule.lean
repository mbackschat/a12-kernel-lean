module

public import A12Kernel.Elaboration.CustomCondition
public import A12Kernel.Elaboration.ParallelFieldPair
public import A12Kernel.Elaboration.ParallelInstanceView
public import A12Kernel.Elaboration.ValidationRule
public import A12Kernel.Semantics.NumericExpression
public import A12Kernel.Semantics.ValidationFillQuantifier
public import A12Kernel.Elaboration.IterationGuard
public import A12Kernel.Elaboration.ErrorTargetDeclaration
public import A12Kernel.Elaboration.NumericAggregate.Fields
public import A12Kernel.Elaboration.TemporalNumericInput

public section

/-! # Parallel validation over one checked field/group pair and its partners

The pair owns key identity, optional physical rows and error projection. Field leaves retain the existing scalar consumers; group leaves reuse resolved group content after index availability. A custom-condition leaf reads no field and guards no iteration; its callback receives the same invocation channels as the ordinary carrier, with the error pointer taken at the joined row. Topology anchors never count as authored references. See spec/07 §2 and the parallel-group-outer source checkpoint.
-/

namespace A12Kernel

/-- Anchors preserve the small pair API; explicit declarations retain every authored payload and
bound scalar read independently of the topology anchors (spec/07 parallel iteration). -/
inductive ParallelFieldOperand where
  | left
  | right
  | field (declaration : FlatFieldDecl)
  deriving Repr, DecidableEq

/-- One numeric comparison operand over the joined rows: a Number field, a numeric component of a temporal field, or a fixed list of Number fields. Each keeps the ordinary validation atom's fold; the kind-specific declarations are recovered from the pair, so a payload of the wrong kind fails admission rather than evaluation. An ordinary atom keeps its ordinary meaning at its [binding](A12Kernel.ParallelOrdinaryBinding): a starred aggregate at the common outer row (generated rule of the joined-carrier capture's row `j11`, 2026-10-14), a `Length` of one side's field at that side's joined row. -/
inductive ParallelNumericAtomOf (Field Ordinary : Type) where
  | field (operand : Field)
  | temporalPart (operand : Field) (part : TemporalNumericPart)
  | aggregate (op : NumericAggregateOp) (operands : List Field)
  /-- `NumberOfFilledFields` over fields of the joined row, an unmatched partner's read as empty and
  any invalid operand making the count unavailable, as the ordinary validation count does
  ([checkpoint](../../docs/sources/key-join-and-parallel-probes.md#src-joined-filled-count), `runtime`). -/
  | filledCount (operands : List Field)
  | ordinary (atom : Ordinary)
  deriving Repr, DecidableEq

namespace ParallelNumericAtomOf

/-- Every joined field the atom reads, in authored order. -/
def operands : ParallelNumericAtomOf Field Ordinary → List Field
  | .field operand | .temporalPart operand _ => [operand]
  | .aggregate _ operands | .filledCount operands => operands
  | .ordinary _ => []

def mapM [Monad m] (bind : Field → m Target) (bindOrdinary : Ordinary → m Ordinary') :
    ParallelNumericAtomOf Field Ordinary → m (ParallelNumericAtomOf Target Ordinary')
  | .field operand => .field <$> bind operand
  | .temporalPart operand part => (.temporalPart · part) <$> bind operand
  | .aggregate op operands => .aggregate op <$> operands.mapM bind
  | .filledCount operands => .filledCount <$> operands.mapM bind
  | .ordinary atom => .ordinary <$> bindOrdinary atom

end ParallelNumericAtomOf

inductive ParallelFieldLeafOf (Field Ordinary Atom : Type) where
  | groupPresence (op : GroupPresenceOperator) (reference : ResolvedGroupReference)
  | presence (side : Field) (op : RepeatableFieldPresenceOperator)
  | numeric (op : NumericComparisonOp) (left right : Field)
  /-- A field-fill quantifier over two or more fields, each read on its joined row (joined-row residual
  capture, runtime rows `fa`, `fm` and `fl`, 2026-11-05). -/
  | fill (op : FieldFillQuantifier) (operands : List Field)
  | comparison (value : NumericComparisonOf (ParallelNumericAtomOf Field Atom))
  | customCondition (name : CheckedCustomConditionName)
  /-- `FieldValuesNotUnique` over two or more direct String or Enumeration fields of the joined row
  (joined-carrier-limits capture, row `d04`, 2026-10-14). -/
  | valuesNotUnique (operands : List Field)
  /-- An ordinary flat leaf elaborated against the joined-instance view, where each pair group reads
  one row. `reads` lists the fields it reads, so admission and references see them as payloads. -/
  | flat (condition : FlatConditionLeaf) (reads : List Field)
  /-- A model-checked leaf the instance view has no flat form for, such as a starred or filtered
  aggregate, a keyed read or a pattern test. It means what the ordinary carrier means at its
  [binding](A12Kernel.ParallelOrdinaryBinding) (keyed-membership capture, rows `p00`–`p02` and
  `RPk`, 2026-10-13; joined-carrier capture, rows `k01`–`k09` and the generated rules of
  `j03`–`j10`, 2026-10-14). -/
  | ordinary (leaf : Ordinary)

/-- An ordinary comparison atom is carried by its one-atom comparison leaf `atom > 0`, checked by the
ordinary reader, so binding, admission and references answer for it as for an ordinary leaf. -/
abbrev ParallelFieldLeaf (model : FlatModel) :=
  ParallelFieldLeafOf ParallelFieldOperand (ValidationConditionLeaf model) (ValidationConditionLeaf model)

/-- A pair comparison atom of `model`. -/
abbrev ParallelNumericAtom (model : FlatModel) :=
  ParallelNumericAtomOf ParallelFieldOperand (ValidationConditionLeaf model)

/-- The numeric atom an ordinary comparison atom's leaf compares. -/
def ValidationConditionLeaf.orderedAtom? : ValidationConditionLeaf model → Option (OrderedNumericValidationAtom model)
  | .orderedNumeric _ { left := .atom atom, .. } => some atom
  | _ => none

abbrev ParallelFieldCondition (model : FlatModel) := ConditionTree (ParallelFieldLeaf model)

def CheckedParallelFieldPair.declaration (pair : CheckedParallelFieldPair model) :
    ParallelFieldOperand → FlatFieldDecl
  | .left => pair.leftDeclaration
  | .right => pair.rightDeclaration
  | .field declaration => declaration

/-- Every joined side's group with its anchor: the pair's operands, then each partner's index field, so a
partner is read at its joined level only, as the pair's partner side is. -/
def CheckedParallelFieldPair.anchoredSides (pair : CheckedParallelFieldPair model) :
    List (RepeatableGroupDecl × FlatFieldDecl) :=
  (pair.groups.leftGroup, pair.leftDeclaration) :: (pair.groups.rightGroup, pair.rightDeclaration) ::
    pair.groups.partners

/-- Whether `path` lies in a joined group. -/
def CheckedParallelFieldPair.inJoined (pair : CheckedParallelFieldPair model) (path : GroupPath) : Bool :=
  pair.groups.joinedGroups.any (·.path.isPrefixOf path)

/-- Where an ordinary leaf beside the join is evaluated. The common outer binding is preferred; a
leaf whose iterating reads it does not fix, a key field on one side's row for instance, reads the
joined row of the side `group` names, the error side's first. -/
inductive ParallelOrdinaryBinding where
  | common
  | side (group : GroupPath)
  deriving Repr, DecidableEq

/-- The binding that fixes every iterating read of `leaf`, a key field's included, or none. -/
def CheckedParallelFieldPair.ordinaryBinding? (pair : CheckedParallelFieldPair model)
    (leaf : ValidationConditionLeaf model) : Option ParallelOrdinaryBinding :=
  let common := match pair.groups.outerScopePlan with | .common shared | .framed _ shared _ => shared
  let (errorSide, others) := pair.anchoredSides.partition (·.2.id == pair.errorField)
  match ValidationCondition.ordinaryIterationScope (.leaf leaf) with
  | .ok none => some .common
  | .ok (some scope) =>
      if scope.isPrefixOf common then some .common
      else ((errorSide ++ others).find? (scope.isPrefixOf ·.2.repeatableScope)).map (.side ·.1.path)
  | .error _ => none

/-- Every model field `leaf` reads lies inside each joined group or outside its frames, or repeats nowhere. -/
def CheckedParallelFieldPair.ordinaryPlaced (pair : CheckedParallelFieldPair model)
    (leaf : ValidationConditionLeaf model) : Bool :=
  let joined := pair.groups.joinedGroups.map (·.path)
  model.fields.all fun declaration =>
    !leaf.referencesField declaration.id || joined.all fun path =>
      path.isPrefixOf declaration.groupPath ||
        !declaration.groupPath.isPrefixOf path || declaration.repeatableScope.isEmpty

/-- `ordinaryPlaced` over the fields the leaf reads (`readDeclarations`): a parallel rule tested every model
field per ordinary leaf (scaling guard, 2026-11-29). -/
def CheckedParallelFieldPair.ordinaryPlacedFast (pair : CheckedParallelFieldPair model)
    (leaf : ValidationConditionLeaf model) : Bool :=
  let joined := pair.groups.joinedGroups.map (·.path)
  leaf.readDeclarations.all fun declaration =>
    joined.all fun path =>
      path.isPrefixOf declaration.groupPath ||
        !declaration.groupPath.isPrefixOf path || declaration.repeatableScope.isEmpty

@[csimp] theorem CheckedParallelFieldPair.ordinaryPlaced_eq_fast :
    @CheckedParallelFieldPair.ordinaryPlaced = @CheckedParallelFieldPair.ordinaryPlacedFast := by
  funext model pair leaf
  simp only [ordinaryPlaced, ordinaryPlacedFast, ValidationConditionLeaf.readDeclarations, List.all_filter]

/-- Whether a binding fixes every iterating read of an ordinary leaf. A read below a joined group,
through starred children or a fixed subgroup, binds that side's joined row, an unmatched side's
key-only row included, whose children read empty (parallel-child capture, rows `q01`–`q09` and
`r01`–`r05`, two starred levels deep in `r04`, 2026-10-14). A rule declared inside a joined group
is admitted on the same account; the capture checks one statically (`y2`), not at runtime. A read
in a repeatable frame enclosing a joined group is unmeasured beside a join, as are
current-repetition and custom leaves. The Kernel refuses a join inside an indexed group as a whole
(`MVK_MULTIPLE_INDEX_FIELDS`, joined-carrier-limits rows `e01`–`e05`), which this gate refuses
without a class; `RepetitionNotUnique` beside a join takes its class from the reader's whole-rule
gate first (`d06`). -/
def CheckedParallelFieldPair.ordinaryAdmitted (pair : CheckedParallelFieldPair model)
    (leaf : ValidationConditionLeaf model) : Bool :=
  let placed := pair.ordinaryPlaced leaf
  let measured := match leaf with
    | .repetitionNotUnique .. | .guardedRootCurrentRepetition ..
    | .guardedRepeatableCurrentRepetition .. | .customCondition _ | .customFieldValidity _
    | .indexedCustomFieldValidity _ => false
    | _ => true
  measured && placed && (pair.ordinaryBinding? leaf).isSome

/-- Whether a scope read inside a joined group is one the joined row binds: from the group's own
level down to its anchor's, so the error side's levels below the join and none of the partner's, and
an error group's own level, which the row binds at its first row. -/
def CheckedParallelFieldPair.sideBinds (pair : CheckedParallelFieldPair model)
    (side : RepeatableGroupDecl × FlatFieldDecl) (scope : List RepeatableLevel) : Bool :=
  let (group, anchor) := side
  let pinned := if anchor.id == pair.errorField then pair.pinnedLevel?.toList else []
  (model.repeatableScopeForGroupPath group.path).isPrefixOf scope &&
    scope.isPrefixOf (anchor.repeatableScope ++ pinned)

def CheckedParallelFieldPair.admitsOperand (pair : CheckedParallelFieldPair model)
    (operand : ParallelFieldOperand) : Bool :=
  let declaration := pair.declaration operand
  let scope := match pair.groups.outerScopePlan with
    | .common common => common
    | .framed _ common frame => common ++ frame
  (model.lookupUniqueId declaration.id).toOption == some declaration &&
    (pair.anchoredSides.any (fun side => side.1.path.isPrefixOf declaration.groupPath &&
        pair.sideBinds side declaration.repeatableScope) ||
     declaration.repeatableScope.isPrefixOf scope)

namespace ParallelNumericAtomOf

/-- The aggregate's resolved Number list, or none when any operand is not a Number field. -/
def aggregateFields? (pair : CheckedParallelFieldPair model) (operands : List ParallelFieldOperand) :
    Option ResolvedNumericAggregateFields :=
  match operands.mapM fun operand => (pair.declaration operand).toNumberField? with
  | some (first :: rest) => some { first, rest }
  | _ => none

/-- The operands' stored String or Enumeration projections, or none when any operand has none. -/
def tokenOperands? (pair : CheckedParallelFieldPair model) (operands : List ParallelFieldOperand) :
    Option (List FlatTextFieldOperand) :=
  operands.mapM fun operand => ((pair.declaration operand).toTokenFieldComparison? .stored)

/-- Two or more distinct String or Enumeration fields, the operand list a distinct count and a
uniqueness test take over a joined pair (joined-carrier-limits capture, rows `d01b`, `d03` and `d04`,
2026-10-14). -/
def tokenList (pair : CheckedParallelFieldPair model) (operands : List ParallelFieldOperand) : Bool :=
  (tokenOperands? pair operands).isSome && 1 < operands.length &&
    (operands.map (pair.declaration · |>.id)).Nodup

/-- A distinct count over a token list. -/
def tokenDistinct (pair : CheckedParallelFieldPair model) :
    NumericAggregateOp → List ParallelFieldOperand → Bool
  | .distinctCount, operands => tokenList pair operands
  | _, _ => false

/-- The temporal gates are the ordinary ones; the stored-component decoder is the model's own, so the atom carries none. -/
def admitted (pair : CheckedParallelFieldPair model) : ParallelNumericAtom model → Bool
  | .field operand => (pair.declaration operand).toNumberField?.isSome
  | .temporalPart operand part =>
      match (pair.declaration operand).toTemporalField? with
      | some source => model.admitsTemporalNumericPart source part (model.temporalNumericPartialFormat source.id)
      | none => false
  | .aggregate op operands => tokenDistinct pair op operands || (aggregateFields? pair operands).any fun source =>
      source.hasMultipleFields && source.hasUniqueFields
  | .filledCount operands => !operands.isEmpty && (operands.map (pair.declaration · |>.id)).Nodup
  | .ordinary leaf => leaf.orderedAtom?.isSome && pair.ordinaryAdmitted leaf

def scaleSummary (pair : CheckedParallelFieldPair model) :
    ParallelNumericAtom model → NumericScaleSummary
  | .field operand =>
      match (pair.declaration operand).toNumberField? with
      | some number => number.info.staticSummary
      | none => { scale := .unknown, canExpandScale := false }
  | .temporalPart .. | .filledCount _ => .field 0
  | .aggregate op operands =>
      match aggregateFields? pair operands with
      | some source => op.scaleSummary source
      | none => if tokenDistinct pair op operands then .field 0 else { scale := .unknown, canExpandScale := false }
  | .ordinary leaf => (leaf.orderedAtom?.map (·.summary)).getD { scale := .unknown, canExpandScale := false }

/-- An absent joined observation is call-local unavailability without an invented formal cause; a present one enters the ordinary validation fold, so empty and invalid operands stay UNKNOWN or substituted rather than poisoning. -/
def resolveValidation (pair : CheckedParallelFieldPair model)
    (read : ParallelFieldOperand → Except ParallelPresenceRuleEvaluationError (Option CellObservation))
    (readOrdinary : ValidationConditionLeaf model →
      Except ParallelPresenceRuleEvaluationError (Except NumericValidationUnavailable NumericArithmeticOutcome)) :
    ParallelNumericAtom model →
      Except ParallelPresenceRuleEvaluationError (Except NumericValidationUnavailable NumericArithmeticOutcome)
  | .field operand => do
      let some number := (pair.declaration operand).toNumberField? | throw .unsupportedCondition
      pure (((← read operand).map fun cell =>
        (cell.asDirectNumericComparisonOperand number.info).toValidationArithmetic).getD
          (.error NumericValidationUnavailable.silentlyUnavailable))
  | .temporalPart operand part => do
      let some source := (pair.declaration operand).toTemporalField? | throw .unsupportedCondition
      pure (((← read operand).map fun cell =>
        (cell.asStoredTemporalNumericOperand source part
          (model.temporalNumericPartialFormat source.id)).toValidationArithmetic).getD
            (.error NumericValidationUnavailable.silentlyUnavailable))
  | .aggregate op operands => do
      let some source := aggregateFields? pair operands | do
        -- A token distinct count folds the ordinary value-list cells of the joined observations.
        let some tokens := tokenOperands? pair operands | throw .unsupportedCondition
        let observed ← operands.mapM read
        let some cells := observed.mapM id | return .error NumericValidationUnavailable.silentlyUnavailable
        let side : ResolvedValueListSide .token := {
          cells := (tokens.zip cells).map fun (token, cell) => token.observedValueListCell cell
          hasUninstantiatedTail := false, hasHaving := false }
        pure (evalDistinctCountAggregate side).toValidationArithmetic
      let observed ← operands.mapM fun operand => do
        pure ((pair.declaration operand).id, ← read operand)
      match observed.mapM fun (id, cell) => cell.map (id, ·) with
      | none => pure (.error NumericValidationUnavailable.silentlyUnavailable)
      | some cells => pure (source.evaluate op
          (fun id => (cells.lookup id).getD (.unknown .malformed))).toValidationArithmetic
  | .filledCount operands => do
      let some cells := (← operands.mapM read).mapM id
        | return .error NumericValidationUnavailable.silentlyUnavailable
      pure (match (numberOfFilledFields cells).availableWithFillability? operands.length with
        | some (count, fillability) => (NumericOperand.value count fillability).toValidationArithmetic
        | none => .error NumericValidationUnavailable.silentlyUnavailable)
  | .ordinary leaf => readOrdinary leaf

end ParallelNumericAtomOf

/-- Every model field a flat leaf reads is one of `reads`'. -/
def CheckedParallelFieldPair.flatReadsListed (pair : CheckedParallelFieldPair model) (condition : FlatConditionLeaf)
    (reads : List ParallelFieldOperand) : Bool :=
  model.fields.all fun declaration =>
    !condition.referencesField declaration.id || reads.any (pair.declaration · == declaration)

/-- `flatReadsListed` over the fields the leaf names, read from the model's tables: a parallel rule tested every
model field per flat leaf (scaling guard, 2026-11-29). -/
def CheckedParallelFieldPair.flatReadsListedFast (pair : CheckedParallelFieldPair model)
    (condition : FlatConditionLeaf) (reads : List ParallelFieldOperand) : Bool :=
  (model.fieldsAmong condition.referencedFields).all fun declaration => reads.any (pair.declaration · == declaration)

@[csimp] theorem CheckedParallelFieldPair.flatReadsListed_eq_fast :
    @CheckedParallelFieldPair.flatReadsListed = @CheckedParallelFieldPair.flatReadsListedFast := by
  funext model pair condition reads
  simp only [flatReadsListed, flatReadsListedFast, FlatModel.fieldsAmong_eq, List.all_filter,
    FlatConditionLeaf.referencesField_eq]

namespace ParallelFieldLeaf

/-- The one-atom leaves of a comparison's ordinary atoms. -/
def atomLeaves : ParallelFieldLeaf model → List (ValidationConditionLeaf model)
  | .comparison value => (value.left.atoms ++ value.right.atoms).filterMap fun
      | .ordinary leaf => some leaf
      | _ => none
  | _ => []

def fields : ParallelFieldLeaf model → List ParallelFieldOperand
  | .groupPresence _ _ => []
  | .presence field _ => [field]
  | .numeric _ lhs rhs => [lhs, rhs]
  | .fill _ operands => operands
  | .comparison value => (value.left.atoms ++ value.right.atoms).flatMap (·.operands)
  | .customCondition _ => []
  | .valuesNotUnique operands => operands
  | .flat _ reads => reads
  | .ordinary _ => []

def uses (pair : CheckedParallelFieldPair model) (group : RepeatableGroupDecl)
    (leaf : ParallelFieldLeaf model) : Bool :=
  match leaf with
  | .groupPresence _ reference => group.path.isPrefixOf reference.path
  -- A side-bound ordinary leaf reads that side's joined row; a common-bound one reads none.
  | .ordinary condition => pair.ordinaryBinding? condition == some (.side group.path)
  | _ => leaf.fields.any (fun field => group.path.isPrefixOf (pair.declaration field).groupPath) ||
      leaf.atomLeaves.any (pair.ordinaryBinding? · == some (.side group.path))

/-- The leaves a rule reporting on a group admits beside a join: every leaf but a custom condition.
The [nested-join checkpoint](../../docs/sources/key-join-and-parallel-probes.md#src-group-target-nested-join)
measures group and field presence (`t8`), the
[blank-root checkpoint](../../docs/sources/model-structure-and-declaration-probes.md#src-blank-root-dispatch-k06)
a field-fill list across the join (`q5`) and the
[joined group-target checkpoint](../../docs/sources/key-join-and-parallel-probes.md#src-k22-joined-group-target-leaves)
uniqueness over the pair, over a starred group and over the error side's own fields (`g1`, `g3`,
`g6`), each firing as its field twin does; the value leaves reuse them unmeasured. A custom condition
is admitted and fails when reached, as on an ordinary group target (`g4`, `g5`). -/
def supportsGroupTarget : ParallelFieldLeaf model → Bool
  | .groupPresence .. | .presence .. | .numeric .. | .comparison _ | .flat .. | .fill ..
  | .valuesNotUnique _ | .ordinary _ | .customCondition _ => true

/-- Every payload is model-owned and addressable from the join or frame; comparisons reuse the shared authoring and scale gates. -/
def admitted (pair : CheckedParallelFieldPair model) (suppress : Bool)
    (leaf : ParallelFieldLeaf model) : Bool :=
  (pair.errorGroup.isNone || leaf.supportsGroupTarget) &&
  leaf.fields.all (CheckedParallelFieldPair.admitsOperand pair) && match leaf with
  | .numeric op lhs rhs =>
      match (pair.declaration lhs).toNumberField?, (pair.declaration rhs).toNumberField? with
      | some a, some b => (NumericValidationOp.ordinary op).acceptsScalesWithSuppression suppress
          a.info.staticSummary b.info.staticSummary
      | _, _ => false
  | .groupPresence _ reference =>
      let scope := model.repeatableScopeForGroupPath reference.path
      model.hasGroupPath reference.path && reference.boundRepeatableScope == scope &&
        (pair.anchoredSides.any (fun side => side.1.path.isPrefixOf reference.path && pair.sideBinds side scope) ||
         -- A group outside every joined one whose repeatable levels the common outer row binds reads at that
         -- row as its fields do: `AllGroupsFilled(Demand, Supply, Misc)` is admitted and holds at each joined
         -- row where the nonrepeatable `Misc` is filled
         -- ([partner-control checkpoint](../../docs/sources/key-join-and-parallel-probes.md#src-partner-controls),
         -- `GroupsMisc`); a group in another branch is unmeasured.
         (!pair.inJoined reference.path && scope.isPrefixOf (match pair.groups.outerScopePlan with
           | .common common | .framed _ common _ => common)) ||
         -- An error group's own presence reads each of its rows inside the joined row (`t8`).
         pair.errorGroup == some reference.path)
  | .presence _ _ => true
  | .fill _ operands => (operands.map (pair.declaration · |>.id)).eraseDups.length == operands.length
  | .comparison value =>
      { value with suppressExactScaleWarning := suppress }.admittedWith
        (·.admitted pair) (·.scaleSummary pair)
  | .customCondition _ => true
  | .valuesNotUnique operands => ParallelNumericAtomOf.tokenList pair operands
  | .flat condition reads => pair.flatReadsListed condition reads
  | .ordinary leaf => pair.ordinaryAdmitted leaf

/-- Direct fields and operation-list wrappers retain the ordinary literal-sensitive guard;
composite arithmetic has its own parse-tree branch (spec/07 §2). A field list is an entity list in the
ordinary guard: it rejects mixed references like a wrapper, and a distinct count keeps the ordinary
positive-threshold rule. An ordinary atom participates as `atomParticipates` says, as one entity:
`Length(V) > Length(W)` over both joined rows is admitted as the other comparisons without a number
constant are ([checkpoint](../../docs/sources/fc3c-index-key-probes.md#src-fc3c-join-other-leaves), `JLLen`). -/
private def numericGuard (participates : ParallelFieldOperand → Bool)
    (atomParticipates : ValidationConditionLeaf model → Bool)
    (value : NumericComparisonOf (ParallelNumericAtom model)) : IterationGuardStatus :=
  let rec sensitive : AuthoredNumericExpr (ParallelNumericAtom model) → Option Bool
    | .group body => sensitive body
    | .atom (.aggregate ..) | .atom (.filledCount _) => some true
    -- An ordinary atom is one entity, so it never mixes references.
    | .atom _ => some false
    | .abs _ | .round _ _ _ | .extremum _ _ _ | .extremumCall _ _ => some true
    | _ => none
  let rec count : AuthoredNumericExpr (ParallelNumericAtom model) → Bool
    | .group body => count body
    | .atom (.aggregate .distinctCount _) | .atom (.filledCount _) => true
    | _ => false
  let operandBits := fun (expression : AuthoredNumericExpr (ParallelNumericAtom model)) =>
    expression.atoms.flatMap fun
      | .ordinary leaf => [atomParticipates leaf]
      | atom => atom.operands.map participates
  let classify expression constant (entityOnLeft : Bool) := do
    let rejectMixed ← sensitive expression
    let .literal literal := constant | none
    let bits := operandBits expression
    if !bits.any id then return IterationGuardStatus.noReference
    if rejectMixed && !bits.all id then return .unguarded
    let some converted := literal.javaRoundedInt32? | return .unclassified
    -- The ordinary carrier's positive-threshold rule: `> 1` guards, `< 2` does not, for a distinct
    -- count (joined-carrier-limits capture, rows `d01b` and `d02b`, 2026-10-14) and a filled count
    -- (joined filled-count checkpoint, `admission`).
    if count expression then
      return if 0 < converted && ValidationCondition.positiveCountThresholdIsUnguarded entityOnLeft value.op then .unguarded
        else .guarded
    pure (value.op.literalIterationGuard converted bits rejectMixed)
  match classify value.left value.right true with
  | some result => result
  | none => match classify value.right value.left false with
    | some result => result
    | none =>
        if (operandBits value.left ++ operandBits value.right).any id then .guarded
        else .noReference

/-- Presence quantifiers share one participation rule for ordinary and parallel iteration.
The two mixed-sensitive operators require every operand to iterate (spec/07 §2; IterationNotValidVisitor). -/
private def fillGuard (participates : ParallelFieldOperand → Bool)
    (op : FieldFillQuantifier) (operands : List ParallelFieldOperand) : IterationGuardStatus :=
  if !operands.any participates then .noReference else
    match op with
    | .noFieldFilled | .notAllFieldsFilled | .notExactlyOneFieldFilled => .unguarded
    | .atLeastOneFieldFilled | .fieldsNotCollectivelyFilled =>
        if operands.all participates then .guarded else .unguarded
    | .allFieldsFilled | .moreThanOneFieldFilled => .guarded

/-- For direct fields on the joined pair, the parallel guard follows the source operator's iteration test, not its runtime empty verdict (Kernel `IterationNotValidVisitor`). -/
def guards (pair : CheckedParallelFieldPair model) : ParallelFieldLeaf model → Bool
  | leaf@(.groupPresence .filled _) | leaf@(.presence _ .filled) | leaf@(.numeric _ _ _) =>
      pair.groups.joinedGroups.any (leaf.uses pair ·)
  | .groupPresence .notFilled _ => false
  -- An ordinary atom reads a joined row exactly when `uses` counts it for that side.
  | .comparison value => decide (numericGuard (fun field =>
      pair.inJoined (pair.declaration field).groupPath)
      (fun leaf => match pair.ordinaryBinding? leaf with | some (.side _) => true | _ => false) value = .guarded)
  | .presence _ .notFilled => false
  | .fill op operands => decide (fillGuard (fun field =>
      pair.inJoined (pair.declaration field).groupPath) op operands = .guarded)
  | .customCondition _ | .ordinary _ | .valuesNotUnique _ => false
  | .flat condition reads => decide (condition.iterationGuard (fun field =>
      reads.any fun operand => (pair.declaration operand).id == field &&
        pair.inJoined (pair.declaration operand).groupPath) = .guarded)

/-- A one-sided frame has ordinary iteration levels in addition to the parallel key level. Direct pair leaves specialize the existing iteration guard table at each such level. -/
def guardAt (pair : CheckedParallelFieldPair model) (level : RepeatableLevel)
    (value : ParallelFieldLeaf model) : IterationGuardStatus :=
  match value with
  | .comparison value => numericGuard (fun field => (pair.declaration field).repeatableScope.contains level)
      (fun leaf => match ValidationCondition.ordinaryIterationScope (.leaf leaf) with
        | .ok (some scope) => scope.contains level
        | _ => false) value
  | .groupPresence op reference =>
      if !reference.boundRepeatableScope.contains level then .noReference
      else if op.canFireOnEmpty then .unguarded else .guarded
  | .fill op operands => fillGuard
      (fun field => (pair.declaration field).repeatableScope.contains level) op operands
  | .presence field op =>
      if !(pair.declaration field).repeatableScope.contains level then .noReference
      else match op with | .filled => .guarded | .notFilled => .unguarded
  | .numeric _ lhs rhs =>
      if (pair.declaration lhs).repeatableScope.contains level ||
          (pair.declaration rhs).repeatableScope.contains level then .guarded else .noReference
  | .customCondition _ | .ordinary _ => .noReference
  | .valuesNotUnique operands =>
      if operands.any (fun operand => (pair.declaration operand).repeatableScope.contains level) then .unclassified
      else .noReference
  | .flat condition reads => condition.iterationGuard fun field =>
      reads.any fun operand => (pair.declaration operand).id == field &&
        (pair.declaration operand).repeatableScope.contains level

/-- Joined group reads preserve index unavailability before deriving physical group content; ancestors use the same outer coordinates without acquiring a join-level reference. -/
private def groupState (pair : CheckedParallelFieldPair model) (row : ResolvedParallelIndexRow)
    (preliminary : CheckedIndexPreliminary model) (reference : ResolvedGroupReference) :
    Except ParallelPresenceRuleEvaluationError GroupPresenceState := do
  let side := row.sideFor? reference.path
  let environment := match side with
    | some selected => selected.environment
    | none => row.sides.findSome? ResolvedParallelIndexSide.environment
  match environment with
  | some environment =>
      -- A keyed error group's own level holds the Kernel's placeholder, which no row's content fills.
      if pair.errorGroup == some reference.path && pair.placeholderLevel?.isSome then
        return { content := false, erroneous := false, relevance := .fullyRelevant }
      let released := if pair.errorGroup == some reference.path then pair.pinnedLevel?.toList else []
      preliminary.groupPresenceState reference.path environment .fullyRelevant false released
        |>.mapError .group
  | none =>
      pure {
        content := false
        erroneous := false
        relevance := if side.any fun (selected : ResolvedParallelIndexSide) => selected.unavailableKey.isSome then .noneRelevant else .fullyRelevant }

/-- The checked cell whose validation observation is exactly `observation`, for a flat leaf that
reads cells. An empty observation has no placement, since a joined read cannot tell absent from
present-empty and the flat consumers treat both alike. -/
private def _root_.A12Kernel.CellObservation.asCheckedCell : CellObservation → CheckedCell
  | .empty => { rawPresent := false, parsed := none, findings := [] }
  | .value value => { rawPresent := true, parsed := some value, findings := [] }
  | .unknown cause | .poison cause => { rawPresent := true, parsed := none, findings := [cause] }

/-- Full and partial calls share scalar consumers; absent observations mean call-local unavailability without an invented formal cause. The callback is consulted only for a custom leaf the fold reaches, and its truth is VALUE-typed; the default resolves nothing, so a reached name reports a missing registration. -/
def evalWith (pair : CheckedParallelFieldPair model)
    (read : ParallelFieldOperand → Except ParallelPresenceRuleEvaluationError (Option CellObservation))
    (readGroup : ResolvedGroupReference → Except ParallelPresenceRuleEvaluationError GroupPresenceState)
    (readOrdinary : ValidationConditionLeaf model → Except ParallelPresenceRuleEvaluationError Verdict)
    (readAtom : ValidationConditionLeaf model →
      Except ParallelPresenceRuleEvaluationError (Except NumericValidationUnavailable NumericArithmeticOutcome))
    (leaf : ParallelFieldLeaf model)
    (custom : String → Except CustomConditionLookupError Bool := fun name => .error (.missingRegistration name))
    (world : Option World := none) :
    Except ParallelPresenceRuleEvaluationError Verdict :=
  match leaf with
  | .groupPresence op reference => do
      pure (op.eval (← readGroup reference))
  | .presence side op => do
      pure ((← read side).map op.eval |>.getD .unknown)
  | .numeric op lhs rhs => do
      let some a := (pair.declaration lhs).toNumberField? | throw .unsupportedCondition
      let some b := (pair.declaration rhs).toNumberField? | throw .unsupportedCondition
      let leftValue ← read lhs
      let rightValue ← read rhs
      match leftValue, rightValue with
      | some left, some right =>
          pure (op.eval (left.asDirectNumericComparisonOperand a.info)
            (right.asDirectNumericComparisonOperand b.info))
      | _, _ => pure .unknown
  | .comparison value => do
      let left ← value.left.mapM (·.resolveValidation pair read readAtom)
      let right ← value.right.mapM (·.resolveValidation pair read readAtom)
      pure ({ value with left, right }.evalWith id)
  | .fill op operands => do
      let unknown : ValidationFillTally := { filled := 0, empty := 0, unknown := 1, uninstantiated := 0 }
      let tally ← operands.foldlM (init := { filled := 0, empty := 0, unknown := 0, uninstantiated := 0 })
        fun tally operand => do pure (tally.combine ((← read operand).map (·.asValidationFillTally) |>.getD unknown))
      pure (op.evalValidation tally).asConservativeVerdict
  | .customCondition name => do
      pure (customConditionVerdict (← (custom name.value).mapError .customCondition))
  | .valuesNotUnique operands => do
      let some tokens := ParallelNumericAtomOf.tokenOperands? pair operands | throw .unsupportedCondition
      let some cells := (← operands.mapM read).mapM id | return .unknown
      pure (evalValuesNotUniqueVerdict ((tokens.zip cells).map fun (token, cell) =>
        (token.observedValueListCell cell, false)))
  | .flat condition reads => do
      -- Each read is one joined observation, so the leaf's ordinary semantics see an unmatched
      -- partner as empty, the same observation a presence leaf sees (parallel-flat-leaves capture, 2026-10-14).
      let observed ← reads.mapM fun operand => do pure ((pair.declaration operand).id, ← read operand)
      if observed.any (·.2.isNone) then return .unknown
      let context : FlatContext := {
        read := fun field => match observed.find? (·.1 == field) with
          | some (_, some observation) => observation.asCheckedCell
          | _ => malformedCheckedCell
        world }
      pure (condition.evalSelected context)
  | .ordinary leaf => readOrdinary leaf

/-- The environment an ordinary leaf reads at one joined row: the common outer one, or its bound
side's row, a key-only row for an unmatched side. The flag marks that key-only row. -/
def ordinaryEnvironment? (pair : CheckedParallelFieldPair model) (document : CheckedDocument model)
    (row : ResolvedParallelIndexRow) (outer : Env) (leaf : ValidationConditionLeaf model) :
    Option (Env × Bool) :=
  match pair.ordinaryBinding? leaf with
  | some .common | none => some (outer, false)
  | some (.side group) =>
      match row.sideFor? group with
      | none => some (outer, false)
      | some joined => match joined.environment with
        | some environment => some (environment, false)
        | none => (document.keyOnlyEnvironment? outer joined.group).map (·, true)

/-- Evaluate one ordinary leaf in a partial view. A reached temporal fault has no parallel
runtime-failure route; it fails the call, as in full validation. -/
def evalPartialOrdinary (view : CheckedPartialPreliminary model) (environment : Env)
    (world : Option World) (leaf : ValidationConditionLeaf model) :
    Except ParallelPresenceRuleEvaluationError Verdict :=
  match ValidationCondition.evalPartialAddressedResult (.leaf leaf) view
      (view.addressedValidationContext environment world) environment none with
  | .ok verdict => pure verdict
  | .error (.inl (.conditionAddressing error)) => throw (.addressing error)
  | .error (.inl _) => throw .unsupportedCondition
  | .error (.inr _) => throw (.addressing .temporalUnavailable)

/-- Missing and invalid joined sides enter the same scalar observation consumers as physical reads. -/
def eval (pair : CheckedParallelFieldPair model) (row : ResolvedParallelIndexRow)
    (preliminary : CheckedIndexPreliminary model) (outer : Env)
    (custom : String → Except CustomConditionLookupError Bool) (world : Option World := none)
    (fullView : FullScopePartialView preliminary.base := .of preliminary.base)
    (selected : SelectedIndexPreliminaries preliminary.base := .direct preliminary.base) : ParallelFieldLeaf model →
    Except ParallelPresenceRuleEvaluationError Verdict :=
  fun leaf => evalWith pair
    (fun field => do
      let declaration := pair.declaration field
      if (row.sideFor? declaration.groupPath).isSome then
        (row.readValidation preliminary declaration.id).map some |>.mapError .join
      else
        let path ← outer.pathForScope declaration.repeatableScope
          |>.mapError (fun error => .join (.environment error))
        let cell ← preliminary.readAuthoredValidation { field := declaration.id, path }
          |>.mapError (fun error => .join (.document error))
        pure (some (observeCell .validation cell)))
    (groupState pair row preliminary)
    -- The full evaluator reads only instantiated rows; a key-only row is read through the
    -- full-relevance partial view, which reads an absent declared slot as empty.
    (fun leaf => match ordinaryEnvironment? pair preliminary.base row outer leaf with
      | none => pure .unknown
      | some (environment, true) => do
          let view ← fullView.get.get |>.mapError .preliminary
          evalPartialOrdinary view environment world leaf
      | some (environment, false) => ValidationCondition.evalAddressed (.leaf leaf) (addressedAt environment)
        |>.mapError .addressing)
    -- An ordinary comparison atom resolves at its leaf's binding, as that leaf would evaluate.
    (fun carrier => do
      let some atom := carrier.orderedAtom? | throw .unsupportedCondition
      match ordinaryEnvironment? pair preliminary.base row outer carrier with
      | none => pure (.error .silentlyUnavailable)
      | some (environment, true) => do
          let view ← fullView.get.get |>.mapError .preliminary
          (atom.resolveAddressed (view.addressedValidationContext environment world)).mapError .addressing
      | some (environment, false) => (atom.resolveAddressed (addressedAt environment)).mapError .addressing)
    leaf custom world
where
  addressedAt (environment : Env) : AddressedValidationEvaluationContext model := {
    scalar := { fields := { preliminary.base.flatContext with world }, groups := GroupPresenceContext.unavailable }
    outer := environment, input := .checked preliminary.base selected }

end ParallelFieldLeaf

namespace ParallelFieldCondition

/-- A conjunction needs a guarding member; every disjunction branch needs one (`IterationNotValidVisitor.visit(ICompositeCondition)`). -/
def guarded (pair : CheckedParallelFieldPair model) (condition : ParallelFieldCondition model) : Bool :=
  condition.iterationGuarded (ParallelFieldLeaf.guards pair)

/-- Common outer coordinates are caller-bound; each extra frame level needs a guard from its own side. -/
def framesGuarded (pair : CheckedParallelFieldPair model) (condition : ParallelFieldCondition model) : Bool :=
  match pair.groups.outerScopePlan with
  | .common _ => true
  | .framed _ common frame => frame.all fun level =>
      common.contains level || decide
        (condition.iterationGuardStatus (ParallelFieldLeaf.guardAt pair level) = .guarded)

/-- The error field's levels below its joined group are ordinary levels inside each joined row, each
judged by the guard table as a frame level is: `AtLeastOneFieldFilled` over a nested field and the
partner's draws the negative-iteration class
([capture](../../docs/sources/model-structure-and-declaration-probes.md#src-iteration-guard-k04) row `a11`). -/
def innerGuarded (pair : CheckedParallelFieldPair model) (condition : ParallelFieldCondition model) : Bool :=
  pair.innerScope.all fun level =>
    decide (condition.iterationGuardStatus (ParallelFieldLeaf.guardAt pair level) = .guarded)

/-- Whether the outermost inner level the guard table leaves unguarded draws the negative-iteration
class, as an unguarded level does in the ordinary table (`iterationLegalityForLevels`). A level
without a reference or with an unclassified one, which an ordinary rule accepts, is refused without a
class instead: no capture measures one below a joined side. -/
def innerUnguarded (pair : CheckedParallelFieldPair model) (condition : ParallelFieldCondition model) : Bool :=
  let status := fun level => condition.iterationGuardStatus (ParallelFieldLeaf.guardAt pair level)
  (pair.innerScope.find? (status · != .guarded)).any (status · == .unguarded)

/-- Whether an error group's own level is not left unguarded. The ordinary carrier judges that level
by the guard table although it does not iterate it, and refuses a negative presence of the group
there ([K04 checkpoint](../../docs/sources/model-structure-and-declaration-probes.md#src-iteration-guard-k04)
rows `g01`, `g03`; `group-level` row `t2` is admitted). -/
def pinnedGuarded (pair : CheckedParallelFieldPair model) (condition : ParallelFieldCondition model) : Bool :=
  pair.pinnedLevel?.all fun level =>
    condition.iterationGuardStatus (ParallelFieldLeaf.guardAt pair level) != .unguarded

def admitted (pair : CheckedParallelFieldPair model) (suppress : Bool)
    (condition : ParallelFieldCondition model) : Bool :=
  condition.allLeaves (ParallelFieldLeaf.admitted pair suppress) &&
    pair.groups.joinedGroups.all (fun group => condition.anyLeaf (ParallelFieldLeaf.uses pair group)) &&
    condition.guarded pair &&
    framesGuarded pair condition && innerGuarded pair condition && pinnedGuarded pair condition

/-- Authored references alone satisfy the error-target gate; topology anchor declarations are not implicit condition references. -/
def references (pair : CheckedParallelFieldPair model) : ParallelFieldCondition model → List ConditionReference
  | .leaf (.groupPresence _ reference) => [{
      isGroup := true, isRootGroup := reference.path.length == 1,
      ancestorOrEqual := reference.path.isPrefixOf (pair.errorGroup.getD pair.errorDeclaration.groupPath) }]
  | .leaf (.ordinary leaf) => ordinaryReferences leaf
  | .leaf leaf => leaf.fields.map (fun field =>
      { sameEntity := pair.errorGroup.isNone && (pair.declaration field).id == pair.errorField }) ++
        leaf.atomLeaves.flatMap ordinaryReferences
  | .and left right | .or left right => references pair left ++ references pair right
where
  ordinaryReferences (leaf : ValidationConditionLeaf model) : List ConditionReference :=
    leaf.readDeclarations.map fun declaration =>
      { sameEntity := pair.errorGroup.isNone && declaration.id == pair.errorField }

/-- Whether a reference naming the error entity iterates the error side's joined level, and so
takes part in the parallel iteration. A joined-row read takes part, and so does a group reference
containing the error field at or below the error side's joined group, but not one above it
([capture](../../docs/sources/model-structure-and-declaration-probes.md#src-iteration-binding-k04)
rows `v12`, `v13`); an ordinary leaf answers by its own references, `none` where its carrier leaves
them unresolved. -/
def errorSideIterated? (pair : CheckedParallelFieldPair model) :
    ParallelFieldCondition model → Option Bool
  | .leaf (.groupPresence _ reference) =>
      let joined := if pair.errorField == pair.leftDeclaration.id then pair.groups.leftGroup.path
        else pair.groups.rightGroup.path
      let errorGroup := pair.errorGroup.getD pair.errorDeclaration.groupPath
      some (joined.isPrefixOf reference.path && reference.path.isPrefixOf errorGroup)
  | .leaf (.ordinary leaf) => ordinary leaf
  | .leaf leaf => anyReference (some (pair.errorGroup.isNone &&
      leaf.fields.any fun field => (pair.declaration field).id == pair.errorField) ::
      leaf.atomLeaves.map ordinary)
  | .and left right | .or left right =>
      anyReference [errorSideIterated? pair left, errorSideIterated? pair right]
where
  ordinary (leaf : ValidationConditionLeaf model) : Option Bool :=
    match (model.repeatableScopeForGroupPath (if pair.errorField == pair.leftDeclaration.id
        then pair.groups.leftGroup.path else pair.groups.rightGroup.path)).getLast? with
    | some level => ValidationCondition.errorReferenceAt? (.leaf leaf) pair.errorField level
    | none => none
  anyReference (answers : List (Option Bool)) : Option Bool :=
    if answers.any (· == some true) then some true
    else if answers.any (·.isNone) then none
    else some false

/-- The reference gate, then the parallel iteration's binding of the error field: with no
reference of the error entity in the parallel iteration, the Kernel draws the error-field iteration
class ahead of the guard (`IterationChecker.checkIteration4NotOnlyVRefs`;
[capture](../../docs/sources/model-structure-and-declaration-probes.md#src-iteration-binding-k04)
rows `a09`, `d3`, `b1`–`b3`, `w1` refuse; `d4` and `b4` are admitted). -/
def errorTargetRefusal (pair : CheckedParallelFieldPair model) (condition : ParallelFieldCondition model) :
    Option KernelStaticDiagnostic :=
  (conditionSideRefusal {
    declaration := .declared true, references := condition.references pair,
    iteration := {
      parallelIteration := true
      indexFieldLevel := (if pair.errorField == pair.leftDeclaration.id then pair.groups.leftGroup.path
        else pair.groups.rightGroup.path).length - 1 } }).orElse fun _ =>
    if errorSideIterated? pair condition == some false then some .errorFieldIterationInvalid else none

end ParallelFieldCondition

structure CheckedParallelFieldRule (model : FlatModel) where
  private mk ::
  pair : CheckedParallelFieldPair model
  condition : ParallelFieldCondition model
  suppressExactScaleWarning : Bool
  errorTargetAllowed : condition.errorTargetRefusal pair = none
  admitted : condition.admitted pair suppressExactScaleWarning = true

/-- Public construction retains the pair's topology certificate and checks the entire condition before any read. -/
def checkParallelFieldRule (model : FlatModel) [FlatModel.Validity model]
    (leftField rightField errorField : FieldId) (condition : ParallelFieldCondition model)
    (errorCode : String) (severity : ValidationSeverity) (messagePlan : MessageRenderPlan)
    (suppressExactScaleWarning : Bool := false) (errorGroup : Option GroupPath := none)
    (partners : List RepeatableGroupDecl := []) :
    Except ParallelPresenceRuleAssemblyError (CheckedParallelFieldRule model) := do
  let pair ← checkParallelFieldPair model leftField rightField errorField errorCode severity messagePlan errorGroup
    partners
  if hTarget : condition.errorTargetRefusal pair = none then
    if h : condition.admitted pair suppressExactScaleWarning = true then
      pure { pair, condition, suppressExactScaleWarning, errorTargetAllowed := hTarget, admitted := h }
    -- A tree whose leaves are admitted and reach every joined side but whose iteration is unguarded draws the
    -- Kernel's parallel-iteration class (`FieldNotFilled(L) And FieldNotFilled(M)`, a pair `Or` a custom
    -- leaf; `IterationNotValidVisitor`). Other incoherence keeps no class.
    else if condition.allLeaves (ParallelFieldLeaf.admitted pair suppressExactScaleWarning) &&
        pair.groups.joinedGroups.all (fun group => condition.anyLeaf (ParallelFieldLeaf.uses pair group)) then
      if !condition.guarded pair then throw (.static .parallelIterationInvalid)
      else if ParallelFieldCondition.framesGuarded pair condition &&
          (condition.innerUnguarded pair || !condition.pinnedGuarded pair) then
        throw (.static .negativeConditionInIteration)
      else throw .incoherentCondition
    else throw .incoherentCondition
  else
    match condition.errorTargetRefusal pair with
    -- Of the reference cascade only the reference class is measured for a group target (`t3`, `t5`);
    -- the ordinary group target refuses the others without a class.
    | some diagnostic =>
        if pair.errorGroup.isSome && diagnostic != .errorFieldNotReferenced then throw .incoherentCondition
        else throw (.static diagnostic)
    | none => throw .incoherentCondition

/-- The custom-condition callbacks of one joined row. Registry lookup runs when a reached leaf calls them, so an unregistered name is observable only on a row whose fold gets that far. -/
def CheckedParallelFieldPair.customConditions (pair : CheckedParallelFieldPair model)
    (registry : CustomValidationRegistry model) (document : CheckedDocument model)
    (relevance : CustomConditionRelevance ValidationRelevanceScope) (generatedFormalFailures : List CellAddr)
    (row : ResolvedParallelIndexRow) (outer : Env) : String → Except CustomConditionLookupError Bool :=
  if pair.errorGroup.isSome then fun _ => .error .groupErrorEntity else
  fun name => registry.evaluate name
    (CustomValidationInvocation.ofDocument document relevance (pair.customErrorPointer row outer)
      generatedFormalFailures)

/-- Whether a leaf enables the classification pass, as its ordinary counterpart does
(`ValidationConditionLeaf.requiresClassificationPass`). Of these, only the fill quantifier is measured
on this carrier: `P01` of the custom-condition call capture calls its callback twice. -/
def ParallelFieldLeaf.requiresClassificationPass : ParallelFieldLeaf model → Bool
  | .groupPresence op reference => !reference.isRoot || op == .notFilled
  | .presence _ op => op == .notFilled
  | .numeric .. | .comparison _ => true
  | .fill op _ => match op with
    | .allFieldsFilled | .moreThanOneFieldFilled => false
    | _ => true
  | .customCondition _ | .valuesNotUnique _ => false
  | .flat condition _ => (ValidationConditionLeaf.flat (model := model) condition).requiresClassificationPass
  | .ordinary leaf => leaf.requiresClassificationPass

/-- A tree holding a custom leaf reaches it as the generated rule does: a Boolean pass that ends an
`And` at a non-firing operand, then the classification pass only when the tree holds and enables it
(`ConditionTree.evalObservedM`). `P01`'s callback is called only at the joined row where its fill
quantifier fires, and `M04` stays silent where every key has both sides filled (rows `f-full` and
`r1-rows23` of the custom-condition call capture). Other trees keep the verdict fold and its UNKNOWN. -/
def ParallelFieldCondition.evalReached (condition : ParallelFieldCondition model)
    (evalLeaf : ParallelFieldLeaf model → Except ParallelPresenceRuleEvaluationError Verdict) :
    Except ParallelPresenceRuleEvaluationError Verdict :=
  if condition.anyLeaf (fun | .customCondition _ => true | _ => false) then
    condition.evalObservedM (condition.anyLeaf ParallelFieldLeaf.requiresClassificationPass) evalLeaf
  else condition.evalVerdictExcept evalLeaf

/-- The failure the rule's whole-rule handler catches: a reached custom condition no factory registers, or any reached on a group target (spec/11 §14). -/
def ParallelPresenceRuleEvaluationError.caughtByRule : ParallelPresenceRuleEvaluationError → Bool
  | .customCondition (.missingRegistration _) | .customCondition .groupErrorEntity => true
  | _ => false

/-- Run each outer row in order, ending after the first whose traversal a caught failure stopped.
A failure in a later outer row reports at that row's first joined row; the capture measures a single
outer row only. -/
def ParallelRuleRowOutcome.untilCaught
    (run : Env → Except ParallelPresenceRuleEvaluationError (List ParallelRuleRowOutcome)) :
    List Env → Except ParallelPresenceRuleEvaluationError (List ParallelRuleRowOutcome)
  | [] => pure []
  | outer :: remaining => do
      let outcomes ← run outer
      if outcomes.any (·.outcome.message?.any (·.origin == .runtimeFailure)) then pure outcomes
      else pure (outcomes ++ (← untilCaught run remaining))

/-- Execute the certified tree on the shared lexical join/frame traversal. Structural failures stay separate from semantic UNKNOWN. Full validation hands a custom callback the all-relevant marker and the base document's own findings. The traversal hands every row `preliminary` itself, so its rows read `fullView`. -/
def CheckedParallelFieldRule.evalFull (rule : CheckedParallelFieldRule model)
    (preliminary : CheckedIndexPreliminary model) (outer : Env := [])
    (messageCache : Option MessageIndexContext := none)
    (registry : CustomValidationRegistry model := {}) (world : Option World := none)
    (fullView : FullScopePartialView preliminary.base := .of preliminary.base)
    (selected : SelectedIndexPreliminaries preliminary.base := .of preliminary.base) :
    Except ParallelPresenceRuleEvaluationError (List ParallelRuleRowOutcome) :=
  rule.pair.evalWith rule.condition
    (fun outer row _ => rule.condition.evalReached
      (ParallelFieldLeaf.eval rule.pair row preliminary outer
        (rule.pair.customConditions registry preliminary.base .all [] row outer) world fullView selected))
    preliminary outer messageCache (caught := ParallelPresenceRuleEvaluationError.caughtByRule)

/-- Parallel unions are local to each in-capacity common outer row. An implicit outer row has no child index entries, hence no parallel evaluation to fabricate. -/
def CheckedParallelFieldRule.evalDocument (rule : CheckedParallelFieldRule model)
    (preliminary : CheckedIndexPreliminary model)
    (messageCache : Option MessageIndexContext := none)
    (registry : CustomValidationRegistry model := {}) (world : Option World := none)
    (fullView : FullScopePartialView preliminary.base := .of preliminary.base)
    (selected : SelectedIndexPreliminaries preliminary.base := .of preliminary.base) :
    Except ParallelPresenceRuleEvaluationError (List ParallelRuleRowOutcome) := do
  let scope := match rule.pair.groups.outerScopePlan with
    | .common shared | .framed _ shared _ => shared
  let environments ← if scope.isEmpty then pure [[]]
    else preliminary.base.inCapacityRowEnvironments scope |>.mapError .rows
  ParallelRuleRowOutcome.untilCaught
    (fun outer => rule.evalFull preliminary outer messageCache registry world fullView selected)
    environments

end A12Kernel
