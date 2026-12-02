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

/-! # The numeric atoms of a parallel field pair and the operand gates they share

A comparison beside a keyed join compares atoms over the joined row: a field, a temporal component, an
aggregate or count over fields of the row, or an ordinary atom at its own binding. This module owns those
atoms, the pair's operand declarations and the placement gates every pair leaf applies to them; the leaves
and their evaluation stay in `ParallelFieldRule`. See spec/07 §2.4.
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
  /-- `NumberOfFilledGroups` over two or more plain groups, each read as its presence leaf reads it at
  the joined row, so a side counts where the join gives it a row, a key-only one included, and the
  count is unavailable where any group's presence is, as the ordinary validation count is
  ([checkpoint](../../docs/sources/fc3c-index-key-probes.md#src-fc3c-join-group-lists), `JRCnt…`). -/
  | filledGroups (groups : List ResolvedGroupReference)
  | ordinary (atom : Ordinary)
  deriving Repr, DecidableEq

namespace ParallelNumericAtomOf

/-- Every joined field the atom reads, in authored order. -/
def operands : ParallelNumericAtomOf Field Ordinary → List Field
  | .field operand | .temporalPart operand _ => [operand]
  | .aggregate _ operands | .filledCount operands => operands
  | .filledGroups _ | .ordinary _ => []

/-- Every group the atom reads, in authored order. -/
def groups : ParallelNumericAtomOf Field Ordinary → List ResolvedGroupReference
  | .filledGroups groups => groups
  | _ => []

def mapM [Monad m] (bind : Field → m Target) (bindOrdinary : Ordinary → m Ordinary') :
    ParallelNumericAtomOf Field Ordinary → m (ParallelNumericAtomOf Target Ordinary')
  | .field operand => .field <$> bind operand
  | .temporalPart operand part => (.temporalPart · part) <$> bind operand
  | .aggregate op operands => .aggregate op <$> operands.mapM bind
  | .filledCount operands => .filledCount <$> operands.mapM bind
  | .filledGroups groups => pure (.filledGroups groups)
  | .ordinary atom => .ordinary <$> bindOrdinary atom

end ParallelNumericAtomOf

/-- A pair comparison atom of `model`. -/
abbrev ParallelNumericAtom (model : FlatModel) :=
  ParallelNumericAtomOf ParallelFieldOperand (ValidationConditionLeaf model)

/-- The numeric atom an ordinary comparison atom's leaf compares. -/
def ValidationConditionLeaf.orderedAtom? : ValidationConditionLeaf model → Option (OrderedNumericValidationAtom model)
  | .orderedNumeric _ { left := .atom atom, .. } => some atom
  | _ => none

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

/-- Whether a group operand beside the join reads one group the joined row places: inside a joined side
down to its anchor's levels, outside every joined group at levels the common outer row binds, or the
error group itself. Group presence and the filled-group count share it. -/
def CheckedParallelFieldPair.admitsGroup (pair : CheckedParallelFieldPair model)
    (reference : ResolvedGroupReference) : Bool :=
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
  | .filledGroups groups => 1 < groups.length && (groups.map (·.path)).Nodup && groups.all pair.admitsGroup
  | .ordinary leaf => leaf.orderedAtom?.isSome && pair.ordinaryAdmitted leaf

def scaleSummary (pair : CheckedParallelFieldPair model) :
    ParallelNumericAtom model → NumericScaleSummary
  | .field operand =>
      match (pair.declaration operand).toNumberField? with
      | some number => number.info.staticSummary
      | none => { scale := .unknown, canExpandScale := false }
  | .temporalPart .. | .filledCount _ | .filledGroups _ => .field 0
  | .aggregate op operands =>
      match aggregateFields? pair operands with
      | some source => op.scaleSummary source
      | none => if tokenDistinct pair op operands then .field 0 else { scale := .unknown, canExpandScale := false }
  | .ordinary leaf => (leaf.orderedAtom?.map (·.summary)).getD { scale := .unknown, canExpandScale := false }

/-- An absent joined observation is call-local unavailability without an invented formal cause; a present one enters the ordinary validation fold, so empty and invalid operands stay UNKNOWN or substituted rather than poisoning. -/
def resolveValidation (pair : CheckedParallelFieldPair model)
    (read : ParallelFieldOperand → Except ParallelPresenceRuleEvaluationError (Option CellObservation))
    (readGroup : ResolvedGroupReference → Except ParallelPresenceRuleEvaluationError GroupPresenceState)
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
  | .filledGroups groups => do
      let states ← groups.mapM readGroup
      pure (match (numberOfFilledGroups states).availableWithFillability? groups.length with
        | some (count, fillability) => (NumericOperand.value count fillability).toValidationArithmetic
        | none => .error .groupState)
  | .ordinary leaf => readOrdinary leaf

end ParallelNumericAtomOf

end A12Kernel
