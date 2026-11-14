module

public import A12Kernel.Elaboration.Flat.Context
public import A12Kernel.Elaboration.StarPath
public import A12Kernel.Semantics.Iteration
public import A12Kernel.Semantics.GroupReference

@[expose] public section

/-! # Shared checked group-reference and one-group Number boundaries -/

namespace A12Kernel

/-- A structured group path after concrete syntax has decoded separators and quoting. -/
structure SurfaceGroupPath where
  base : PathBase
  /-- Optional explicit name of the group reached by a positive parent count. -/
  turningPoint : Option String := none
  groups : List String
  deriving Repr, DecidableEq

/-- A group-valued entity after concrete syntax has distinguished an ordinary path from the reserved `RuleGroup` keyword. The keyword is not a path base and cannot carry descent segments. Its wildcard bit is retained solely so checked lowering can report the kernel-specific error. -/
inductive SurfaceGroupReference where
  | path (reference : SurfaceGroupPath)
  | ruleGroup (starred : Bool)
  deriving Repr, DecidableEq

/-- One operand of a filled-group count, which is the only carrier admitting both forms in one list.

    The two are kept apart at the surface rather than by a flag on `SurfaceGroupReference`, because
    every other group-valued carrier admits exactly one of them and would gain an unreachable arm.
    A `starred` operand keeps each segment's own marker, so it spells both a starred repeatable
    terminal, `NumberOfFilledGroups(Rows*)`, and a fixed terminal below a starred ancestor,
    `NumberOfFilledGroups(Batches*/Seal)`; the two count different quantities. -/
inductive SurfaceGroupCountOperand where
  | fixed (reference : SurfaceGroupReference)
  | starred (reference : SurfaceStarGroupPath)
  deriving Repr, DecidableEq

/-- Recover the fixed-only operand payload exactly when no operand carries a star. Carriers that
    accepting only the fixed form narrow through this rather than re-checking surface syntax, so the
    widened list costs them one refusal arm instead of a rewrite. -/
def SurfaceGroupCountOperand.fixedOnly? :
    List SurfaceGroupCountOperand → Option (List SurfaceGroupReference)
  | [] => some []
  | .fixed reference :: rest => (fixedOnly? rest).map (reference :: ·)
  | .starred _ :: _ => none

/-- The first starred operand, which is what a carrier refusing the form reports. -/
def SurfaceGroupCountOperand.firstStarred? :
    List SurfaceGroupCountOperand → Option SurfaceStarGroupPath
  | [] => none
  | .starred reference :: _ => some reference
  | .fixed _ :: rest => firstStarred? rest

/-- A direct-child field path with exactly one explicitly identified starred group segment. -/
structure SurfaceSingleStarFieldPath where
  base : PathBase
  /-- Optional explicit name of the parent-walk turning point. Parent navigation remains illegal for this one-star shape. -/
  turningPoint : Option String := none
  groupsBeforeStar : List String
  starredGroup : String
  field : String
  deriving Repr, DecidableEq

/-- Fail-closed errors shared by one-group path and direct-child Number resolution. -/
inductive SingleGroupElabError where
  | resolve (error : ResolveError)
  | invalidGroupReference (reference : SurfaceGroupPath)
  | wildcardOnRuleGroup
  | wildcardWithParentNavigation (parents : Nat)
  | fieldNotNumber (path : List String) (actual : SurfaceScalarKind)
  | fieldOutsideGroup (fieldPath expectedGroup : List String)
  | fieldScopeMismatch (fieldPath : List String)
      (expected actual : List RepeatableLevel)
  deriving Repr, DecidableEq

/-- Resolve one structured group reference against its declaring group. -/
def SurfaceGroupPath.resolveAgainst (reference : SurfaceGroupPath)
    (declaringGroup : GroupPath) : Except SingleGroupElabError GroupPath := do
  if !GroupPath.isValid declaringGroup then
    throw (.resolve (.invalidRuleGroup declaringGroup))
  if !reference.groups.all (!·.isEmpty) ||
      !reference.turningPoint.all (!·.isEmpty) ||
      !reference.base.allowsTurningPoint reference.turningPoint then
    throw (.invalidGroupReference reference)
  let path ← match reference.base with
    | .absolute => pure reference.groups
    | .relative parents =>
        let base ← GroupPath.walkUp declaringGroup parents |>.mapError .resolve
        if !base.matchesTurningPoint reference.turningPoint then
          throw (.invalidGroupReference reference)
        -- A walk stopping on the model root names no group (KF679: `GroupFilled(..)` from a root rule).
        else if (base ++ reference.groups).isEmpty then
          throw (.resolve (.aboveRoot parents))
        else
          pure (base ++ reference.groups)
  if GroupPath.isValid path then pure path else throw (.invalidGroupReference reference)

/-- Resolve either an ordinary group path or the non-prefix `RuleGroup` keyword. -/
def SurfaceGroupReference.resolveAgainst (reference : SurfaceGroupReference)
    (declaringGroup : GroupPath) : Except SingleGroupElabError ResolvedGroupReference := do
  match reference with
  | SurfaceGroupReference.path groupPath =>
      let resolvedPath ← groupPath.resolveAgainst declaringGroup
      pure { path := resolvedPath, origin := .path }
  | SurfaceGroupReference.ruleGroup starred =>
      if !GroupPath.isValid declaringGroup then
        throw (.resolve (.invalidRuleGroup declaringGroup))
      if starred then throw .wildcardOnRuleGroup
      pure { path := declaringGroup, origin := .ruleGroup }

namespace ResolvedGroupReference

/-- Group-valued conditions reference every field in the resolved group subtree. In particular, `RuleGroup` therefore satisfies the error-field reference gate for a field in its own rule group. -/
def referencesField (reference : ResolvedGroupReference)
    (model : FlatModel) (field : FieldId) : Bool :=
  match model.lookupUniqueId field with
  | .ok declaration => reference.path.isPrefixOf declaration.groupPath
  | .error _ => false

/-- Whether a resolved group denotes a model root. Operator-specific admission decides whether that root is legal. -/
def isRoot (reference : ResolvedGroupReference) : Bool :=
  reference.path.length == 1

/-- Ordinary paths are fixed either outside every repeatable scope or beneath the exact scope supplied
by the validation binding. A repeatable terminal group is admitted only bound at the declaring
group's own row, the instance `RuleGroup` names when that row is the rule's; an unbound one denotes
no single instance. `RuleGroup` binds the already-selected rule instance even when that instance
belongs to a repeatable group. -/
def fixedWellFormedBool (reference : ResolvedGroupReference)
    (model : FlatModel) (declaringGroup : GroupPath) : Bool :=
  model.hasGroupPath reference.path &&
    match reference.origin with
    | .path =>
        let scope := model.repeatableScopeForGroupPath reference.path
        reference.boundRepeatableScope == scope &&
          (scope.isEmpty ||
            scope == model.repeatableScopeForGroupPath declaringGroup)
    | .ruleGroup => reference.path == declaringGroup

/-- Two group-valued operands overlap when either denotes the other or one of its descendants. -/
def overlaps (left right : ResolvedGroupReference) : Bool :=
  left.path.isPrefixOf right.path || right.path.isPrefixOf left.path

/-- Enumerate the fields one fixed group contributes to a scalar computation-phase presence
    read: its whole subtree, through `FlatModel.groupSubtreeFields` like every other group
    expansion in the theory, so no operand site disagrees with a sibling about how far a
    group reaches.

    The subtree rather than the direct children is the Kernel's own rule, measured on both
    arms at the [nested group-count runtime
    checkpoint](../../docs/sources/group-and-iteration-probes.md#src-nested-descendant-group-count-runtime): a group whose
    only field lies two levels down counts as filled, and emptying that field drops the count.

    `none` is the explicit boundary rather than an empty group. The group may be absent from
    the model, or a repeatable group may sit at or above it, both of which leave a scalar
    context with no instantiated row to read.

    A repeatable group **below** it is refused too, and that refusal is a boundary between two
    mechanisms rather than a gap. Measured at the [repeatable-descendant
    checkpoint](../../docs/sources/group-and-iteration-probes.md#src-repeatable-descendant-group-count), a group's content
    has two constituents and either suffices: an admitted descendant cell, or an **instantiated
    row** in a repeatable descendant. This query projects a group to a list of cell reads, which
    expresses the first constituent at any width and the second at none, so counting that shape
    needs the document's row topology rather than a wider filter. The validation arm carries both
    constituents already, in `ResolvedGroupPresenceInput.derive`.

    `origin` is deliberately not consulted, which is a narrowing relative to
    `fixedWellFormedBool`: that predicate admits a `RuleGroup` reference bound to an
    already-selected repeatable instance, and this scalar context has no such instance to
    bind, so the repeatable-scope test refuses it. -/
def computationDescendants? (reference : ResolvedGroupReference)
    (model : FlatModel) : Option (List FlatFieldDecl) :=
  if !model.hasGroupPath reference.path ||
      !(model.repeatableScopeForGroupPath reference.path).isEmpty ||
      model.repeatableGroups.any fun group =>
        reference.path.isPrefixOf group.path then
    none
  else
    some (model.groupSubtreeFields reference.path)


/-- The repeatable descendants of a fixed group-count operand, when the shape is the measured one.

    `computationDescendants?` refuses a group whose subtree carries a repeatable descendant, because
    a projection to cell reads cannot express row instantiation at any width. A caller that also
    carries the document's row topology can answer it, and this names the groups whose rows it must
    consult. `none` keeps that caller on the same refusal.

    The admitted shape needs only the operand itself outside any repeatable scope. **Repetition
    depth does not bound it**: a descendant two repetition levels below the operand counts exactly
    as one level does ([checkpoint](../../docs/sources/group-and-iteration-probes.md#src-deep-repeatable-descendant-group-count)),
    which is what the row constituent already implied — the validation arm tests subtree
    containment with no depth bound at all. Measured at two levels; the clause is stated for any,
    because the mechanism is containment rather than an axis count. -/
def repeatableDescendantShape? (reference : ResolvedGroupReference) (model : FlatModel) :
    Option (List RepeatableGroupDecl) :=
  if !model.hasGroupPath reference.path ||
      !(model.repeatableScopeForGroupPath reference.path).isEmpty then
    none
  else
    let repeatables := model.repeatableGroups.filter fun group =>
      reference.path.isPrefixOf group.path
    if repeatables.isEmpty then none else some repeatables

/-- A nonrepeatable group below a repeatable level, which a count at a row target reads as the
    instance the computing row binds, as the Kernel counts a row's own fixed groups at the group's own
    level ([checkpoint](../../docs/sources/computation-scheduling-probes.md#src-row-atoms)), and a
    target at a deeper row reads its ancestor row's instance
    ([checkpoint](../../docs/sources/computation-scheduling-probes.md#src-row-groups)). -/
def boundInstanceOperand (reference : ResolvedGroupReference) (model : FlatModel) : Bool :=
  model.hasGroupPath reference.path &&
    !(model.repeatableScopeForGroupPath reference.path).isEmpty &&
    !model.repeatableGroups.any (·.path == reference.path)

/-- Whether the computation arm admits this group as a count operand at all.

    The one place the three admitted shapes are named together: a subtree of ordinary descendant
    cells, a repeatable descendant whose rows the document carries, or the instance a row binds of a
    group below a repeatable level. Both the pre-read structural
    fault pass and the operand reader decide admission through this, so a widening cannot reach one
    and leave the other refusing the same operand — the divergence that
    `readGroupCountOperand_fixed_error_iff_notAdmitted` now forbids.

    **Not every site that tests `computationDescendants?` should move to this one.**
    `supportsScalarEvaluation` asks whether the *scalar* route can evaluate the atom, and that
    route reads cells only, so a repeatable descendant is genuinely outside it and the narrower
    query is the right one there. The distinction is which route the caller describes, not which
    predicate is newer. -/
def computationOperandAdmitted (reference : ResolvedGroupReference) (model : FlatModel) : Bool :=
  (reference.computationDescendants? model).isSome ||
    (reference.repeatableDescendantShape? model).isSome ||
    reference.boundInstanceOperand model

end ResolvedGroupReference

/-- Shared failures while resolving one group reference that must denote either a nonrepeatable ordinary group or the already-selected `RuleGroup` instance. -/
inductive FixedGroupReferenceError where
  | reference (error : SingleGroupElabError)
  | unknownGroup (path : GroupPath)
  /-- A group path whose first segment names no declared root; see `FlatModel.declaresRoot`. -/
  | unknownRootGroup (path : GroupPath)
  /-- The named nonrepeatable group is declared and holds no field anywhere in its subtree; see
  `FlatModel.declaresEmptyGroup`. The Kernel admits it in a model and refuses every operand naming it
  on a class of its own, measured on the presence predicate and on a field-list quantifier
  ([checkpoint](../../docs/sources/group-and-iteration-probes.md#src-empty-declared-group)). -/
  | groupHasNoFields (path : GroupPath)
  | repeatableGroupRequiresAddress (path : GroupPath)
  /-- A repeatable group, or a group below one, whose read the walk passed and this carrier still
  refuses; the sole group count also raises it for a repeatable group the rule's row bound. The
  Kernel's classes there are the error-locus matrix's, which this resolver does not own: from inside
  the group a sole count draws the count's arity class, which the count projects only for the
  placement a row measures, and a paired one the negative-condition class unguarded and admission
  guarded
  ([checkpoint](../../docs/sources/group-list-and-capacity-probes.md#src-group-list-rnu-admission-correction),
  [inbound](../../docs/sources/inbound-handbacks.md#inbound-2026-09-26j-count-star)). -/
  | walkedRepeatableGroupUnsupported (path : GroupPath)
  /-- A computation's fixed group operand crossing a repeatable level its target's scope does not
  bind. -/
  | unboundOperandLevel (path : GroupPath) (unbound : UnboundOperandLevel)
  /-- A group operand whose path names a field, raised once the field's group passed its own gates.
  Only `CurrentRepetition` raises it, and its class is that operand's. -/
  | fieldNamedAsGroup (path : List String)
  deriving Repr, DecidableEq

/-- The class an operand naming a declared group without any field draws: a root has a class of its
    own. -/
def GroupPath.emptyGroupDiagnostic (path : GroupPath) : KernelStaticDiagnostic :=
  if path.length == 1 then .rootGroupIsEmpty else .groupIsEmpty

/-- The miss for a resolved group path that is no present group: a declared group without a field,
    else the unknown path split by its first segment the way the Kernel splits it. -/
def FlatModel.unknownGroupError (model : FlatModel) (path : GroupPath) :
    FixedGroupReferenceError :=
  if model.declaresEmptyGroup path then .groupHasNoFields path
  else if path.head?.any model.declaresRoot then .unknownGroup path else .unknownRootGroup path

/-- The classes a fixed group operand's resolution owns whichever carrier reads it. -/
def FixedGroupReferenceError.diagnostic? :
    FixedGroupReferenceError → Option KernelStaticDiagnostic
  | .reference (.resolve error) => error.diagnostic?
  | .unknownGroup _ => some .invalidEntity
  | .unknownRootGroup _ => some .invalidRootGroup
  | .groupHasNoFields path => some path.emptyGroupDiagnostic
  | .repeatableGroupRequiresAddress _ => some .noWildcard
  | .walkedRepeatableGroupUnsupported _ => none
  | .unboundOperandLevel _ unbound => unbound.diagnostic?
  | .fieldNamedAsGroup _ => none
  | .reference _ => none

/-- How a carrier treats a fixed group operand whose path crosses a repeatable level. -/
private inductive FixedGroupScopePolicy where
  /-- Refused as a missing address: the established scalar boundary. -/
  | scalar
  /-- Admitted from the validation's explicit binding group's exact repeatable scope, for carriers
  measured to read an ordinary fixed child from the error field's row (spec/07 §1). -/
  | ruleBound
  /-- As `ruleBound`, and a repeatable **root** the rule sits in is admitted too, so its carriers
  reach the root classes the walk leaves them. A non-root repeatable group stays refused here: its
  error-locus matrix is `OneLevelUnstarredGroupUse`'s, which builds no executable condition. -/
  | validationBound
  /-- As `ruleBound`, and the repeatable group whose row the error field binds is admitted too,
  bound at that row, whether named by path or as `RuleGroup`: the field-fill count and quantifiers
  read its own fields there, its fixed descendants, and every instance of a repeatable one
  (capture `rulegroup-field-fill-2026-10-24`). -/
  | fieldFillRow
  /-- As `validationBound`, and the repeatable group whose row the error field binds, bound at that
  row, which `NumberOfFilledGroups` admits beside another operand from an enclosing rule
  (k22-static-classes-2026-10-24, `s8-desc-cntrows`). -/
  | groupCountRow
  /-- Refused with the class `UnboundOperandLevel` selects, for a computation whose target repeats
  at no level; the group's own level counts when it is repeatable. -/
  | fixedTarget (targetGroup : GroupPath)
  /-- As `fixedTarget`, but the whole repeatable scope is retained for the list's own gate, which
  judges every operand's levels in authored order once the list resolves. -/
  | fixedTargetList

/-- Resolve one fixed group operand without applying an operator-specific root, arity, duplicate,
or overlap rule. A validation carrier passes its error field's group as `writtenGroup?` for read placement and
explicit row binding; lexical paths still resolve at the declaring group. Without it, the refusal keeps no placement. -/
private def FlatModel.resolveFixedGroupReferenceWith (model : FlatModel)
    (policy : FixedGroupScopePolicy) (declaringGroup : GroupPath)
    (surface : SurfaceGroupReference) (writtenGroup? : Option GroupPath := none) :
    Except FixedGroupReferenceError ResolvedGroupReference := do
  let resolved ← surface.resolveAgainst declaringGroup |>.mapError .reference
  if !model.hasGroupPath resolved.path then
    throw (model.unknownGroupError resolved.path)
  match resolved.origin with
  | .path =>
      let operandScope := model.repeatableScopeForGroupPath resolved.path
      match policy with
      | .fixedTarget targetGroup =>
          -- Measured on a fixed child, a deeper one and the repeatable group itself, alone and
          -- beside a star ([checkpoint](../../docs/sources/group-list-and-capacity-probes.md#src-computation-star-binding-gate)).
          match model.firstUnboundComputationLevel? declaringGroup targetGroup [operandScope] with
          | none => pure resolved
          | some unbound => throw (.unboundOperandLevel resolved.path unbound)
      | .fixedTargetList => pure { resolved with boundRepeatableScope := operandScope }
      | .scalar | .ruleBound | .validationBound | .fieldFillRow | .groupCountRow =>
          let bindingGroup := if policy matches .scalar then declaringGroup
            else writtenGroup?.getD declaringGroup
          let bindingScope := model.repeatableScopeForGroupPath bindingGroup
          -- The walk answers ahead of every admission below: with the error field outside the rule
          -- group it refuses a level the rule group binds.
          if let some unbound := writtenGroup?.bind
              (fun written => model.unboundReadLevel? declaringGroup written operandScope bindingScope) then
            throw (.unboundOperandLevel resolved.path unbound)
          let refuse : Except FixedGroupReferenceError ResolvedGroupReference :=
            throw (if writtenGroup?.isSome then .walkedRepeatableGroupUnsupported resolved.path
              else .repeatableGroupRequiresAddress resolved.path)
          -- Every list pairing a root with another operand meets a root gate before its core is
          -- checked, so admitting a bound repeatable root reaches no executable list the core
          -- predicate refuses.
          if model.repeatableGroups.any (fun group => group.path == resolved.path) &&
              !((policy matches .validationBound || policy matches .groupCountRow) &&
                resolved.path.length == 1) then
            if (policy matches .fieldFillRow || policy matches .groupCountRow) &&
                operandScope == bindingScope then
              pure { resolved with boundRepeatableScope := operandScope }
            else refuse
          else if operandScope.isEmpty then
            pure resolved
          else if !(policy matches .scalar) &&
              operandScope == bindingScope then
            -- Kernel 30.8.1 binds this fixed child from the error field's row on the measured
            -- carriers; the retained scope prevents later consumers from treating it as scalar.
            -- See `src-fixed-group-repeatable-ancestor-carriers` in docs/SOURCES.md.
            pure { resolved with boundRepeatableScope := operandScope }
          else
            refuse
  | .ruleGroup =>
      let operandScope := model.repeatableScopeForGroupPath resolved.path
      if !(policy matches .fieldFillRow) || operandScope.isEmpty then pure resolved
      else if operandScope == model.repeatableScopeForGroupPath (writtenGroup?.getD declaringGroup) then
        pure { resolved with boundRepeatableScope := operandScope }
      else throw (.walkedRepeatableGroupUnsupported resolved.path)

/-- Resolve the established scalar fixed-group boundary. A group below repeatable ancestry still
requires a carrier that explicitly opts into rule-bound scope. -/
@[no_expose] def FlatModel.resolveFixedGroupReference (model : FlatModel)
    (declaringGroup : GroupPath) (surface : SurfaceGroupReference)
    (writtenGroup? : Option GroupPath := none) :
    Except FixedGroupReferenceError ResolvedGroupReference :=
  model.resolveFixedGroupReferenceWith .scalar declaringGroup surface writtenGroup?

/-- Resolve a fixed child for a carrier measured to consume the error field's exact repeatable
scope. Name resolution remains at the declaring group; addressed consumers preserve the scope. -/
@[no_expose] def FlatModel.resolveRuleBoundFixedGroupReference (model : FlatModel)
    (declaringGroup : GroupPath) (surface : SurfaceGroupReference)
    (writtenGroup? : Option GroupPath := none) :
    Except FixedGroupReferenceError ResolvedGroupReference :=
  model.resolveFixedGroupReferenceWith .ruleBound declaringGroup surface writtenGroup?

/-- Resolve a group operand of the field-fill count or a field-fill quantifier, which also admits the
repeatable group whose row the error field binds (`FixedGroupScopePolicy.fieldFillRow`). -/
@[no_expose] def FlatModel.resolveFieldFillRowGroupReference (model : FlatModel)
    (declaringGroup : GroupPath) (surface : SurfaceGroupReference)
    (writtenGroup? : Option GroupPath := none) :
    Except FixedGroupReferenceError ResolvedGroupReference :=
  model.resolveFixedGroupReferenceWith .fieldFillRow declaringGroup surface writtenGroup?

/-- Validation entity lists keep scalar resolution unless their addressed consumer retains the
rule-bound certificate measured by `src-fixed-group-repeatable-ancestor-carriers`. -/
inductive FixedGroupReadScope where
  | scalar
  | ruleBound
  | fieldFillRow

/-- Select the existing reference resolver without changing its path or placement gates. -/
def FixedGroupReadScope.resolve (scope : FixedGroupReadScope) (model : FlatModel)
    (declaringGroup : GroupPath) (surface : SurfaceGroupReference)
    (writtenGroup? : Option GroupPath := none) :
    Except FixedGroupReferenceError ResolvedGroupReference :=
  match scope with
  | .scalar => model.resolveFixedGroupReference declaringGroup surface writtenGroup?
  | .ruleBound => model.resolveRuleBoundFixedGroupReference declaringGroup surface writtenGroup?
  | .fieldFillRow => model.resolveFieldFillRowGroupReference declaringGroup surface writtenGroup?

/-- Resolve a fixed group operand of a validation carrier whose measured admission covers the
repeatable root its rule sits in as well as a fixed child of the rule's group
([inbound](../../docs/sources/inbound-handbacks.md#inbound-2026-09-24c-group-operand-walk)). -/
@[no_expose] def FlatModel.resolveValidationBoundFixedGroupReference (model : FlatModel)
    (declaringGroup : GroupPath) (surface : SurfaceGroupReference)
    (writtenGroup : GroupPath := declaringGroup) :
    Except FixedGroupReferenceError ResolvedGroupReference :=
  model.resolveFixedGroupReferenceWith .validationBound declaringGroup surface (some writtenGroup)

/-- Resolve a fixed group operand of a computation, its target's scope binding the levels it holds. -/
@[no_expose] def FlatModel.resolveFixedTargetGroupReference (model : FlatModel)
    (declaringGroup targetGroup : GroupPath) (surface : SurfaceGroupReference) :
    Except FixedGroupReferenceError ResolvedGroupReference :=
  model.resolveFixedGroupReferenceWith (.fixedTarget targetGroup) declaringGroup surface

/-- Resolve a fixed group operand of a fixed-target entity list, leaving its levels to the list's
    unbound-level gate. -/
@[no_expose] def FlatModel.resolveFixedTargetListGroupReference (model : FlatModel)
    (declaringGroup : GroupPath) (surface : SurfaceGroupReference) :
    Except FixedGroupReferenceError ResolvedGroupReference :=
  model.resolveFixedGroupReferenceWith .fixedTargetList declaringGroup surface

/-- Resolve rule-bound fixed children in authored order for a measured addressed carrier. -/
def FlatModel.resolveRuleBoundFixedGroupReferences (model : FlatModel)
    (declaringGroup : GroupPath) :
    List SurfaceGroupReference →
      Except FixedGroupReferenceError (List ResolvedGroupReference)
  | [] => pure []
  | surface :: remaining => do
      let resolved ←
        model.resolveRuleBoundFixedGroupReference declaringGroup surface
      pure (resolved ::
        (← model.resolveRuleBoundFixedGroupReferences declaringGroup remaining))

/-- Resolve a validation group count's fixed operands in authored order, under `groupCountRow`. -/
@[no_expose] def FlatModel.resolveValidationBoundFixedGroupReferences (model : FlatModel)
    (declaringGroup writtenGroup : GroupPath) :
    List SurfaceGroupReference →
      Except FixedGroupReferenceError (List ResolvedGroupReference)
  | [] => pure []
  | surface :: remaining => do
      let resolved ←
        model.resolveFixedGroupReferenceWith .groupCountRow declaringGroup surface (some writtenGroup)
      pure (resolved ::
        (← model.resolveValidationBoundFixedGroupReferences declaringGroup writtenGroup remaining))

namespace ResolvedGroupReferences

/-- Find the first declaration-ordered duplicate or ancestor/descendant overlap. -/
def firstOverlap? : List ResolvedGroupReference →
    Option (GroupPath × GroupPath)
  | [] => none
  | first :: rest =>
      match rest.find? (first.overlaps ·) with
      | some overlapping => some (first.path, overlapping.path)
      | none => firstOverlap? rest

/-- All fixed group references remain coherent with the same validated model and declaring rule instance. -/
def wellFormedBool (references : List ResolvedGroupReference)
    (model : FlatModel) (declaringGroup : GroupPath) : Bool :=
  references.all (·.fixedWellFormedBool model declaringGroup)

end ResolvedGroupReferences

/-- Validate one single-star field shape and recover its authored group reference. -/
def SurfaceSingleStarFieldPath.groupReference
    (reference : SurfaceSingleStarFieldPath) : Except SingleGroupElabError SurfaceGroupPath := do
  if !reference.groupsBeforeStar.all (!·.isEmpty) || reference.starredGroup.isEmpty ||
      reference.field.isEmpty then
    let groupReference : SurfaceGroupPath :=
      { base := reference.base,
        turningPoint := reference.turningPoint
        groups := reference.groupsBeforeStar ++ [reference.starredGroup] }
    throw (.invalidGroupReference groupReference)
  match reference.base with
  | .relative parents =>
      if parents > 0 then throw (.wildcardWithParentNavigation parents)
  | .absolute => pure ()
  pure {
    base := reference.base
    turningPoint := reference.turningPoint
    groups := reference.groupsBeforeStar ++ [reference.starredGroup]
  }

/-- Resolve a Number field that must be a direct child of one exact repeatable group. -/
def FlatModel.resolveNumberInGroup (model : FlatModel)
    (declaringGroup : GroupPath) (group : RepeatableGroupDecl)
    (reference : SurfaceFieldPath) :
    Except SingleGroupElabError (FlatFieldDecl × FlatNumberField) := do
  let declaration ←
    (model.resolveFieldDeclarationUnchecked declaringGroup reference).mapError .resolve
  if declaration.groupPath != group.path then
    throw (.fieldOutsideGroup declaration.path group.path)
  let expectedScope := [group.level]
  if declaration.repeatableScope != expectedScope then
    throw (.fieldScopeMismatch declaration.path expectedScope declaration.repeatableScope)
  let field ← match declaration.toNumberField? with
    | some field => pure field
    | none =>
        throw (.fieldNotNumber declaration.path
          declaration.policy.kind.surfaceKind)
  pure (declaration, field)

/-- A Number field is admitted only when its unique declaration is a direct child of the exact repeatable group, carries exactly that singleton scope, and has identical numeric metadata. -/
def FlatModel.admitsSingleGroupNumber (model : FlatModel)
    (group : RepeatableGroupDecl) (field : FlatNumberField) : Bool :=
  match model.lookupUniqueId field.id with
  | .error _ => false
  | .ok declaration =>
      declaration.groupPath == group.path &&
      declaration.repeatableScope == [group.level] &&
      (FlatField.number field).matchesDecl declaration

/-- Whether one declaration is a direct member of this group at its own single repeatable level,
independent of its kind. The Number predicate above is this one plus a kind witness, and a consumer
that needs no kind — an index field whose identity the shared column owner already decides — uses
this. -/
def FlatModel.admitsSingleGroupDeclaration (model : FlatModel)
    (group : RepeatableGroupDecl) (declaration : FlatFieldDecl) : Bool :=
  match model.lookupUniqueId declaration.id with
  | .error _ => false
  | .ok admitted =>
      admitted == declaration &&
        declaration.groupPath == group.path &&
        declaration.repeatableScope == [group.level]

structure RawSingleGroupContext where
  candidates : List RowIndex
  read : RowIndex → FieldId → RawCell

inductive SingleGroupContextError where
  | zeroCandidate (row : RowIndex)
  | duplicateCandidate (row : RowIndex)
  deriving Repr, DecidableEq

/-- Candidate row identities are 1-based and unique. Reject malformed topology before any cells are read or any rule is evaluated. -/
def RawSingleGroupContext.validate (raw : RawSingleGroupContext) :
    Except SingleGroupContextError Unit := do
  match raw.candidates.find? (· == 0) with
  | some row => throw (.zeroCandidate row)
  | none => pure ()
  match RowIndex.firstDuplicate? raw.candidates with
  | some row => throw (.duplicateCandidate row)
  | none => pure ()

/-- Compile a raw one-group document view with the exact declarations used by elaboration. Cross-group, wrong-scope, missing, and ambiguous IDs fail closed as malformed. -/
def FlatModel.checkSingleGroupContext (model : FlatModel)
    (group : RepeatableGroupDecl) (raw : RawSingleGroupContext) :
    SingleGroupValidationContext where
  group := group.level
  candidates := raw.candidates
  read row id :=
    match model.lookupUniqueId id with
    | .ok declaration =>
        if declaration.groupPath == group.path &&
            declaration.repeatableScope == [group.level] then
          declaration.checkRaw (raw.read row id)
        else
          malformedCheckedCell
    | .error _ => malformedCheckedCell

/-- A fixed group operand resolves only against a representable declaring group. Both surface forms
    guard it: an ordinary path walks from it, and the `RuleGroup` keyword *is* it. -/
private theorem FlatModel.resolveFixedGroupReferenceWith_declaringGroupValid
    {model : FlatModel} {policy : FixedGroupScopePolicy} {declaringGroup : GroupPath}
    {surface : SurfaceGroupReference} {writtenGroup? : Option GroupPath}
    {resolved : ResolvedGroupReference}
    (ok : model.resolveFixedGroupReferenceWith policy declaringGroup surface writtenGroup? =
      .ok resolved) :
    GroupPath.isValid declaringGroup = true := by
  cases hValid : GroupPath.isValid declaringGroup with
  | true => rfl
  | false =>
    unfold FlatModel.resolveFixedGroupReferenceWith at ok
    cases surface with
    | path groupPath =>
        rw [SurfaceGroupReference.resolveAgainst, SurfaceGroupPath.resolveAgainst] at ok
        simp only [hValid, Bool.not_false, ite_true, bind, Except.bind, throw, throwThe,
          MonadExceptOf.throw, Except.mapError] at ok
        cases ok
    | ruleGroup starred =>
        rw [SurfaceGroupReference.resolveAgainst] at ok
        simp only [hValid, Bool.not_false, ite_true, bind, Except.bind, throw, throwThe,
          MonadExceptOf.throw, Except.mapError] at ok
        cases ok

theorem FlatModel.resolveFixedGroupReference_declaringGroupValid
    {model : FlatModel} {declaringGroup : GroupPath} {surface : SurfaceGroupReference}
    {writtenGroup? : Option GroupPath} {resolved : ResolvedGroupReference}
    (ok : model.resolveFixedGroupReference declaringGroup surface writtenGroup? = .ok resolved) :
    GroupPath.isValid declaringGroup = true :=
  FlatModel.resolveFixedGroupReferenceWith_declaringGroupValid ok

theorem FixedGroupReadScope.resolve_declaringGroupValid
    {scope : FixedGroupReadScope} {model : FlatModel} {declaringGroup : GroupPath}
    {surface : SurfaceGroupReference} {writtenGroup? : Option GroupPath}
    {resolved : ResolvedGroupReference}
    (ok : scope.resolve model declaringGroup surface writtenGroup? = .ok resolved) :
    GroupPath.isValid declaringGroup = true := by
  cases scope <;> simp only [FixedGroupReadScope.resolve,
    FlatModel.resolveFixedGroupReference, FlatModel.resolveRuleBoundFixedGroupReference] at ok <;>
    exact FlatModel.resolveFixedGroupReferenceWith_declaringGroupValid ok

theorem FlatModel.resolveFixedTargetListGroupReference_declaringGroupValid
    {model : FlatModel} {declaringGroup : GroupPath} {surface : SurfaceGroupReference}
    {resolved : ResolvedGroupReference}
    (ok : model.resolveFixedTargetListGroupReference declaringGroup surface = .ok resolved) :
    GroupPath.isValid declaringGroup = true :=
  FlatModel.resolveFixedGroupReferenceWith_declaringGroupValid ok

end A12Kernel
