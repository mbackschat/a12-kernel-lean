module

public import A12Kernel.Elaboration.SingleGroup
public import A12Kernel.Elaboration.StarPath
public import A12Kernel.Elaboration.StaticDiagnostic
public import A12Kernel.Semantics.GroupPresence
public import A12Kernel.Semantics.NumericComparison

@[expose] public section

/-! # Checked group-star consumers

This capsule resolves a starred group path through the shared model-derived topology. A terminal repeatable group retains the established structural-row interpretation used by the two legal group predicates and `NumberOfFilledGroups`, with all three consumers restricted to instantiated in-capacity rows. Partial numeric counting belongs to the group-count walk in `PartialGroupCount.lean`, while the measured sole-star threshold carrier selects exact relevant in-capacity group rows. A nonrepeatable terminal retains its exact group path so checked full validation can derive the existing descendant-content/error product once per in-capacity topology environment; partial validation of a sole such operand selects the same in-capacity environments and delegates each product to the relevance-aware checked-rule resolver. Mixed or repeated partial lists, filters, computation's ordered scan, and wider whole-rule orchestration remain outside.
-/

namespace A12Kernel

inductive StarredGroupElabError where
  | resolve (error : ResolveError)
  | invalidGroupReference (reference : SurfaceStarGroupPath)
  | unknownGroup (path : GroupPath)
  /-- A group path whose first segment names no declared root; see `FlatModel.declaresRoot`. -/
  | unknownRootGroup (path : GroupPath)
  /-- The named group carries no field anywhere in its subtree. The Kernel admits such a group in a
  model and refuses every operand naming it, on a code of its own rather than the unknown-group one.
  A repeatable group reaches this arm through the terminal-repeatable branch and a declared
  nonrepeatable one through `starredGroupMiss`, because
  `hasGroupPath_nonrepeatable_contributesField` keeps every present nonrepeatable group populated. -/
  | groupHasNoFields (path : GroupPath)
  | path (error : StarPathElabError)
  | incoherentCore
  deriving Repr, DecidableEq

/-- The class of an empty starred group, for the carriers that measured it: the extrema, the five
group-list quantifiers, and the group count on both arms
([checkpoint](../../docs/sources/group-and-iteration-probes.md#src-empty-declared-group),
[inbound](../../docs/sources/inbound-handbacks.md#inbound-2026-09-23b-entity-list-operand-reads),
[checkpoint](../../docs/sources/static-admission-and-class-probes.md#src-entity-list-kind-empty-and-root-carriers)).
The read precedes every list gate, the quantifiers' star gate included. An empty **root** draws
its own class, measured on the group count's starred repeatable root
([inbound](../../docs/sources/inbound-handbacks.md#inbound-2026-09-26k-empty-star)) and on a nonrepeatable root's
presence; the other carriers read the root by the same check, an assumption
[SG9](../../docs/gaps/paths-and-groups.md#gap-sg9) records. -/
def StarredGroupElabError.emptyGroupDiagnostic? :
    StarredGroupElabError → Option KernelStaticDiagnostic
  | .groupHasNoFields groupPath => some groupPath.emptyGroupDiagnostic
  | .resolve _ | .invalidGroupReference _ | .unknownGroup _ | .unknownRootGroup _ | .path _
  | .incoherentCore => none

/-- The classes a starred group operand owns whichever carrier reads it: the resolver's classes by
    the segment that missed, a star landing on a nonrepeatable segment, and the empty group
    ([checkpoint](../../docs/sources/path-resolution-class-probes.md#src-group-operand-resolution-classes)). -/
def StarredGroupElabError.diagnostic? :
    StarredGroupElabError → Option KernelStaticDiagnostic
  | .resolve error => error.diagnostic?
  | .unknownGroup _ => some .invalidEntity
  | .unknownRootGroup _ => some .invalidRootGroup
  | .path error => error.diagnostic?
  | error => error.emptyGroupDiagnostic?

/-- Place a starred group operand's star refusal by the written field, as
    `StarPathElabError.placeBelowStar` places a starred field's. -/
def StarredGroupElabError.placeBelowStar (model : FlatModel) (declaringGroup writtenGroup : GroupPath) :
    StarredGroupElabError → StarredGroupElabError
  | .path error => .path (error.placeBelowStar model declaringGroup writtenGroup)
  | error => error

/-- A group operand naming no present group answers in the Kernel's segment order: an earlier star
    landing on a nonrepeatable segment first, then a declared group without a field, then the root or
    entity miss by its first segment. The empty group is measured on an unstarred operand only; a
    star written on it keeps the unknown-group answer, which claims nothing about that composition. -/
def starredGroupMiss (model : FlatModel) (basePath : GroupPath)
    (groups : List SurfaceStarGroupSegment) (groupPath : GroupPath) : StarredGroupElabError :=
  match firstStarOnNamedNonrepeatable? model basePath groups with
  | some path => .path (.wildcardOnNonrepeatable path)
  | none =>
      if model.declaresEmptyGroup groupPath && !groups.any (·.starred) then .groupHasNoFields groupPath
      else if groupPath.head?.any model.declaresRoot then .unknownGroup groupPath
      else .unknownRootGroup groupPath

theorem starredGroupMiss_ne_incoherentCore (model : FlatModel) (basePath : GroupPath)
    (groups : List SurfaceStarGroupSegment) (groupPath : GroupPath) :
    starredGroupMiss model basePath groups groupPath ≠ .incoherentCore := by
  unfold starredGroupMiss
  split <;> (try split) <;> (try split) <;> simp

theorem starredGroupMiss_ne_path_incoherentCore (model : FlatModel) (basePath : GroupPath)
    (groups : List SurfaceStarGroupSegment) (groupPath : GroupPath) :
    starredGroupMiss model basePath groups groupPath ≠ .path .incoherentCore := by
  unfold starredGroupMiss
  split <;> (try split) <;> (try split) <;> simp_all

/-- One terminal repeatable group and the shared checked plan that reaches each of its concrete rows exactly once. -/
structure CheckedStarredGroupSource (model : FlatModel) where
  declaringGroup : GroupPath
  group : RepeatableGroupDecl
  path : StarPath
  modelWellFormed : model.validate.isOk = true
  groupOwned : model.repeatableGroups.contains group = true
  /-- The terminal carries at least one field, which is the Kernel's group-operand gate rather than a
  structural property of the path. -/
  groupPopulated : model.groupContributesField group.path = true
  ancestryOwned : path.axes.map (·.level) = model.repeatableScopeForGroupPath group.path
  firstStarWithin : path.firstStar < path.axes.length
  pathValid : path.validate.isOk = true

/-- One nonrepeatable terminal group reached through a shared checked star plan. Its concrete presence remains the existing descendant-derived group product, not structural row count. -/
structure CheckedStarredGroupPresenceSource (model : FlatModel) where
  declaringGroup : GroupPath
  groupPath : GroupPath
  path : StarPath
  modelWellFormed : model.validate.isOk = true
  groupOwned : model.hasGroupPath groupPath = true
  terminalNonrepeatable :
    model.repeatableGroups.any (fun group => group.path == groupPath) = false
  ancestryOwned :
    path.axes.map (·.level) = model.repeatableScopeForGroupPath groupPath
  firstStarWithin : path.firstStar < path.axes.length
  pathValid : path.validate.isOk = true

/-- The two terminal interpretations admitted by one authored starred group operand. -/
inductive CheckedStarredGroupOperandSource (model : FlatModel) where
  | terminalRepeatable (source : CheckedStarredGroupSource model)
  | terminalPresence (source : CheckedStarredGroupPresenceSource model)

/-- Base resolution can fail only in these two ways. Keeping it a separate closed type makes
    a planner diagnostic unrepresentable at this step instead of merely unreached. -/
inductive StarredGroupBaseError where
  | resolve (error : ResolveError)
  | invalidGroupReference (reference : SurfaceStarGroupPath)
  deriving Repr, DecidableEq

def StarredGroupBaseError.toElabError :
    StarredGroupBaseError → StarredGroupElabError
  | .resolve error => .resolve error
  | .invalidGroupReference reference => .invalidGroupReference reference

/-- Resolve only the base prefix. The caller composes the full group path from this base and
    the authored segments, so no separate equation is needed to relate the two. -/
private def SurfaceStarGroupPath.resolveBase (reference : SurfaceStarGroupPath)
    (declaringGroup : GroupPath) : Except StarredGroupBaseError GroupPath := do
  if !GroupPath.isValid declaringGroup then
    throw (.resolve (.invalidRuleGroup declaringGroup))
  if reference.groups.isEmpty || !reference.groups.all fun segment => !segment.name.isEmpty then
    throw (.invalidGroupReference reference)
  let basePath ← match reference.base with
    | .absolute => pure []
    | .relative parents =>
        GroupPath.walkUp declaringGroup parents |>.mapError .resolve
  if GroupPath.isValid (basePath ++ reference.groups.map (·.name)) then pure basePath
  else throw (.invalidGroupReference reference)

/-- Resolve one legal terminal-repeatable starred group through the same model-derived star planner used by checked field stars. -/
@[no_expose] def elaborateStarredGroupSource (model : FlatModel) [FlatModel.Validity model] (declaringGroup : GroupPath)
    (source : SurfaceStarGroupPath) :
    Except StarredGroupElabError (CheckedStarredGroupSource model) :=
  match hModel : model.validated with
  | .error error => .error (.resolve error)
  | .ok () =>
      match source.resolveBase declaringGroup with
      | .error error => .error error.toElabError
      | .ok basePath =>
          let groupPath := basePath ++ source.groups.map (·.name)
          match model.lookupUniqueRepeatablePath groupPath with
          | .error error =>
              -- A declared group below a star with no star on a nonrepeatable segment is admitted by
              -- the filled-field carriers that read this source, so refusing it is this source's
              -- boundary and keeps no class; every other miss answers in the Kernel's segment order
              -- ([checkpoint](../../docs/sources/path-resolution-class-probes.md#src-starred-group-value-count-classes)).
              if model.hasGroupPath groupPath &&
                  (firstStarOnNamedNonrepeatable? model basePath source.groups).isNone then
                .error (.resolve error)
              else
                .error (starredGroupMiss model basePath source.groups groupPath)
          | .ok group =>
              if hPopulated : model.groupContributesField group.path = true then
              match elaborateStarPathPlan model basePath source.groups group.path with
              | .error error => .error (.path error)
              | .ok plan =>
                  if hGroup : model.repeatableGroups.contains group = true then
                    if hAncestry : plan.path.axes.map (·.level) =
                        model.repeatableScopeForGroupPath group.path then
                      .ok {
                        declaringGroup
                        group
                        path := plan.path
                        modelWellFormed := by rw [FlatModel.validate_of_validated hModel]; rfl
                        groupOwned := hGroup
                        groupPopulated := hPopulated
                        ancestryOwned := hAncestry
                        firstStarWithin := plan.firstStarWithin
                        pathValid := plan.pathValid }
                    else
                      .error .incoherentCore
                  else
                    .error .incoherentCore
              else
                .error (.groupHasNoFields group.path)

/-- Resolve one starred group operand and retain whether its terminal is a structural repeatable row or an ordinary descendant-derived group product. -/
@[no_expose] def elaborateStarredGroupOperandSource (model : FlatModel) [FlatModel.Validity model]
    (declaringGroup : GroupPath) (source : SurfaceStarGroupPath) :
    Except StarredGroupElabError (CheckedStarredGroupOperandSource model) :=
  match hModel : model.validated with
  | .error error => .error (.resolve error)
  | .ok () =>
      match source.resolveBase declaringGroup with
      | .error error => .error error.toElabError
      | .ok basePath =>
          let groupPath := basePath ++ source.groups.map (·.name)
          if hRepeatable :
              model.repeatableGroups.any (fun group => group.path == groupPath) = true then
            (elaborateStarredGroupSource model declaringGroup source).map
              .terminalRepeatable
          else if hOwned : model.hasGroupPath groupPath = true then
            match elaborateStarPathPlan model basePath source.groups groupPath with
            | .error error => .error (.path error)
            | .ok plan =>
                if hAncestry : plan.path.axes.map (·.level) =
                    model.repeatableScopeForGroupPath groupPath then
                  .ok (.terminalPresence {
                    declaringGroup
                    groupPath
                    path := plan.path
                    modelWellFormed := by rw [FlatModel.validate_of_validated hModel]; rfl
                    groupOwned := hOwned
                    terminalNonrepeatable := by
                      cases hTerminal :
                          model.repeatableGroups.any
                            (fun group => group.path == groupPath) <;>
                        simp_all
                    ancestryOwned := hAncestry
                    firstStarWithin := plan.firstStarWithin
                    pathValid := plan.pathValid })
                else
                  .error .incoherentCore
          else
            .error (starredGroupMiss model basePath source.groups groupPath)

/-- The only group-list predicates for which the kernel admits a starred group operand. -/
inductive StarredGroupFillQuantifier where
  | noGroupFilled
  | atLeastOneGroupFilled
  deriving Repr, DecidableEq

def StarredGroupFillQuantifier.toGroupFillQuantifier :
    StarredGroupFillQuantifier → GroupFillQuantifier
  | .noGroupFilled => .noGroupFilled
  | .atLeastOneGroupFilled => .atLeastOneGroupFilled

/-- Select the only two group-list quantifiers whose single starred operand has a measured partial route. -/
def GroupFillQuantifier.toStarredGroupFillQuantifier? :
    GroupFillQuantifier → Option StarredGroupFillQuantifier
  | .noGroupFilled => some .noGroupFilled
  | .atLeastOneGroupFilled => some .atLeastOneGroupFilled
  | .allGroupsFilled | .notAllGroupsFilled
  | .groupsNotCollectivelyFilled => none

/-- Every row supplied by the carrier is structural group content, including a created-but-empty row. Capacity selection belongs to the checked call site. -/
def StarredGroupFillQuantifier.evalCount (operator : StarredGroupFillQuantifier)
    (count : Nat) : ValidationFillOutcome :=
  operator.toGroupFillQuantifier.evalTally
    (GroupListPresenceTally.filledOnly count)

/-- Each reopened level contributes declared slots; bound ancestors and descendants below the operand do not (spec/10 §4.1). -/
private def groupCountDeclaredExtent? (path : StarPath) : Option Nat :=
  (path.axes.drop path.firstStar).foldl (init := some 1)
    fun product axis => product.bind fun total => axis.repeatability.map (· * total)

namespace CheckedStarredGroupSource

/-- Whether the normalized identifiers for this starred group establish its complete reduced-universal extent in the current rule-iteration row. The group path is deliberately the target, so descendant field identifiers do not project upward into coverage. -/
def allRowsRelevant (checked : CheckedStarredGroupSource model)
    (scope : ValidationRelevanceScope) (outer : Env) : Bool :=
  scope.coversAggregateExtent model checked.group.path
    checked.path.bindingScope checked.path.reopenedScope outer

/-- Recheck the declaring group and model-owned facts carried by one resolved starred group source at a generic checked-core boundary. -/
def wellFormedBool (checked : CheckedStarredGroupSource model)
    (rowGroup : GroupPath) : Bool :=
  checked.declaringGroup == rowGroup && model.validate.isOk &&
    model.repeatableGroups.contains checked.group &&
    model.groupContributesField checked.group.path &&
    checked.path.axes.map (·.level) ==
      model.repeatableScopeForGroupPath checked.group.path &&
    decide (checked.path.firstStar < checked.path.axes.length) &&
    checked.path.validate.isOk

/-- `wellFormedBool` without rerunning the model check, which the source's `modelWellFormed` already
proves: per starred operand it scanned the whole model, so checking a model's rules grew with its size
squared (2026-11-16). -/
def wellFormedBoolFast (checked : CheckedStarredGroupSource model) (rowGroup : GroupPath) : Bool :=
  checked.declaringGroup == rowGroup &&
    model.repeatableGroups.contains checked.group &&
    model.groupContributesField checked.group.path &&
    checked.path.axes.map (·.level) ==
      model.repeatableScopeForGroupPath checked.group.path &&
    decide (checked.path.firstStar < checked.path.axes.length) &&
    checked.path.validate.isOk

@[csimp] theorem wellFormedBool_eq_fast : @wellFormedBool = @wellFormedBoolFast := by
  funext model checked rowGroup
  rw [wellFormedBool, wellFormedBoolFast, checked.modelWellFormed, Bool.and_true]

/-- Resolve the canonical nested topology once, retaining its exact terminal-row environments. -/
def resolvedTopology (checked : CheckedStarredGroupSource model)
    (document : Document) (outer : Env) : Except StarAddressingError ResolvedStarTopology :=
  checked.path.resolveTopology document outer

/-- Count concrete terminal repeatable rows without consulting descendant cells. -/
def rowCount (checked : CheckedStarredGroupSource model)
    (document : Document) (outer : Env) : Except StarAddressingError Nat := do
  let resolved ← checked.resolvedTopology document outer
  pure resolved.environments.length

/-- Count only topology rows within every declared repeatability. -/
def inCapacityRowCount (checked : CheckedStarredGroupSource model)
    (document : Document) (outer : Env) : Except StarAddressingError Nat := do
  pure (← checked.path.inCapacityEnvironments document outer).length

/-- Evaluate either legal sole-star group predicate from the instantiated in-capacity row count. -/
def evaluateFull (checked : CheckedStarredGroupSource model)
    (operator : StarredGroupFillQuantifier) (document : Document) (outer : Env) :
    Except StarAddressingError ValidationFillOutcome := do
  pure (operator.evalCount (← checked.inCapacityRowCount document outer))

/-- The sole-star numeric form counts the same instantiated in-capacity rows as the threshold predicates. -/
def numberOfFilledGroups (checked : CheckedStarredGroupSource model)
    (document : Document) (outer : Env) : Except StarAddressingError FilledGroupCount := do
  pure (.value (← checked.inCapacityRowCount document outer))

/-- Compare the in-capacity structural row count against the product of reopened declared capacities when that extent
    is retained by the checked model. A model without a finite retained extent yields `none` rather
    than acquiring an unmeasured movement rule. -/
@[no_expose] def numberOfFilledGroupsOperand? (checked : CheckedStarredGroupSource model)
    (document : Document) (outer : Env) :
    Except StarAddressingError (Option NumericOperand) := do
  let count ← checked.numberOfFilledGroups document outer
  pure ((groupCountDeclaredExtent? checked.path).bind fun extent =>
    (count.availableWithFillability? extent).map fun available =>
      .value available.1 available.2)

end CheckedStarredGroupSource

namespace CheckedStarredGroupPresenceSource

/-- Resolve a nonrepeatable group terminal only at in-capacity environments of its starred ancestry. -/
def inCapacityEnvironments (checked : CheckedStarredGroupPresenceSource model)
    (document : Document) (outer : Env) : Except StarAddressingError (List Env) :=
  checked.path.inCapacityEnvironments document outer

end CheckedStarredGroupPresenceSource

/-- One checked operand of a filled-group count, in the carrier that admits both forms in one list.

    The two contribute unlike quantities into the **same** result domain — an indicator for a fixed
    operand, a cardinality for a starred one — so a consumer folds them in one traversal with a
    form-dependent contribution rather than carrying a result type per form. `GroupCountOperandReading`
    owns that fold; this type is only its checked input.

    A starred operand keeps its full `CheckedStarredGroupSource` rather than a resolved path, because
    the quantity it contributes is the in-capacity instantiated row count and that needs the star
    plan's topology. It is the same certificate the starred validation carriers already consume.

    A fixed group below a starred ancestor is the third form. It contributes neither a row count nor
    one indicator: each in-capacity environment of its starred ancestry holds one instance of the
    group, and each instance is read as a fixed operand is, so an instantiated but empty instance adds
    nothing ([inbound](../../docs/sources/inbound-handbacks.md#inbound-2026-09-24-ancestor-starred-group-count)). -/
inductive CheckedGroupCountOperand (model : FlatModel) where
  | fixed (reference : ResolvedGroupReference)
  | starred (source : CheckedStarredGroupSource model)
  | starredPresence (source : CheckedStarredGroupPresenceSource model)

namespace CheckedGroupCountOperand

/-- The group this operand counts over, whichever form it takes. -/
def groupPath (operand : CheckedGroupCountOperand model) : GroupPath :=
  match operand with
  | .fixed reference => reference.path
  | .starred source => source.group.path
  | .starredPresence source => source.groupPath

/-- Repeatable levels the enclosing evaluation must bind, the same rule `CheckedEntityGroupSource`
    states for its identical three shapes: a fixed group's bound scope, and for either starred shape
    the levels above its first star. -/
def bindingScope (operand : CheckedGroupCountOperand model) : List RepeatableLevel :=
  match operand with
  | .fixed reference => reference.boundRepeatableScope
  | .starred source => source.path.bindingScope
  | .starredPresence source => source.path.bindingScope

/-- Whether the operand's group subtree contains the computed target, which is the self-reference
    gate every group-valued operand shares. -/
def referencesField (operand : CheckedGroupCountOperand model)
    (model' : FlatModel) (field : FieldId) : Bool :=
  match operand with
  | .fixed reference => reference.referencesField model' field
  | .starred _ | .starredPresence _ =>
      match model'.lookupUniqueId field with
      | .ok declaration => operand.groupPath.isPrefixOf declaration.groupPath
      | .error _ => false

/-- Whether the operand names a root group, which every group-count carrier refuses beside another
    operand; the validation carrier admits a lone starred repeatable root. A starred operand's own
    group path carries the same rule as a fixed reference's. -/
def isRoot (operand : CheckedGroupCountOperand model) : Bool :=
  match operand with
  | .fixed reference => reference.isRoot
  | .starred _ | .starredPresence _ => operand.groupPath.length == 1

/-- Whether a validation list passes the root gate: a root beside another operand is refused, while a
    lone operand is judged by arity alone, so a lone starred repeatable root is admitted and counts the
    root's rows ([FC11 capture](../../docs/sources/kernel-31-calibration-probes.md#src-fc11-fillability-entities)). -/
def admittedRoots : List (CheckedGroupCountOperand model) → Bool
  | [_] => true
  | operands => !operands.any isRoot

/-- One slot for a fixed group, and the product of reopened capacities for either starred terminal form (spec/10 §4.1). An absent finite capacity leaves the count without a known extent; it does not invent a bound. -/
@[no_expose] def declaredExtent? (operand : CheckedGroupCountOperand model) : Option Nat :=
  match operand with
  | .fixed _ => some 1
  | .starred source => groupCountDeclaredExtent? source.path
  | .starredPresence source => groupCountDeclaredExtent? source.path

/-- Whether a list's length passes the count's arity law in this carrier: a lone operand is
    admitted when it carries a star, the arity class belonging to a lone fixed operand only. A lone
    starred repeatable terminal counts its in-capacity rows, the quantity
    `CheckedStarredGroupSource.numberOfFilledGroupsOperand?` reads, measured on the
    [Fill_DM ladder](../../docs/sources/group-list-and-capacity-probes.md#src-starred-group-quantifier-capacity). -/
def admittedArity : List (CheckedGroupCountOperand model) → Bool
  | [.fixed _] => false
  | operands => !operands.isEmpty

/-- The model certificate a starred member already carries. -/
def modelWellFormed? : List (CheckedGroupCountOperand model) →
    Option (PLift (model.validate.isOk = true))
  | [] => none
  | .starred source :: _ => some ⟨source.modelWellFormed⟩
  | .starredPresence source :: _ => some ⟨source.modelWellFormed⟩
  | .fixed _ :: rest => modelWellFormed? rest

/-- Whether two operands duplicate one another. Containment either way is a duplicate however each
    side is spelled, and equal paths are a duplicate too — except when **both** are starred, which
    the Kernel admits and counts once per position rather than once per group
    ([checkpoint](../../docs/sources/group-list-and-capacity-probes.md#src-group-count-list-extent)). That exception is what makes
    this a containment rule rather than a distinctness rule, and it is measured rather than derived
    from the fixed-only carrier it generalizes. -/
def duplicates (left right : CheckedGroupCountOperand model) : Bool :=
  if left.groupPath == right.groupPath then
    -- A fixed terminal below a starred ancestor shares the exception on the account that the gate
    -- reads a reference's form, a star anywhere on it (peer `kf258`). The computation arm admits that
    -- pair and counts it once per position
    -- ([checkpoint](../../docs/sources/group-list-and-capacity-probes.md#src-ancestor-starred-group-count-computation)); no row
    -- measures it on the validation arm.
    match left, right with
    | .fixed _, _ | _, .fixed _ => true
    | _, _ => false
  else
    left.groupPath.isPrefixOf right.groupPath ||
      right.groupPath.isPrefixOf left.groupPath

/-- The first duplicate pair in authored order, reported as the two group paths the refusal names.
    Equal paths select the Kernel's own equal-operand class and containment its containment class,
    so the caller needs no second scan to tell them apart. -/
def firstDuplicate? : List (CheckedGroupCountOperand model) →
    Option (GroupPath × GroupPath)
  | [] => none
  | first :: rest =>
      match rest.find? (first.duplicates ·) with
      | some other => some (first.groupPath, other.groupPath)
      | none => firstDuplicate? rest

end CheckedGroupCountOperand

namespace CheckedStarredGroupPresenceSource

/-- Recheck the exact model-owned terminal group and shared topology certificate at a generic checked-core boundary. -/
def wellFormedBool (checked : CheckedStarredGroupPresenceSource model)
    (rowGroup : GroupPath) : Bool :=
  checked.declaringGroup == rowGroup && model.validate.isOk &&
    model.hasGroupPath checked.groupPath &&
    !model.repeatableGroups.any (fun group => group.path == checked.groupPath) &&
    checked.path.axes.map (·.level) ==
      model.repeatableScopeForGroupPath checked.groupPath &&
    decide (checked.path.firstStar < checked.path.axes.length) &&
    checked.path.validate.isOk

/-- `wellFormedBool` without rerunning the model check the source proves, as
`A12Kernel.CheckedStarredGroupSource.wellFormedBoolFast` does. -/
def wellFormedBoolFast (checked : CheckedStarredGroupPresenceSource model) (rowGroup : GroupPath) : Bool :=
  checked.declaringGroup == rowGroup &&
    model.hasGroupPath checked.groupPath &&
    !model.repeatableGroups.any (fun group => group.path == checked.groupPath) &&
    checked.path.axes.map (·.level) ==
      model.repeatableScopeForGroupPath checked.groupPath &&
    decide (checked.path.firstStar < checked.path.axes.length) &&
    checked.path.validate.isOk

@[csimp] theorem wellFormedBool_eq_fast : @wellFormedBool = @wellFormedBoolFast := by
  funext model checked rowGroup
  rw [wellFormedBool, wellFormedBoolFast, checked.modelWellFormed, Bool.and_true]

end CheckedStarredGroupPresenceSource

/-- A starred group operand resolves only against a representable declaring group.

    Stated here rather than in a proof module because the guard it reads sits in
    `SurfaceStarGroupPath.resolveBase`, which is private construction detail: exporting that
    definition to state the lemma elsewhere would expose the base walk for no consumer. Every other
    operand kind's guard is already public, so this is the one arm that needs a local statement. -/
theorem elaborateStarredGroupOperandSource_declaringGroupValid
    {model : FlatModel} [FlatModel.Validity model] {declaringGroup : GroupPath} {source : SurfaceStarGroupPath}
    {checked : CheckedStarredGroupOperandSource model}
    (resolved :
      elaborateStarredGroupOperandSource model declaringGroup source = .ok checked) :
    GroupPath.isValid declaringGroup = true := by
  cases hValid : GroupPath.isValid declaringGroup with
  | true => rfl
  | false =>
    rw [elaborateStarredGroupOperandSource] at resolved
    split at resolved
    · cases resolved
    · rw [SurfaceStarGroupPath.resolveBase] at resolved
      simp only [hValid, Bool.not_false, ite_true, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw] at resolved
      cases resolved

end A12Kernel
