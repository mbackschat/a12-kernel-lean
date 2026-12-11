module

public import A12Kernel.Elaboration.ValidationRule.Execution
public import A12Kernel.Elaboration.ValidationRule.PartialExecution

@[expose] public section

/-! # Checked assembly for resolved validation rules

This boundary consumes an existing checked flat or mixed condition and a resolved error entity, a field or a group. Surface rule syntax and authored message templates remain outside it.
-/

namespace A12Kernel

namespace FlatRuleAssemblyError

/-- The reference refusal for either entity kind. -/
def notReferenced : RuleErrorEntity → FlatRuleAssemblyError
  | .field field => .errorFieldNotReferenced field
  | .group path => .groupErrorTarget path .notReferenced

/-- An iterated level no reference to the entity binds. -/
def iterationInvalid : RuleErrorEntity → RepeatableLevel → FlatRuleAssemblyError
  | .field field, level => .errorFieldIterationInvalid field level
  | .group path, level => .groupErrorTarget path (.iterationInvalid level)

end FlatRuleAssemblyError

private def assembleResolvedRule (allowRepeatableOnce : Bool)
    (model : FlatModel)
    (coreOf : CheckedCondition → CoreCondition)
    (referencesEntity : CoreCondition → RuleErrorEntity → Bool)
    (iterationScopeOf : CoreCondition →
      Except ValidationCondition.RuleIterationScopeError
        (Option (List RepeatableLevel)))
    (condition : CheckedCondition)
    (errorEntity : RuleErrorEntity) (errorCode : String)
    (severity : ValidationSeverity)
    (messagePlan : MessageRenderPlan) :
    Except FlatRuleAssemblyError
      (CheckedResolvedRule allowRepeatableOnce model
        CheckedCondition CoreCondition
        coreOf referencesEntity iterationScopeOf) :=
  match hIteration : iterationScopeOf (coreOf condition) with
  | .error error => .error (.iterationScope error)
  | .ok iterationScope =>
    match hPlacement : model.ruleErrorPlacement errorEntity with
    | .error error => .error error
    | .ok placement =>
      if hScope :
          ruleErrorScopeCompatible allowRepeatableOnce
            placement.repeatableScope iterationScope = true then
        if hReferenced :
            referencesEntity (coreOf condition) errorEntity = true then
          .ok {
            condition
            errorEntity
            errorCode
            severity
            messagePlan
            errorPlacement := placement
            errorPlacementOwned := hPlacement
            iterationScope
            iterationScopeOwned := hIteration
            errorEntityScopeCompatible := hScope
            errorEntityReferenced := hReferenced
          }
        else
          .error (.notReferenced errorEntity)
      else
        match iterationScope, errorEntity with
        | none, .field field => .error (.repeatableErrorField field)
        | none, .group path => .error (.groupErrorTarget path .repeatable)
        | some expected, .field field =>
            .error (.iterationScopeMismatch field expected placement.repeatableScope)
        | some expected, .group path =>
            .error (.groupErrorTarget path (.scopeMismatch expected placement.repeatableScope))

/-- Assemble the metadata boundary after condition elaboration. A repeatable error field is rejected before reference membership because this capsule has no row address. -/
@[no_expose] def assembleResolvedFlatRule (model : FlatModel)
    (condition : CheckedFlatCondition model)
    (errorField : FieldId) (errorCode : String)
    (severity : ValidationSeverity)
    (messagePlan : MessageRenderPlan) :
  Except FlatRuleAssemblyError (CheckedResolvedFlatRule model) :=
  assembleResolvedRule false model (fun checked => checked.core)
    FlatCondition.referencesErrorEntity
    (fun _ =>
      (.ok none :
        Except ValidationCondition.RuleIterationScopeError
          (Option (List RepeatableLevel))))
    condition (.field errorField) errorCode severity messagePlan

/-- The condition leaves a rule reporting on a group admits. The [group-target checkpoint](../../docs/sources/key-join-and-parallel-probes.md#src-group-target-nested-join)
measures field and group presence and a starred `Sum`; the other flat and ordered numeric leaves
reuse its first-row read of the unindexed level unmeasured. A custom condition is admitted and fails
when reached ([checkpoint](../../docs/sources/key-join-and-parallel-probes.md#src-k22-group-target-custom-abort)).
A group-list quantifier and a fixed filled-group count are measured reporting on a group they name
([FC11 capture](../../docs/sources/kernel-31-calibration-probes.md#src-fc11-fillability-entities)); a fixed
count is admitted only beside literals, its other numeric reads unmeasured on a group target. A keyed
group's presence is measured outside every repeatable level and over a repeatable group, whose target
reports at row `1` whatever row the key selects
([non-repeatable keyed reads](../../docs/sources/fc3c-index-key-probes.md#src-fc3c-keyed-nonrep), `NKeyG`,
`KR1`, `KR3`). A keyed field's presence is measured over a fixed nomination directly below the root,
reported on that group from the root ([keyed placements](../../docs/sources/fc10b-partial-probes.md#src-fc10b-keyed-placements-forcing),
`PRootFixG`); over a nomination with a repeatable ancestor it is unmeasured and stays refused. -/
private def ValidationConditionLeaf.supportsGroupTarget : ValidationConditionLeaf model → Bool
  | .flat _ | .repeatableFieldPresence _ _ | .groupPresence _ _ | .orderedNumeric _ _
  | .customCondition _ | .groupList _ _ => true
  | .keyedGroupPresence _ source =>
      match source.target with
      | .group _ => true
      | .starredGroup _ | .star _ => false
  | .indexedFieldPresence _ source => (model.repeatableScopeForGroupPath source.group.path).isEmpty
  -- A `CurrentRepetition` coordinate is measured reporting on a group in its subtree, a fixed
  -- group and a repeatable child, beside a guard
  -- ([checkpoint](../../docs/sources/fc4b-nested-probes.md#src-current-repetition-reference), `GFixed`, `GRep`).
  | .numeric _ comparison =>
      let groupCount : NumericValidationAtom → Bool
        | .filledGroupCount _ | .fixedCurrentRepetition _ | .boundCurrentRepetition _ => true
        | _ => false
      comparison.left.allAtoms groupCount && comparison.right.allAtoms groupCount
  | .guardedRootCurrentRepetition _ _ _ | .guardedRepeatableCurrentRepetition _ _ _ => true
  | _ => false

/-- The levels a rule does not iterate because the error field's key selection fixes them
(`levelBindingErrorSelection?`). A group target has none. -/
def RuleErrorEntity.selectionBound (condition : ValidationCondition model) :
    RuleErrorEntity → RepeatableLevel → Bool
  | .field id, level => (condition.levelBindingErrorSelection? id level).isSome
  | .group _, _ => false

/-- Assemble the existing message/error-entity boundary around a checked mixed condition. -/
@[no_expose] def assembleResolvedValidationRuleFor (model : FlatModel) [FlatModel.Validity model]
    (condition : CheckedValidationCondition model)
    (errorEntity : RuleErrorEntity) (errorCode : String)
    (severity : ValidationSeverity)
    (messagePlan : MessageRenderPlan) :
  Except FlatRuleAssemblyError (CheckedResolvedValidationRule model) :=
  let assembledRule := assembleResolvedRule true model (fun checked => checked.core)
    (fun core entity => core.referencesErrorEntity entity)
    ValidationCondition.ordinaryIterationScope
    condition errorEntity errorCode severity messagePlan
  let assembled : Except FlatRuleAssemblyError (CheckedResolvedValidationRule model) :=
    match errorEntity with
    | .field field => assembledRule.bind fun rule =>
        if condition.core.authoredErrorReference? field == some false then
          .error (.errorFieldNotReferenced field)
        else .ok rule
    | .group path =>
        -- A rule reporting on its own group fails the Kernel's build by every spelling, ahead of the
        -- condition's references ([inbound](../../docs/sources/inbound-handbacks.md#inbound-2026-09-26m-error-target-paths)).
        if path == condition.declaringGroup then .error (.groupErrorTarget path .declaringGroup)
        else assembledRule.bind fun rule =>
          -- A nonrepeatable root target referenced by the root's own presence is measured
          -- ([checkpoint](../../docs/sources/key-join-and-parallel-probes.md#src-root-error-target)),
          -- and a repeating root referenced through its own star
          -- ([FC11 capture](../../docs/sources/kernel-31-calibration-probes.md#src-fc11-fillability-entities));
          -- a repeating root's unstarred presence, and a lower target referenced only through the
          -- root, are not.
          let (rootOnly, starredOnly) := condition.core.rootOnlyGroupTargetReference path
          let repeatingRoot := !(model.repeatableScopeForGroupPath path).isEmpty
          let measuredRoot := path.length == 1 && (!repeatingRoot || starredOnly)
          if !condition.core.allLeaves ValidationConditionLeaf.supportsGroupTarget ||
              (rootOnly && !measuredRoot) then
            .error (.groupErrorTarget path .unsupported)
          else .ok rule
  -- The walk's refusal, measured only where the error field binds the level ([inbound](../../docs/sources/inbound-handbacks.md#inbound-2026-09-24c-group-operand-walk)),
  -- and an error field the condition never names ([capture](../../docs/sources/model-structure-and-declaration-probes.md#src-iteration-guard-k04)
  -- rows `o01`–`o03`) answer ahead of the per-level negative-condition gate; other refusals follow it.
  -- A group target's refusals without a class answer first too, claiming no order against the gate.
  match assembled with
  | .error error =>
      match error.unboundLevel? model condition.declaringGroup, error with
      | some unbound, _ => .error unbound
      | none, .errorFieldNotReferenced _ | none, .groupErrorTarget _ .notReferenced
      | none, .groupErrorTarget _ .declaringGroup | none, .groupErrorTarget _ .unknown
      | none, .groupErrorTarget _ .unsupported => .error error
      | none, _ =>
          match negativeLevel? with
          | some level => .error (.negativeConditionInIteration level)
          | none => .error error
  | .ok rule =>
      let errorGroup := rule.errorPlacement.groupPath
      -- With the error field outside the rule group nothing binds a level, the rule group's own
      -- included, so an iterating rule whose error scope matches is refused all the same.
      match rule.iterationScope, WrittenFieldPlacement.of condition.declaringGroup errorGroup with
      | some (level :: _), .outside =>
          let unbound := model.unboundOperandLevel condition.declaringGroup errorGroup level
          .error (match errorEntity with
            | .field field => .unboundOperandLevel field unbound
            | .group path => .groupErrorTarget path (.unbound unbound))
      | _, _ =>
          let innerLevel? := (rule.iterationScope.getD []).find? fun level =>
            (model.repeatableGroupAtLevel? level).any (fun group => group.path.length > 1)
          match errorEntity with
          | .field field =>
              if condition.core.formOnlyErrorReference? field == some true then
                match innerLevel? with
                | some level => .error (.formOnlyIteration field level)
                | none => finish rule
              else finish rule
          | .group _ => finish rule
where
  /-- The level the per-level negative-condition gate refuses, judged at the levels the rule
  iterates outside the error entity's key selection. -/
  negativeLevel? : Option RepeatableLevel :=
    match condition.core.iterationLegality (errorEntity.selectionBound condition.core) with
    | .ok (.invalid level) => some level
    | .ok .legal | .ok (.insufficient _) | .error _ => none
  /-- A group target's own level is not checked: the Kernel judges only the levels above the
  entity ([checkpoint](../../docs/sources/key-join-and-parallel-probes.md#src-group-target-nested-join),
  `group-level` row `t6`). A field target's level bound by its key selection is not iterated
  (`levelBindingErrorSelection?`). -/
  finish (rule : CheckedResolvedValidationRule model) :
      Except FlatRuleAssemblyError (CheckedResolvedValidationRule model) :=
          let selectionBound := errorEntity.selectionBound condition.core
          let unbound? : RepeatableLevel → Bool := match errorEntity with
            | .field field => fun level => condition.core.errorReferenceAt? field level == some false &&
                !selectionBound level
            | .group path => fun level =>
                !rule.errorPlacement.unindexed.contains level &&
                  !condition.core.groupTargetReferenceAt path level
          match (rule.iterationScope.getD []).find? unbound? with
          | some level => .error (.iterationInvalid errorEntity level)
          | none =>
              match negativeLevel? with
              | some level => .error (.negativeConditionInIteration level)
              | none => .ok rule

/-- Assemble a rule reporting on a field. -/
def assembleResolvedValidationRule (model : FlatModel) [FlatModel.Validity model]
    (condition : CheckedValidationCondition model)
    (errorField : FieldId) (errorCode : String)
    (severity : ValidationSeverity)
    (messagePlan : MessageRenderPlan) :
  Except FlatRuleAssemblyError (CheckedResolvedValidationRule model) :=
  assembleResolvedValidationRuleFor model condition (.field errorField) errorCode severity messagePlan

end A12Kernel
