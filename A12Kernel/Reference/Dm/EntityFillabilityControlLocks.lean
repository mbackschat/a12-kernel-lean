module

public import Lean.Data.Json
public meta import Lean.Data.Json
public import A12Kernel.Reference.Dm.ExplainedUnsatControlLocks
public meta import A12Kernel.Reference.Dm.ExplainedUnsatControlLocks

@[expose] public section

/-! # The entity fillability controls (FC11) against retained Kernel rows

[FC11](../../../docs/PLAN.md#q2-full-coverage-programme) extends [Q2-P10](FillabilityControlLocks.lean)'s
question, whether a model accepts a document in which one field is filled, to every group and to the
fields of a repeatable root group. Each is asked of a goal model: the model plus one ERROR goal rule that
fires when the entity has no content. A group has content as `GroupFilled` reads it
([spec/07 §5.1](../../../spec/07-repetition-and-iteration.md#51-group-presence)): an instantiated
repeatable row is content even when empty, while an instantiated non-repeatable group is content only
through a filled field or a row below it. The goal on an entity below a repeatable level counts over the
path starred at every repeatable level, a repeatable root written absolutely as `/P*`, since the relative
`P*` and an iterating `FieldNotFilled` are refused; a root reports on itself from its first subgroup, or,
holding none, on its first field.

The [captures](../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/MANIFEST.sha256)
hold seven models, each goal model and each single removal from a goal model, over documents listing
every content pattern the answers turn on, up to each group's capacity of two rows. Every rule reads only
whether cells are filled and how many rows exist, and a filled value draws no formal finding, so a listed
document stands for every value. Each locked UNSAT subset keeps the rules that reject every content
pattern of the entity: no listed document is needed beyond the forbidding rules' reach, since content
needs a filled field the kept rules forbid or a row they reject. Each model's rows agree with the Kernel's
on both strategies, each goal model is its model plus the goal rule, the reduced models are the lock's
own removals, and every subset is then judged by Lean alone. -/

namespace A12Kernel.Dm.EntityFillabilityControlLocks

open Lean SampleAcceptanceCapture ExplainedUnsatControlLocks

private def parsed (text : String) : Option Json := (parseModelJson text).toOption

/-- Every irreducible conflicting subset of `all` in the goal model under one relation, over the
request's documents. -/
private def judged (modelText requestText : String) (all : List Constraint) (strict : Bool) :
    Option (List (List Constraint)) :=
  explanations ((parsed modelText).getD .null) all ((requestDocuments requestText).getD []) strict

/-- The model-check class Lean refuses the named goal rule with, `none` when Lean admits it. -/
private def refusal (modelText goal : String) : Option String := do
  let dm ← (parsed modelText).bind (readModel · |>.toOption)
  let language ← Language.ofCode? dm.conditionLanguage
  let rule ← dm.rules.find? (·.name == goal)
  match checkValidationRule dm language rule { now := { epochMillis := 0 } } with
  | .ok _ => none
  | .error refusal => some (refusal.detail.takeWhile fun c => c.isUpper || c.isDigit || c == '_').toString

/-- `GBox.json` agrees with the Kernel on every row. -/
example : (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GBox.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-GBox.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-GBox.json")).isSome := by native_decide

/-- `GBox-GoalBox.json`, the model `GBox.json` plus the goal rule `GoalBox`, and each single removal of a
removable rule agree with the Kernel on every row. -/
example :
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GBox-GoalBox.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-GBox-GoalBox.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-GBox-GoalBox.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GBox.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GBox-GoalBox.json")).map (remove · (.rule "GoalBox")) ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GBox-GoalBox-without-rule-FX.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-GBox-GoalBox-without-rule-FX.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-GBox-GoalBox-without-rule-FX.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GBox-GoalBox-without-rule-FX.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GBox-GoalBox.json")).map (remove · (.rule "FX")) ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GBox-GoalBox-without-rule-FY.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-GBox-GoalBox-without-rule-FY.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-GBox-GoalBox-without-rule-FY.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GBox-GoalBox-without-rule-FY.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GBox-GoalBox.json")).map (remove · (.rule "FY")) := by native_decide

/-- `GBox-GoalP.json`, the model `GBox.json` plus the goal rule `GoalP`, and each single removal of a
removable rule agree with the Kernel on every row. -/
example :
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GBox-GoalP.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-GBox-GoalP.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-GBox-GoalP.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GBox.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GBox-GoalP.json")).map (remove · (.rule "GoalP")) ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GBox-GoalP-without-rule-FX.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-GBox-GoalP-without-rule-FX.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-GBox-GoalP-without-rule-FX.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GBox-GoalP-without-rule-FX.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GBox-GoalP.json")).map (remove · (.rule "FX")) ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GBox-GoalP-without-rule-FY.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-GBox-GoalP-without-rule-FY.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-GBox-GoalP-without-rule-FY.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GBox-GoalP-without-rule-FY.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GBox-GoalP.json")).map (remove · (.rule "FY")) := by native_decide

/-- `GRows.json` agrees with the Kernel on every row. -/
example : (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GRows.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-GRows.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-GRows.json")).isSome := by native_decide

/-- `GRows-GoalRows.json`, the model `GRows.json` plus the goal rule `GoalRows`, and each single removal of a
removable rule agree with the Kernel on every row. -/
example :
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GRows-GoalRows.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-GRows-GoalRows.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-GRows-GoalRows.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GRows.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GRows-GoalRows.json")).map (remove · (.rule "GoalRows")) ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GRows-GoalRows-without-rule-RF.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-GRows-GoalRows-without-rule-RF.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-GRows-GoalRows-without-rule-RF.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GRows-GoalRows-without-rule-RF.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GRows-GoalRows.json")).map (remove · (.rule "RF")) ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GRows-GoalRows-without-rule-RAll.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-GRows-GoalRows-without-rule-RAll.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-GRows-GoalRows-without-rule-RAll.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GRows-GoalRows-without-rule-RAll.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GRows-GoalRows.json")).map (remove · (.rule "RAll")) := by native_decide

/-- `GRows-GoalX.json`, the model `GRows.json` plus the goal rule `GoalX`, and each single removal of a
removable rule agree with the Kernel on every row. -/
example :
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GRows-GoalX.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-GRows-GoalX.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-GRows-GoalX.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GRows.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GRows-GoalX.json")).map (remove · (.rule "GoalX")) ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GRows-GoalX-without-rule-RF.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-GRows-GoalX-without-rule-RF.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-GRows-GoalX-without-rule-RF.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GRows-GoalX-without-rule-RF.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GRows-GoalX.json")).map (remove · (.rule "RF")) ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GRows-GoalX-without-rule-RAll.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-GRows-GoalX-without-rule-RAll.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-GRows-GoalX-without-rule-RAll.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GRows-GoalX-without-rule-RAll.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GRows-GoalX.json")).map (remove · (.rule "RAll")) := by native_decide

/-- `GRows-GoalP.json`, the model `GRows.json` plus the goal rule `GoalP`, and each single removal of a
removable rule agree with the Kernel on every row. -/
example :
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GRows-GoalP.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-GRows-GoalP.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-GRows-GoalP.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GRows.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GRows-GoalP.json")).map (remove · (.rule "GoalP")) ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GRows-GoalP-without-rule-RF.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-GRows-GoalP-without-rule-RF.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-GRows-GoalP-without-rule-RF.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GRows-GoalP-without-rule-RF.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GRows-GoalP.json")).map (remove · (.rule "RF")) ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GRows-GoalP-without-rule-RAll.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-GRows-GoalP-without-rule-RAll.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-GRows-GoalP-without-rule-RAll.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GRows-GoalP-without-rule-RAll.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GRows-GoalP.json")).map (remove · (.rule "RAll")) := by native_decide

/-- `GSub.json` agrees with the Kernel on every row. -/
example : (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GSub.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-GSub.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-GSub.json")).isSome := by native_decide

/-- `GSub-GoalSub.json`, the model `GSub.json` plus the goal rule `GoalSub`, and each single removal of a
removable rule agree with the Kernel on every row. -/
example :
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GSub-GoalSub.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-GSub-GoalSub.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-GSub-GoalSub.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GSub.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GSub-GoalSub.json")).map (remove · (.rule "GoalSub")) ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GSub-GoalSub-without-rule-FX.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-GSub-GoalSub-without-rule-FX.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-GSub-GoalSub-without-rule-FX.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GSub-GoalSub-without-rule-FX.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GSub-GoalSub.json")).map (remove · (.rule "FX")) := by native_decide

/-- `RRoot.json` agrees with the Kernel on every row. -/
example : (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RRoot.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-RRoot.json")).isSome := by native_decide

/-- `RRoot-GoalE.json`, the model `RRoot.json` plus the goal rule `GoalE`, and each single removal of a
removable rule agree with the Kernel on every row. -/
example :
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalE.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RRoot-GoalE.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-RRoot-GoalE.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalE.json")).map (remove · (.rule "GoalE")) ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalE-without-rule-ForbidF.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RRoot-GoalE-without-rule-ForbidF.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-RRoot-GoalE-without-rule-ForbidF.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalE-without-rule-ForbidF.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalE.json")).map (remove · (.rule "ForbidF")) ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalE-without-rule-ForbidX.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RRoot-GoalE-without-rule-ForbidX.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-RRoot-GoalE-without-rule-ForbidX.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalE-without-rule-ForbidX.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalE.json")).map (remove · (.rule "ForbidX")) ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalE-without-rule-TwoE.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RRoot-GoalE-without-rule-TwoE.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-RRoot-GoalE-without-rule-TwoE.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalE-without-rule-TwoE.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalE.json")).map (remove · (.rule "TwoE")) := by native_decide

/-- `RRoot-GoalF.json`, the model `RRoot.json` plus the goal rule `GoalF`, and each single removal of a
removable rule agree with the Kernel on every row. -/
example :
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalF.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RRoot-GoalF.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-RRoot-GoalF.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalF.json")).map (remove · (.rule "GoalF")) ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalF-without-rule-ForbidF.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RRoot-GoalF-without-rule-ForbidF.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-RRoot-GoalF-without-rule-ForbidF.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalF-without-rule-ForbidF.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalF.json")).map (remove · (.rule "ForbidF")) ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalF-without-rule-ForbidX.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RRoot-GoalF-without-rule-ForbidX.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-RRoot-GoalF-without-rule-ForbidX.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalF-without-rule-ForbidX.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalF.json")).map (remove · (.rule "ForbidX")) ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalF-without-rule-TwoE.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RRoot-GoalF-without-rule-TwoE.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-RRoot-GoalF-without-rule-TwoE.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalF-without-rule-TwoE.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalF.json")).map (remove · (.rule "TwoE")) := by native_decide

/-- `RRoot-GoalSub.json`, the model `RRoot.json` plus the goal rule `GoalSub`, and each single removal of a
removable rule agree with the Kernel on every row. -/
example :
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalSub.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RRoot-GoalSub.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-RRoot-GoalSub.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalSub.json")).map (remove · (.rule "GoalSub")) ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalSub-without-rule-ForbidF.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RRoot-GoalSub-without-rule-ForbidF.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-RRoot-GoalSub-without-rule-ForbidF.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalSub-without-rule-ForbidF.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalSub.json")).map (remove · (.rule "ForbidF")) ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalSub-without-rule-ForbidX.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RRoot-GoalSub-without-rule-ForbidX.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-RRoot-GoalSub-without-rule-ForbidX.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalSub-without-rule-ForbidX.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalSub.json")).map (remove · (.rule "ForbidX")) ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalSub-without-rule-TwoE.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RRoot-GoalSub-without-rule-TwoE.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-RRoot-GoalSub-without-rule-TwoE.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalSub-without-rule-TwoE.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalSub.json")).map (remove · (.rule "TwoE")) := by native_decide

/-- `RRoot-GoalP.json`, the model `RRoot.json` plus the goal rule `GoalP`, and each single removal of a
removable rule agree with the Kernel on every row. -/
example :
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalP.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RRoot-GoalP.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-RRoot-GoalP.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalP.json")).map (remove · (.rule "GoalP")) ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalP-without-rule-ForbidF.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RRoot-GoalP-without-rule-ForbidF.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-RRoot-GoalP-without-rule-ForbidF.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalP-without-rule-ForbidF.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalP.json")).map (remove · (.rule "ForbidF")) ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalP-without-rule-ForbidX.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RRoot-GoalP-without-rule-ForbidX.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-RRoot-GoalP-without-rule-ForbidX.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalP-without-rule-ForbidX.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalP.json")).map (remove · (.rule "ForbidX")) ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalP-without-rule-TwoE.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RRoot-GoalP-without-rule-TwoE.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-RRoot-GoalP-without-rule-TwoE.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalP-without-rule-TwoE.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalP.json")).map (remove · (.rule "TwoE")) := by native_decide

/-- `RNone.json` agrees with the Kernel on every row. -/
example : (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RNone.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RNone.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-RNone.json")).isSome := by native_decide

/-- `RNone-GoalP.json`, the model `RNone.json` plus the goal rule `GoalP`, and each single removal of a
removable rule agree with the Kernel on every row. -/
example :
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RNone-GoalP.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RNone-GoalP.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-RNone-GoalP.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RNone.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RNone-GoalP.json")).map (remove · (.rule "GoalP")) ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RNone-GoalP-without-rule-ForbidE.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RNone-GoalP-without-rule-ForbidE.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-RNone-GoalP-without-rule-ForbidE.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RNone-GoalP-without-rule-ForbidE.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RNone-GoalP.json")).map (remove · (.rule "ForbidE")) ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RNone-GoalP-without-rule-AllE.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RNone-GoalP-without-rule-AllE.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-RNone-GoalP-without-rule-AllE.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RNone-GoalP-without-rule-AllE.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RNone-GoalP.json")).map (remove · (.rule "AllE")) := by native_decide

/-- `RNone-GoalY.json`, the model `RNone.json` plus the goal rule `GoalY`, and each single removal of a
removable rule agree with the Kernel on every row. -/
example :
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RNone-GoalY.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RNone-GoalY.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-RNone-GoalY.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RNone.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RNone-GoalY.json")).map (remove · (.rule "GoalY")) ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RNone-GoalY-without-rule-ForbidE.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RNone-GoalY-without-rule-ForbidE.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-RNone-GoalY-without-rule-ForbidE.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RNone-GoalY-without-rule-ForbidE.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RNone-GoalY.json")).map (remove · (.rule "ForbidE")) ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RNone-GoalY-without-rule-AllE.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RNone-GoalY-without-rule-AllE.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-RNone-GoalY-without-rule-AllE.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RNone-GoalY-without-rule-AllE.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RNone-GoalY.json")).map (remove · (.rule "AllE")) := by native_decide

/-- `RNone-GoalRows.json`, the model `RNone.json` plus the goal rule `GoalRows`, and each single removal of a
removable rule agree with the Kernel on every row. -/
example :
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RNone-GoalRows.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RNone-GoalRows.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-RNone-GoalRows.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RNone.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RNone-GoalRows.json")).map (remove · (.rule "GoalRows")) ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RNone-GoalRows-without-rule-ForbidE.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RNone-GoalRows-without-rule-ForbidE.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-RNone-GoalRows-without-rule-ForbidE.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RNone-GoalRows-without-rule-ForbidE.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RNone-GoalRows.json")).map (remove · (.rule "ForbidE")) ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RNone-GoalRows-without-rule-AllE.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RNone-GoalRows-without-rule-AllE.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-RNone-GoalRows-without-rule-AllE.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RNone-GoalRows-without-rule-AllE.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RNone-GoalRows.json")).map (remove · (.rule "AllE")) := by native_decide

/-- `FRoot.json` agrees with the Kernel on every row. -/
example : (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/FRoot.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-FRoot.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-FRoot.json")).isSome := by native_decide

/-- `FRoot-GoalP.json`, the model `FRoot.json` plus the goal rule `GoalP`, and each single removal of a
removable rule agree with the Kernel on every row. -/
example :
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/FRoot-GoalP.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-FRoot-GoalP.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-FRoot-GoalP.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/FRoot.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/FRoot-GoalP.json")).map (remove · (.rule "GoalP")) ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/FRoot-GoalP-without-rule-FE.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-FRoot-GoalP-without-rule-FE.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-FRoot-GoalP-without-rule-FE.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/FRoot-GoalP-without-rule-FE.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/FRoot-GoalP.json")).map (remove · (.rule "FE")) ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/FRoot-GoalP-without-rule-FF.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-FRoot-GoalP-without-rule-FF.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-FRoot-GoalP-without-rule-FF.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/FRoot-GoalP-without-rule-FF.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/FRoot-GoalP.json")).map (remove · (.rule "FF")) := by native_decide

/-- `RFlat.json` agrees with the Kernel on every row. -/
example : (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RFlat.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RFlat.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-RFlat.json")).isSome := by native_decide

/-- `RFlat-GoalP.json`, the model `RFlat.json` plus the goal rule `GoalP`, and each single removal of a
removable rule agree with the Kernel on every row. -/
example :
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RFlat-GoalP.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RFlat-GoalP.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-RFlat-GoalP.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RFlat.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RFlat-GoalP.json")).map (remove · (.rule "GoalP")) ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RFlat-GoalP-without-rule-ForbidE.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RFlat-GoalP-without-rule-ForbidE.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-RFlat-GoalP-without-rule-ForbidE.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RFlat-GoalP-without-rule-ForbidE.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RFlat-GoalP.json")).map (remove · (.rule "ForbidE")) ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RFlat-GoalP-without-rule-AllE.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RFlat-GoalP-without-rule-AllE.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-RFlat-GoalP-without-rule-AllE.json")).isSome ∧
    parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RFlat-GoalP-without-rule-AllE.json") ==
      (parsed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RFlat-GoalP.json")).map (remove · (.rule "AllE")) := by native_decide

/-- A non-repeatable group is filled only through its fields, so `Box` can never be filled while both its fields are forbidden. -/
example : [true, false].all (fun strict =>
    judged (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GBox-GoalBox.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-GBox-GoalBox.json")
      [.rule "FX", .rule "FY"] strict == some [[.rule "FX", .rule "FY"]]) = true := by native_decide
/-- An instantiated but empty `Box` is no content: its goal fires and the document is rejected. -/
example : ((agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GBox-GoalBox.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-GBox-GoalBox.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-GBox-GoalBox.json")).bind (·[2]?)) == some (false, false) := by native_decide
/-- The root `P` holds nothing but `Box`, so it can never be filled either, its goal reporting on the root from `Box`. -/
example : [true, false].all (fun strict =>
    judged (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GBox-GoalP.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-GBox-GoalP.json")
      [.rule "FX", .rule "FY"] strict == some [[.rule "FX", .rule "FY"]]) = true := by native_decide
/-- Every row must hold `X` and `X` is forbidden, so no row of `Rows` can exist, explained by both rules. -/
example : [true, false].all (fun strict =>
    judged (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GRows-GoalRows.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-GRows-GoalRows.json")
      [.rule "RF", .rule "RAll"] strict == some [[.rule "RF", .rule "RAll"]]) = true := by native_decide
/-- Without `RAll` an empty row is accepted: a created-but-empty row is content, so a goal asking for a filled field answers `Rows` wrongly. -/
example : ((agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GRows-GoalRows-without-rule-RAll.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-GRows-GoalRows-without-rule-RAll.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-GRows-GoalRows-without-rule-RAll.json")).bind (·[3]?)) == some (true, true) := by native_decide
/-- `X` can never be filled, explained by its forbidding rule alone, while `Rows` needs `RAll` as well. -/
example : [true, false].all (fun strict =>
    judged (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GRows-GoalX.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-GRows-GoalX.json")
      [.rule "RF", .rule "RAll"] strict == some [[.rule "RF"]]) = true := by native_decide
/-- The root `P`, whose only content is a row of `Rows`, reports on itself from that repeatable subgroup and has the same explanation. -/
example : [true, false].all (fun strict =>
    judged (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GRows-GoalP.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-GRows-GoalP.json")
      [.rule "RF", .rule "RAll"] strict == some [[.rule "RF", .rule "RAll"]]) = true := by native_decide
/-- A non-repeatable group below a repeatable row is asked over every row, and `Sub` can never be filled while its only field is forbidden. -/
example : [true, false].all (fun strict =>
    judged (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GSub-GoalSub.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-GSub-GoalSub.json")
      [.rule "FX"] strict == some [[.rule "FX"]]) = true := by native_decide
/-- An instantiated but empty `Sub` in a row is no content. -/
example : ((agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GSub-GoalSub.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-GSub-GoalSub.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-GSub-GoalSub.json")).bind (·[3]?)) == some (false, false) := by native_decide
/-- A field of a repeatable root is filled beside a second row, so the goal reads every row of the root. -/
example : [true, false].all (fun strict =>
    judged (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalE.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RRoot-GoalE.json")
      [.rule "ForbidF", .rule "ForbidX", .rule "TwoE"] strict == some []) = true := by native_decide
/-- One row filling `E` is rejected by `TwoE`. -/
example : ((agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalE.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RRoot-GoalE.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-RRoot-GoalE.json")).bind (·[3]?)) == some (false, false) := by native_decide
/-- Two rows, the first filling `E`, are accepted, so capping a repeatable root at one row answers `E` wrongly. -/
example : ((agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalE.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RRoot-GoalE.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-RRoot-GoalE.json")).bind (·[8]?)) == some (true, true) := by native_decide
/-- `F` is forbidden in every row of the root. -/
example : [true, false].all (fun strict =>
    judged (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalF.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RRoot-GoalF.json")
      [.rule "ForbidF", .rule "ForbidX", .rule "TwoE"] strict == some [[.rule "ForbidF"]]) = true := by native_decide
/-- A non-repeatable group of a repeatable root can never be filled while its only field is forbidden. -/
example : [true, false].all (fun strict =>
    judged (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalSub.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RRoot-GoalSub.json")
      [.rule "ForbidF", .rule "ForbidX", .rule "TwoE"] strict == some [[.rule "ForbidX"]]) = true := by native_decide
/-- The repeatable root itself is filled by one empty row. -/
example : [true, false].all (fun strict =>
    judged (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalP.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RRoot-GoalP.json")
      [.rule "ForbidF", .rule "ForbidX", .rule "TwoE"] strict == some []) = true := by native_decide
/-- One empty row of the root is accepted. -/
example : ((agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalP.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RRoot-GoalP.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-RRoot-GoalP.json")).bind (·[2]?)) == some (true, true) := by native_decide
/-- Every row of the root must hold the forbidden `E`, so no row exists, its goal reporting on the root from the repeatable `Rows`. -/
example : [true, false].all (fun strict =>
    judged (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RNone-GoalP.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RNone-GoalP.json")
      [.rule "ForbidE", .rule "AllE"] strict == some [[.rule "ForbidE", .rule "AllE"]]) = true := by native_decide
/-- A field two repeatable levels down, below a root no row of which exists, is counted over both stars. -/
example : [true, false].all (fun strict =>
    judged (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RNone-GoalY.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RNone-GoalY.json")
      [.rule "ForbidE", .rule "AllE"] strict == some [[.rule "ForbidE", .rule "AllE"]]) = true := by native_decide
/-- A repeatable group below a repeatable root is counted over both stars. -/
example : [true, false].all (fun strict =>
    judged (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RNone-GoalRows.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RNone-GoalRows.json")
      [.rule "ForbidE", .rule "AllE"] strict == some [[.rule "ForbidE", .rule "AllE"]]) = true := by native_decide
/-- A root holding no subgroup reports on its first field, and has content only through its fields. -/
example : [true, false].all (fun strict =>
    judged (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/FRoot-GoalP.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-FRoot-GoalP.json")
      [.rule "FE", .rule "FF"] strict == some [[.rule "FE", .rule "FF"]]) = true := by native_decide
/-- A repeatable root holding no subgroup reports on its first field and counts its rows. -/
example : [true, false].all (fun strict =>
    judged (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RFlat-GoalP.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-RFlat-GoalP.json")
      [.rule "ForbidE", .rule "AllE"] strict == some [[.rule "ForbidE", .rule "AllE"]]) = true := by native_decide
/-- `FieldNotFilled(E)` in a repeatable root iterates the root and can fire on an unfilled row; the Kernel's model check refuses it with this class, and so does Lean. -/
example : refusal (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalEUnstarred.json") "GoalE" == some "MVK_NEG_CONDITION_IN_ITERATION" := by native_decide
/-- The root starred relatively, `NumberOfFilledFields(P*/E)`, names no entity; the Kernel refuses it with this class, and so does Lean. -/
example : refusal (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/RRoot-GoalERelative.json") "GoalE" == some "MVK_INVALID_ENTITY" := by native_decide
/-- One unstarred group is below `NumberOfFilledGroups`' arity; the Kernel refuses it with this class, and so does Lean. -/
example : refusal (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/GBox-GoalPCount.json") "GoalP" == some "MVK_PARAMSIZE_INVALIDGN" := by native_decide

/-- A group operand references a group error target it names or contains, fixed or starred, under a
group-list quantifier and under a filled-group count alike, and a repeatable root target is referenced
through its own star: each such rule is admitted and agrees with the Kernel on every row. -/
example :
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/T1.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-T1.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-T1.json")).isSome ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/T2.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-T2.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-T2.json")).isSome ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/T4.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-T4.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-T4.json")).isSome ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/T5.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-T5.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-T5.json")).isSome ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/T6.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-T6.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-T6.json")).isSome ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/T7.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-T7.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-T7.json")).isSome ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/T8.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-T8.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-T8.json")).isSome ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/T9.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-T9.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-T9.json")).isSome ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/T10.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-T10.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-T10.json")).isSome ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/T12.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-T12.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-T12.json")).isSome := by native_decide

/-- A group inside the target does not reference it, and a starred count of another group beside a field
read does not either; the Kernel refuses both with the reference class, and so does Lean. -/
example : refusal (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/T3.json") "G" == some "MVK_ERROR_FIELD_NOT_REFERENCED" ∧
    refusal (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/T11.json") "G" == some "MVK_ERROR_FIELD_NOT_REFERENCED" := by native_decide

/-- One fixed field under `NoFieldFilled` or `AtLeastOneFieldFilled`, which a root holding no subgroup
and a single field would report through, and one starred field under each of the seven field-fill
quantifiers are admitted and agree with the Kernel on every row. -/
example :
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/ANoFieldFilled.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-ANoFieldFilled.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-ANoFieldFilled.json")).isSome ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/AAtLeastOneFieldFilled.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-AAtLeastOneFieldFilled.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-AAtLeastOneFieldFilled.json")).isSome ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/SAllFieldsFilled.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-SAllFieldsFilled.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-SAllFieldsFilled.json")).isSome ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/SNoFieldFilled.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-SNoFieldFilled.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-SNoFieldFilled.json")).isSome ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/SAtLeastOneFieldFilled.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-SAtLeastOneFieldFilled.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-SAtLeastOneFieldFilled.json")).isSome ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/SMoreThanOneFieldFilled.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-SMoreThanOneFieldFilled.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-SMoreThanOneFieldFilled.json")).isSome ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/SNotExactlyOneFieldFilled.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-SNotExactlyOneFieldFilled.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-SNotExactlyOneFieldFilled.json")).isSome ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/SNotAllFieldsFilled.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-SNotAllFieldsFilled.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-SNotAllFieldsFilled.json")).isSome ∧
    (agreed (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/SFieldsNotCollectivelyFilled.json") (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/request-SFieldsNotCollectivelyFilled.json")
      (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/artifact-SFieldsNotCollectivelyFilled.json")).isSome := by native_decide

/-- One fixed field under the other five field-fill quantifiers is below their arity; the Kernel
refuses each with the arity class, and so does Lean. -/
example :
    refusal (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/AAllFieldsFilled.json") "G" == some "MVK_PARAMSIZE_INVALIDN" ∧
    refusal (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/AMoreThanOneFieldFilled.json") "G" == some "MVK_PARAMSIZE_INVALIDN" ∧
    refusal (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/ANotExactlyOneFieldFilled.json") "G" == some "MVK_PARAMSIZE_INVALIDN" ∧
    refusal (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/ANotAllFieldsFilled.json") "G" == some "MVK_PARAMSIZE_INVALIDN" ∧
    refusal (include_str "../../../evidence/kernel-31.3.1/captures/fc11-fillability-entities-2026-11-15/AFieldsNotCollectivelyFilled.json") "G" == some "MVK_PARAMSIZE_INVALIDN" := by native_decide

end A12Kernel.Dm.EntityFillabilityControlLocks
