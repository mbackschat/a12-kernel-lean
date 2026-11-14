module

public import A12Kernel.Elaboration.ValidationRuleGroupOperand
public meta import A12Kernel.Elaboration.ValidationRuleGroupOperand
public import A12Kernel.Elaboration.SemanticIndex
public meta import A12Kernel.Elaboration.SemanticIndex

@[expose] public section

/-! # Rule-owned unstarred repeatable group diagnostic matrix -/

namespace A12Kernel.Conformance.ValidationRule.GroupOperandDiagnostic

open A12Kernel

private def unsigned : NumField := { scale := 0, signed := false }

private def model : FlatModel :=
  { fields := [
      { id := 1, groupPath := ["Shipment"], name := "TrackingCode",
        policy := { kind := .number unsigned } },
      { id := 2, groupPath := ["Shipment", "Destination"], name := "City",
        policy := { kind := .number unsigned } },
      { id := 3, groupPath := ["Shipment", "Parcels"], name := "Label",
        policy := { kind := .number unsigned }, repeatableScope := [10] }]
    repeatableGroups := [{ level := 10, path := ["Shipment", "Parcels"] }] }

private def nestedModel : FlatModel :=
  { fields := [
      { id := 3, groupPath := ["Shipment", "Parcels"], name := "Label",
        policy := { kind := .number unsigned }, repeatableScope := [10] },
      { id := 4, groupPath := ["Shipment", "Parcels", "Items"], name := "Code",
        policy := { kind := .number unsigned }, repeatableScope := [10, 20] }]
    repeatableGroups := [
      { level := 10, path := ["Shipment", "Parcels"] },
      { level := 20, path := ["Shipment", "Parcels", "Items"] }] }

private def fixedDescendantModel : FlatModel :=
  { model with fields :=
      { id := 4, groupPath := ["Shipment", "Parcels", "Details"],
        name := "Code", policy := { kind := .number unsigned },
        repeatableScope := [10] } :: model.fields }

private def disjointRootModel : FlatModel :=
  { model with fields :=
      { id := 7, groupPath := ["Carrier"], name := "Name",
        policy := { kind := .number unsigned } } :: model.fields }

private def fixedAncestorModel : FlatModel :=
  { fields := [
      { id := 5, groupPath := ["Shipment", "Container"], name := "Name",
        policy := { kind := .number unsigned } },
      { id := 6, groupPath := ["Shipment", "Container", "Parcels"],
        name := "Label", policy := { kind := .number unsigned },
        repeatableScope := [30] }]
    repeatableGroups := [{
      level := 30, path := ["Shipment", "Container", "Parcels"] }] }

private def repeatableRootModel : FlatModel :=
  { fields := [
      { id := 8, groupPath := ["Parcels"], name := "Label",
        policy := { kind := .number unsigned }, repeatableScope := [40] },
      { id := 9, groupPath := ["Destination", "Office"], name := "Name",
        policy := { kind := .number unsigned } }]
    repeatableGroups := [{ level := 40, path := ["Parcels"] }] }

private def skuDecl : FlatFieldDecl := {
  id := 10
  groupPath := ["Shipment", "Parcels"]
  name := "Sku"
  policy := { kind := .string }
  repeatableScope := [10]
}

private def semanticIndexModel : FlatModel := {
  fields := skuDecl :: model.fields
  repeatableGroups := [{
    level := 10
    path := ["Shipment", "Parcels"]
    indexField := some skuDecl.id }]
}

private def group (groups : GroupPath) : SurfaceGroupReference :=
  .path { base := .absolute, groups }

private def groupOperand (groups : GroupPath) : SurfaceGroupListOperand :=
  .group (group groups)

private def ruleGroup : SurfaceGroupReference := .ruleGroup false

private def groupFilled (rowGroup : GroupPath) (errorField : FieldId) :=
  projectGroupFilledRuleAdmission model rowGroup errorField
    (group ["Shipment", "Parcels"])

private def groupList (rowGroup : GroupPath) (errorField : FieldId)
    (operator : GroupFillQuantifier) (operands : List SurfaceGroupListOperand) :=
  projectGroupListRuleAdmission model rowGroup errorField operator operands

private def groupCount (rowGroup : GroupPath) (errorField : FieldId)
    (groups : List SurfaceGroupReference) :=
  projectFilledGroupCountGreaterZeroRuleAdmission
    model rowGroup errorField groups

private def indexedGroupCountUse : SurfaceFilledGroupCountSemanticIndexUse := {
  group := { base := .absolute, groups := ["Shipment", "Parcels"] }
  token := "SKU-1"
}

private def indexedGroupCountAdmission : RuleGroupOperandStaticAdmission :=
  projectFilledGroupCountSemanticIndexRuleAdmission semanticIndexModel ["Shipment"] 1
    indexedGroupCountUse

private def indexedGroupCountCode? : Option String :=
  match indexedGroupCountAdmission with
  | .rejected diagnostic => some diagnostic.kernelCode
  | .admitted | .unmapped => none

private def indexedGroupSelection? :
    Option (CheckedTextSemanticIndexGroupSelection semanticIndexModel) :=
  (elaborateTextSemanticIndexGroupSelection semanticIndexModel ["Shipment"]
    indexedGroupCountUse.group indexedGroupCountUse.token).toOption

private def alternateGroupSelection? :
    Option (CheckedTextSemanticIndexGroupSelection semanticIndexModel) :=
  (elaborateTextSemanticIndexGroupSelection semanticIndexModel ["Shipment"]
    indexedGroupCountUse.group "SKU-2").toOption

/- The error field is the sole moving discriminator for the same ordinary group reference. -/
example :
    groupFilled ["Shipment"] 1 =
        .rejected .noWildcard ∧
      groupFilled ["Shipment"] 3 = .admitted := by
  native_decide

/- The semantic index is independently valid and retained, while this exact sole filled-group count
carrier refuses it by carrier identity rather than by losing the group, index declaration, or key. -/
example : (indexedGroupCountAdmission, indexedGroupCountCode?,
    indexedGroupSelection?.map fun checked =>
      (checked.groupPath, checked.selection.indexDeclaration,
        checked.selection.key)) =
    (.rejected .semanticIndexNotAllowed, some "MVK_SEMANTIC_INDEX_NOT_ALLOWED",
      some (["Shipment", "Parcels"], skuDecl,
        .literal (.text "SKU-1"))) := by
  native_decide

/- The shared selector retains its caller's token rather than specializing the exact Kernel row's
`SKU-1`; this is an internal identity guard, not wider carrier correspondence. -/
example : alternateGroupSelection?.map (fun checked => checked.selection.key) =
    some (.literal (.text "SKU-2")) := by
  native_decide

/- An unindexed group stays unmapped on this indexed projector, while the inside-error-field locus
draws the carrier's own refusal as the outside one does
([checkpoint](../../../docs/sources/group-list-and-capacity-probes.md#src-walk-batch-reading-scope)). -/
example :
    projectFilledGroupCountSemanticIndexRuleAdmission model ["Shipment"] 1
        indexedGroupCountUse = .unmapped ∧
      projectFilledGroupCountSemanticIndexRuleAdmission semanticIndexModel ["Shipment"] 3
        indexedGroupCountUse = .rejected .semanticIndexNotAllowed := by
  native_decide

/- The exact positive quantifier shapes follow the same locus rule. -/
example :
    groupList ["Shipment"] 1 .allGroupsFilled [
        groupOperand ["Shipment", "Parcels"],
        groupOperand ["Shipment", "Destination"]] =
      .rejected .noWildcard ∧
    groupList ["Shipment"] 3 .allGroupsFilled [
        groupOperand ["Shipment", "Parcels"],
        groupOperand ["Shipment", "Destination"]] = .admitted ∧
    groupList ["Shipment"] 1 .atLeastOneGroupFilled [
        groupOperand ["Shipment", "Parcels"]] =
      .rejected .noWildcard ∧
    groupList ["Shipment"] 3 .atLeastOneGroupFilled [
        groupOperand ["Shipment", "Parcels"]] = .admitted := by
  native_decide

/- Outside the repeated group the walk's placement names the class: with `Parcels` index-keyed, an
   error field in `Destination` beside it draws the index class on every measured shape, and the root
   `TrackingCode`, above it, the missing star
   ([inbound](../../../docs/sources/inbound-handbacks.md#inbound-2026-09-24d-star-containment)). -/
example :
    let shapes (errorField : FieldId) : List RuleGroupOperandStaticAdmission :=
      [projectGroupFilledRuleAdmission semanticIndexModel ["Shipment"] errorField
          (group ["Shipment", "Parcels"]),
        projectGroupListRuleAdmission semanticIndexModel ["Shipment"] errorField
          .atLeastOneGroupFilled [groupOperand ["Shipment", "Parcels"]],
        projectGroupListRuleAdmission semanticIndexModel ["Shipment"] errorField .allGroupsFilled
          [groupOperand ["Shipment", "Parcels"], groupOperand ["Shipment", "Destination"]],
        projectFilledGroupCountGreaterZeroRuleAdmission semanticIndexModel ["Shipment"] errorField
          [group ["Shipment", "Parcels"]]]
    shapes 2 = List.replicate 4 (.rejected .errorFieldNoIndex) ∧
      shapes 1 = List.replicate 4 (.rejected .noWildcard) := by
  native_decide

/- Count multiplicity and the iteration gate remain distinct after the same locus is bound. -/
example :
    groupCount ["Shipment"] 1 [group ["Shipment", "Parcels"]] =
        .rejected .noWildcard ∧
      groupCount ["Shipment"] 3 [group ["Shipment", "Parcels"]] =
        .rejected .paramSizeInvalidGN ∧
      groupCount ["Shipment"] 1 [
          group ["Shipment", "Parcels"],
          group ["Shipment", "Destination"]] =
        .rejected .noWildcard ∧
      groupCount ["Shipment"] 3 [
          group ["Shipment", "Parcels"],
          group ["Shipment", "Destination"]] =
        .rejected .negativeConditionInIteration := by
  native_decide

/- Moving the rule group to the repeated group does not replace the error-locus discriminator. -/
example :
    groupCount ["Shipment", "Parcels"] 3 [
        group ["Shipment", "Parcels"]] =
      .rejected .paramSizeInvalidGN ∧
    groupList ["Shipment", "Parcels"] 3 .atLeastOneGroupFilled [
        groupOperand ["Shipment", "Parcels"]] = .admitted := by
  native_decide

/- Unmeasured carrier, operand-order, and nested-profile generalizations remain explicit. -/
example :
    groupList ["Shipment"] 3 .notAllGroupsFilled [
        groupOperand ["Shipment", "Parcels"],
        groupOperand ["Shipment", "Destination"]] = .unmapped ∧
    groupList ["Shipment"] 3 .allGroupsFilled [
        groupOperand ["Shipment", "Destination"],
        groupOperand ["Shipment", "Parcels"]] = .unmapped := by
  native_decide

/- A fixed descendant shares the measured level but is not the repeatable group operand measured by the matrix. -/
example :
    projectGroupFilledRuleAdmission fixedDescendantModel ["Shipment"] 4
        (group ["Shipment", "Parcels", "Details"]) = .unmapped ∧
      projectGroupListRuleAdmission fixedDescendantModel ["Shipment"] 4
        .atLeastOneGroupFilled [
          groupOperand ["Shipment", "Parcels", "Details"]] = .unmapped ∧
      projectFilledGroupCountGreaterZeroRuleAdmission
        fixedDescendantModel ["Shipment"] 4 [
          group ["Shipment", "Parcels", "Details"]] = .unmapped := by
  native_decide

/- A repeatable root is a separate unmeasured shape, even though it owns exactly one level. -/
example :
    projectGroupFilledRuleAdmission repeatableRootModel ["Parcels"] 8
        (group ["Parcels"]) = .unmapped ∧
      projectGroupListRuleAdmission repeatableRootModel ["Parcels"] 8
        .atLeastOneGroupFilled [groupOperand ["Parcels"]] = .unmapped ∧
      projectFilledGroupCountGreaterZeroRuleAdmission
        repeatableRootModel ["Parcels"] 8 [group ["Parcels"]] = .unmapped ∧
      projectGroupListRuleAdmission repeatableRootModel ["Parcels"] 8
        .allGroupsFilled [
          groupOperand ["Parcels"],
          groupOperand ["Destination", "Office"]] = .unmapped := by
  native_decide

/- `RuleGroup` is a valid fixed reference elsewhere, but is unmeasured in this paired matrix. -/
example :
    groupList ["Shipment", "Destination"] 3 .allGroupsFilled [
        groupOperand ["Shipment", "Parcels"], .group ruleGroup] = .unmapped ∧
      groupCount ["Shipment", "Destination"] 3 [
        group ["Shipment", "Parcels"], ruleGroup] = .unmapped := by
  native_decide

/- `RuleGroup` is also unmeasured as the first operand even when it resolves to the repeated declaring group. -/
example :
    projectGroupFilledRuleAdmission model ["Shipment", "Parcels"] 3
        ruleGroup = .unmapped ∧
      projectGroupListRuleAdmission model ["Shipment", "Parcels"] 3
        .atLeastOneGroupFilled [.group ruleGroup] = .unmapped := by
  native_decide

/- Paired shapes cover only the measured disjoint non-root fixed peer. Root and overlapping fixed peers remain unmapped. -/
example :
    projectGroupListRuleAdmission disjointRootModel ["Shipment"] 3
        .allGroupsFilled [
          groupOperand ["Shipment", "Parcels"],
          groupOperand ["Carrier"]] = .unmapped ∧
      projectFilledGroupCountGreaterZeroRuleAdmission
        fixedAncestorModel ["Shipment"] 6 [
          group ["Shipment", "Container", "Parcels"],
          group ["Shipment", "Container"]] = .unmapped := by
  native_decide

example :
    projectGroupFilledRuleAdmission nestedModel ["Shipment"] 4
        (group ["Shipment", "Parcels", "Items"]) = .unmapped ∧
      projectGroupFilledRuleAdmission model ["Shipment"] 99
        (group ["Shipment", "Parcels"]) = .unmapped := by
  native_decide

example :
    KernelStaticDiagnostic.kernelCode .negativeConditionInIteration =
      "MVK_NEG_CONDITION_IN_ITERATION" := by
  native_decide

end A12Kernel.Conformance.ValidationRule.GroupOperandDiagnostic
