module

public import A12Kernel.Elaboration.CheckedIndexColumn
import all A12Kernel.Elaboration.CheckedIndexColumn

@[expose] public section

/-! # Checked index-column laws -/

namespace A12Kernel

@[simp] theorem parallelCommonParent_prefix_left
    (left right : GroupPath) :
    (parallelCommonParent left right).isPrefixOf left = true := by
  induction left generalizing right with
  | nil => rfl
  | cons head tail induction =>
      cases right with
      | nil => rfl
      | cons rightHead rightTail =>
          by_cases sameHead : head = rightHead
          · subst rightHead
            simp [parallelCommonParent, GroupPath.isPrefixOf, induction]
          · simp [parallelCommonParent, GroupPath.isPrefixOf, sameHead]

@[simp] theorem parallelCommonParent_prefix_right
    (left right : GroupPath) :
    (parallelCommonParent left right).isPrefixOf right = true := by
  induction left generalizing right with
  | nil => rfl
  | cons head tail induction =>
      cases right with
      | nil => rfl
      | cons rightHead rightTail =>
          by_cases sameHead : head = rightHead
          · subst rightHead
            simp [parallelCommonParent, GroupPath.isPrefixOf, induction]
          · simp [parallelCommonParent, GroupPath.isPrefixOf, sameHead]

@[simp] theorem parallelOuterScope_classify_same
    (scope : List RepeatableLevel) :
    ParallelOuterScopePlan.classify scope scope =
      some (.common scope) := by
  induction scope with
  | nil => rfl
  | cons level remaining induction =>
      simp [ParallelOuterScopePlan.classify, induction]

@[simp] theorem parallelOuterScope_classify_leftFrame
    (shared frame : List RepeatableLevel) (nonempty : frame ≠ []) :
    ParallelOuterScopePlan.classify (shared ++ frame) shared =
      some (.framed .left shared frame) := by
  induction shared with
  | nil =>
      cases frame with
      | nil => contradiction
      | cons level remaining => rfl
  | cons level remaining induction =>
      simp [ParallelOuterScopePlan.classify,
        induction]

@[simp] theorem parallelOuterScope_classify_rightFrame
    (shared frame : List RepeatableLevel) (nonempty : frame ≠ []) :
    ParallelOuterScopePlan.classify shared (shared ++ frame) =
      some (.framed .right shared frame) := by
  induction shared with
  | nil =>
      cases frame with
      | nil => contradiction
      | cons level remaining => rfl
  | cons level remaining induction =>
      simp [ParallelOuterScopePlan.classify,
        induction]

theorem checkedIndexColumn_wellFormed
    (column : ResolvedCheckedIndexColumn model) :
    column.WellFormed :=
  ⟨column.modelWellFormed, column.groupOwned, column.indexDeclared⟩

theorem checkedParallelIndexGroups_wellFormed
    (groups : CheckedParallelIndexGroups model) :
    groups.WellFormed :=
  ⟨groups.modelWellFormed, groups.leftGroupOwned,
    groups.rightGroupOwned, groups.leftIndexDeclared,
    groups.rightIndexDeclared, groups.groupsDistinct,
    groups.commonParentOwned, groups.commonParentNonempty,
    groups.outerScopePlanOwned, groups.commonIndexName,
    groups.commonIndexKind, groups.partnersJoin⟩

@[simp] theorem checkedIndexColumn_duplicate_notSelectable
    (column : ResolvedCheckedIndexColumn model) (key : SemanticIndexKey)
    (duplicate : column.duplicateKeys.contains key = true) :
    column.admitsSelectableKey key = false := by
  have member : key ∈ column.duplicateKeys := by simpa using duplicate
  simp [ResolvedCheckedIndexColumn.admitsSelectableKey, member]

@[simp] theorem checkedIndexColumn_duplicate_notSemantic
    (column : ResolvedCheckedIndexColumn model) (key : SemanticIndexKey)
    (duplicate : column.duplicateKeys.contains key = true) :
    column.admitsSemanticKey key = false := by
  simp [ResolvedCheckedIndexColumn.admitsSemanticKey,
    checkedIndexColumn_duplicate_notSelectable column key duplicate]

@[simp] theorem checkedIndexColumn_duplicate_notParallel
    (column : ResolvedCheckedIndexColumn model) (key : SemanticIndexKey)
    (duplicate : column.duplicateKeys.contains key = true) :
    column.admitsParallelKey key = false := by
  simp [ResolvedCheckedIndexColumn.admitsParallelKey,
    checkedIndexColumn_duplicate_notSelectable column key duplicate]

@[simp] theorem parallelIndexSide_cleanMissing
    (group : RepeatableGroupDecl) :
    ({ group, environment := none, unavailableKey := none } :
      ResolvedParallelIndexSide).missingObservation = .empty := by
  rfl

@[simp] theorem parallelIndexSide_invalidMissing
    (group : RepeatableGroupDecl) (cause : FormalCause) :
    ({ group, environment := none, unavailableKey := some cause } :
      ResolvedParallelIndexSide).missingObservation = .unknown cause := by
  rfl

end A12Kernel
