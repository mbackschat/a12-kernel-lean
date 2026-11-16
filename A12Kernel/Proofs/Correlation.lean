module

public import A12Kernel.Proofs.CorrelationReferences
public import A12Kernel.Proofs.CorrelationEnvironment
public import A12Kernel.Elaboration.Correlation
import all A12Kernel.Proofs.CorrelationReferences
import all A12Kernel.Proofs.CorrelationEnvironment
import all A12Kernel.Elaboration.Correlation

@[expose] public section

/-! # Proofs for explicit inner/outer Having correlation -/

namespace A12Kernel

private theorem K.and_eq_tru_iff (left right : K) :
    K.and left right = .tru ↔ left = .tru ∧ right = .tru := by
  cases left <;> cases right <;> decide

private theorem K.or_eq_tru_iff (left right : K) :
    K.or left right = .tru ↔ left = .tru ∨ right = .tru := by
  cases left <;> cases right <;> decide

/-- A disjunctive filter keeps exactly the candidates either disjunct keeps, so a true disjunct
    keeps its row whatever the other one answers — including UNKNOWN, which cannot suppress it. This
    replaces the conjunctivity certificate the authored surface used to carry, and it is the
    universal form of the retained rows where an unavailable operand beside a true one keeps its row
    while the same operand beside a false one drops it
    ([checkpoint](../../docs/sources/having-filter-probes.md#src-having-filter-disjunction)). -/
theorem correlatedHaving_or_keepsEnvironment (left right : CorrelatedHaving)
    (context : CorrelationContext) (outerEnv innerEnv : Env) :
    CorrelatedHaving.keepsEnvironment (.or left right) context outerEnv innerEnv
      = (left.keepsEnvironment context outerEnv innerEnv
        || right.keepsEnvironment context outerEnv innerEnv) := by
  simp only [CorrelatedHaving.keepsEnvironment, CorrelatedHaving.evalTruthIn,
    ConditionTree.evalK]
  cases left.evalK (CorrelatedHavingLeaf.evalTruthIn context { innerEnv, outerEnv }) <;>
    cases right.evalK (CorrelatedHavingLeaf.evalTruthIn context { innerEnv, outerEnv }) <;>
      simp [K.or]

/-- The `And` counterpart of the union law: a conjunctive filter keeps exactly the candidates both
    conjuncts keep. -/
theorem correlatedHaving_and_keepsEnvironment (left right : CorrelatedHaving)
    (context : CorrelationContext) (outerEnv innerEnv : Env) :
    CorrelatedHaving.keepsEnvironment (.and left right) context outerEnv innerEnv
      = (left.keepsEnvironment context outerEnv innerEnv
        && right.keepsEnvironment context outerEnv innerEnv) := by
  simp only [CorrelatedHaving.keepsEnvironment, CorrelatedHaving.evalTruthIn,
    ConditionTree.evalK]
  cases left.evalK (CorrelatedHavingLeaf.evalTruthIn context { innerEnv, outerEnv }) <;>
    cases right.evalK (CorrelatedHavingLeaf.evalTruthIn context { innerEnv, outerEnv }) <;>
      simp [K.and]

/-- Swapping the **root** connective's two operands selects the same candidates: the two laws above
    reduce selection to a Boolean combination of the operands' own selections, and `&&`/`||` commute.

    Read the scope precisely, because a rule-refactoring consumer needs all three limits and the
    statement carries only the first. **(1)** It is about `selectEnvironments`, the pure selector.
    The addressed route `selectEnvironmentsResolving` is *not* invariant: its leaves may raise a
    caller-owned structural read failure, and swapping two failing operands swaps which failure
    surfaces, as `correlatedHaving_selectResolving_headError` below already describes. **(2)** It
    swaps one node's operands only. A nested rewrite such as `.and (.or a b) c → .and (.or b a) c`
    follows instead from `correlatedHaving_selectEnvironments_nested_swap` below, through the
    `evalTruthIn` bridge this statement does not use.
    **(3)** It is the **validation** arm. The computation arm reads left to right and aborts on the
    first reached poison, so the same swap is not result-preserving there — Kernel-measured, and
    witnessed in [`Conformance/Correlation.lean`](../Conformance/Correlation.lean)
    (`SPEC-2026-09-03-03`). -/
theorem correlatedHaving_selectEnvironments_or_comm (left right : CorrelatedHaving)
    (context : CorrelationContext) (outerEnv : Env) (candidates : List Env) :
    CorrelatedHaving.selectEnvironments (.or left right) context outerEnv candidates
      = CorrelatedHaving.selectEnvironments (.or right left) context outerEnv candidates := by
  simp only [CorrelatedHaving.selectEnvironments]
  refine List.filter_congr ?_
  intro candidate _
  simp only [correlatedHaving_or_keepsEnvironment, Bool.or_comm]

theorem correlatedHaving_selectEnvironments_and_comm (left right : CorrelatedHaving)
    (context : CorrelationContext) (outerEnv : Env) (candidates : List Env) :
    CorrelatedHaving.selectEnvironments (.and left right) context outerEnv candidates
      = CorrelatedHaving.selectEnvironments (.and right left) context outerEnv candidates := by
  simp only [CorrelatedHaving.selectEnvironments]
  refine List.filter_congr ?_
  intro candidate _
  simp only [correlatedHaving_and_keepsEnvironment, Bool.and_comm]

/-! ### Rewrite laws a source-to-source consumer needs

A Transform consumer that canonicalizes filter conditions asked three questions the root-level
commutativity laws above do not answer, and each is answered here: whether a rewrite keeps the model
**legal**, whether equal truth is enough to conclude equal **selection**, and whether a swap at a
**nested** node is covered. The first is the one such a tool needs first, because a rewrite that
preserves meaning but produces a rejected model is worse than no rewrite. -/

/-- The existential leaf fold is blind to a node's operand order, at either connective, because it
    combines its subtrees with a commutative Boolean operator. -/
theorem conditionTree_anyLeaf_swap {Leaf : Type} (predicate : Leaf → Bool)
    (left right : ConditionTree Leaf) :
    (ConditionTree.or left right).anyLeaf predicate
        = (ConditionTree.or right left).anyLeaf predicate ∧
      (ConditionTree.and left right).anyLeaf predicate
        = (ConditionTree.and right left).anyLeaf predicate := by
  constructor <;> simp only [ConditionTree.anyLeaf] <;> exact Bool.or_comm _ _

/-- The universal leaf fold is blind to operand order for the same reason. -/
theorem conditionTree_allLeaves_swap {Leaf : Type} (predicate : Leaf → Bool)
    (left right : ConditionTree Leaf) :
    (ConditionTree.or left right).allLeaves predicate
        = (ConditionTree.or right left).allLeaves predicate ∧
      (ConditionTree.and left right).allLeaves predicate
        = (ConditionTree.and right left).allLeaves predicate := by
  constructor <;> simp only [ConditionTree.allLeaves] <;> exact Bool.and_comm _ _

/-- **Admission invariance, at either connective.** Swapping a filter node's operands changes
    neither environment well-formedness nor the reopened-level requirement, so a canonicalizing
    rewrite cannot turn an admitted filter into a rejected one at that node. Both predicates are
    leaf folds, so this holds for the reopened-level gate exactly because that gate is a syntactic
    occurrence check rather than a reachability analysis. Stated over both connectives because the
    shipped one-group suite is conjunction-only and would otherwise inherit nothing. -/
theorem correlatedHaving_admission_swap (model : FlatModel)
    (candidateLevels outerLevels reopenedLevels : List RepeatableLevel)
    (left right : CorrelatedHaving) :
    (CorrelatedHaving.wellFormedForEnvironments (.or left right)
          model candidateLevels outerLevels
        = CorrelatedHaving.wellFormedForEnvironments (.or right left)
          model candidateLevels outerLevels ∧
      CorrelatedHaving.reachesReopenedLevel (.or left right) model reopenedLevels
        = CorrelatedHaving.reachesReopenedLevel (.or right left) model reopenedLevels) ∧
      (CorrelatedHaving.wellFormedForEnvironments (.and left right)
            model candidateLevels outerLevels
          = CorrelatedHaving.wellFormedForEnvironments (.and right left)
            model candidateLevels outerLevels ∧
        CorrelatedHaving.reachesReopenedLevel (.and left right) model reopenedLevels
          = CorrelatedHaving.reachesReopenedLevel (.and right left) model reopenedLevels) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact (conditionTree_allLeaves_swap _ left right).1
  · exact (conditionTree_anyLeaf_swap _ left right).1
  · exact (conditionTree_allLeaves_swap _ left right).2
  · exact (conditionTree_anyLeaf_swap _ left right).2

/-- **The two static gates respond oppositely to an added conjunct, and that is why one of them
    yields to a repair the other ignores.** The reopened-level gate is a leaf **disjunction**, so a
    conjunct that reaches a reopened level satisfies it from either side; environment
    well-formedness is a leaf **conjunction**, so a leaf whose reference resolves in neither
    environment keeps the whole condition refused however much is added beside it. The Kernel draws
    those two refusals apart — `MVK_NO_ITERATION_FOR_WILDCARD` for the first and
    `MVK_INVALID_ITERATION_IN_SET_EXPRESSION` for the second — and an in-scope conjunct admits a
    condition refused by the first while leaving one refused by the second refused
    ([checkpoint](../../docs/sources/having-filter-probes.md#src-filter-scope-versus-iteration-gates)).
    This generalizes those measured rows from two shapes to every condition: a consumer repairing a
    filter by adding a reference is right about one gate and can never be right about the other. -/
theorem correlatedHaving_conjunct_repairs_only_the_reopened_level_gate (model : FlatModel)
    (candidateLevels outerLevels reopenedLevels : List RepeatableLevel)
    (left right : CorrelatedHaving) :
    (CorrelatedHaving.reachesReopenedLevel (.and left right) model reopenedLevels
        = (CorrelatedHaving.reachesReopenedLevel left model reopenedLevels
            || CorrelatedHaving.reachesReopenedLevel right model reopenedLevels)) ∧
      (CorrelatedHaving.wellFormedForEnvironments left model candidateLevels outerLevels = false →
        CorrelatedHaving.wellFormedForEnvironments (.and left right)
          model candidateLevels outerLevels = false) := by
  refine ⟨rfl, fun hLeft => ?_⟩
  simp [CorrelatedHaving.wellFormedForEnvironments, ConditionTree.allLeaves] at hLeft ⊢
  simp [hLeft]

/-- **The truth-to-selection bridge.** Two filter conditions agreeing on truth at every frame select
    the same candidates, in the same order. A consumer proving a rewrite correct needs exactly this
    step and would otherwise have to read `selectEnvironments`'s definition to believe it. -/
theorem correlatedHaving_selectEnvironments_congr
    (first second : CorrelatedHaving) (context : CorrelationContext) (outerEnv : Env)
    (candidates : List Env)
    (agree : ∀ frame : CorrelationFrame,
      first.evalTruthIn context frame = second.evalTruthIn context frame) :
    first.selectEnvironments context outerEnv candidates
      = second.selectEnvironments context outerEnv candidates := by
  simp only [CorrelatedHaving.selectEnvironments]
  refine List.filter_congr ?_
  intro candidate _
  simp only [CorrelatedHaving.keepsEnvironment,
    agree { innerEnv := candidate, outerEnv }]

/-- A swap at any **nested** node is covered too, which the root-level laws did not reach. The
    representative the consumer named is `.and (.or a b) c`; the proof is the bridge above plus
    strong-Kleene commutativity at the rewritten node, so the same argument covers any single swap
    at any depth. -/
theorem correlatedHaving_selectEnvironments_nested_swap
    (a b c : CorrelatedHaving) (context : CorrelationContext) (outerEnv : Env)
    (candidates : List Env) :
    CorrelatedHaving.selectEnvironments (.and (.or a b) c) context outerEnv candidates
      = CorrelatedHaving.selectEnvironments (.and (.or b a) c) context outerEnv candidates := by
  refine correlatedHaving_selectEnvironments_congr _ _ _ _ _ ?_
  intro frame
  simp only [CorrelatedHaving.evalTruthIn, ConditionTree.evalK]
  cases a.evalK (CorrelatedHavingLeaf.evalTruthIn context frame) <;>
    cases b.evalK (CorrelatedHavingLeaf.evalTruthIn context frame) <;>
      cases c.evalK (CorrelatedHavingLeaf.evalTruthIn context frame) <;>
        simp [K.or, K.and]

/-! #### Associativity and distribution, for a canonicalizer

`correlatedHaving_selectEnvironments_congr` above already reduces a rewrite's soundness to agreement
of `evalTruthIn`, and `correlatedHaving_selectEnvironments_nested_swap` already applies it at depth.
What a canonicalizer still lacked is the two shape rewrites it needs to reach a normal form. Both are
stated through that same bridge and inherit its three limits exactly — the pure selector, the
validation arm, and no claim about the addressed resolving route. -/

/-- **Associativity at either connective**, which is what lets a canonicalizer flatten a nested chain
    of one connective into a list and re-associate it freely. Proved on the strong-Kleene operators
    rather than on Bool, so an UNKNOWN operand is covered by the same statement. -/
theorem correlatedHaving_selectEnvironments_assoc
    (first second third : CorrelatedHaving) (context : CorrelationContext)
    (outerEnv : Env) (candidates : List Env) :
    CorrelatedHaving.selectEnvironments (.and (.and first second) third)
          context outerEnv candidates
        = CorrelatedHaving.selectEnvironments (.and first (.and second third))
          context outerEnv candidates ∧
      CorrelatedHaving.selectEnvironments (.or (.or first second) third)
          context outerEnv candidates
        = CorrelatedHaving.selectEnvironments (.or first (.or second third))
          context outerEnv candidates := by
  constructor <;>
    refine correlatedHaving_selectEnvironments_congr _ _ _ _ _ ?_ <;>
      intro frame <;>
        simp only [CorrelatedHaving.evalTruthIn, ConditionTree.evalK] <;>
          cases first.evalK (CorrelatedHavingLeaf.evalTruthIn context frame) <;>
            cases second.evalK (CorrelatedHavingLeaf.evalTruthIn context frame) <;>
              cases third.evalK (CorrelatedHavingLeaf.evalTruthIn context frame) <;>
                simp [K.or, K.and]

/-- **Distribution in both directions**, the last rewrite needed for a normal form and the one whose
    soundness is least obvious, because it **duplicates a subtree**: the shared operand appears once
    on the left and twice on the right.

    That duplication is invisible to selection because `evalTruthIn` is a pure function of the frame,
    and it is exactly what the **computation** arm does not tolerate — that arm reads left to right
    and aborts on the first reached poison, so evaluating a shared poisoned operand twice is not the
    same as evaluating it once. This is therefore the sharpest case of the arm split already recorded
    at `correlatedHaving_selectEnvironments_or_comm`'s limit (3): sound here, and not to be carried
    across by a consumer that treats the two arms as one language. -/
theorem correlatedHaving_selectEnvironments_distrib
    (shared first second : CorrelatedHaving) (context : CorrelationContext)
    (outerEnv : Env) (candidates : List Env) :
    CorrelatedHaving.selectEnvironments (.and shared (.or first second))
          context outerEnv candidates
        = CorrelatedHaving.selectEnvironments
          (.or (.and shared first) (.and shared second)) context outerEnv candidates ∧
      CorrelatedHaving.selectEnvironments (.or shared (.and first second))
          context outerEnv candidates
        = CorrelatedHaving.selectEnvironments
          (.and (.or shared first) (.or shared second)) context outerEnv candidates := by
  constructor <;>
    refine correlatedHaving_selectEnvironments_congr _ _ _ _ _ ?_ <;>
      intro frame <;>
        simp only [CorrelatedHaving.evalTruthIn, ConditionTree.evalK] <;>
          cases shared.evalK (CorrelatedHavingLeaf.evalTruthIn context frame) <;>
            cases first.evalK (CorrelatedHavingLeaf.evalTruthIn context frame) <;>
              cases second.evalK (CorrelatedHavingLeaf.evalTruthIn context frame) <;>
                simp [K.or, K.and]

private theorem anyFilledTruth_congr (field : FlatNumberField)
    (left right : SingleGroupValidationContext) (rows : List RowIndex)
    (agree : ∀ row, row ∈ rows →
      observeCell .validation (left.read row field.id) =
        observeCell .validation (right.read row field.id)) :
    field.anyFilledTruth left rows = field.anyFilledTruth right rows := by
  induction rows with
  | nil => rfl
  | cons row rows inductionHypothesis =>
      have headAgreement := agree row (by simp)
      have tailAgreement : ∀ tailRow, tailRow ∈ rows →
          observeCell .validation (left.read tailRow field.id) =
            observeCell .validation (right.read tailRow field.id) := by
        intro tailRow member
        exact agree tailRow (by simp [member])
      simp only [FlatNumberField.anyFilledTruth]
      rw [show field.filledTruthAt left row = field.filledTruthAt right row by
        unfold FlatNumberField.filledTruthAt
        rw [headAgreement]]
      rw [inductionHypothesis tailAgreement]

/-- A captured numeric reference is independent of the candidate environment. -/
theorem outer_number_reference_stableIn (context : CorrelationContext)
    (field : FlatNumberField) (outerEnv inner₁ inner₂ : Env) :
    ({ origin := HavingOrigin.outer, field } : HavingNumberRef).resolveIn context
        { innerEnv := inner₁, outerEnv } =
      ({ origin := HavingOrigin.outer, field } : HavingNumberRef).resolveIn context
        { innerEnv := inner₂, outerEnv } := by
  rfl

/-- A captured repetition reference reads its named level from the outer environment,
    independently of the candidate environment. -/
theorem outer_repetition_reference_stableIn (outerEnv inner₁ inner₂ : Env)
    (level : RepeatableLevel) :
    ({ innerEnv := inner₁, outerEnv } : CorrelationFrame).rowAt?
        ({ origin := .outer, source := .repeatable level } : HavingRepetitionRef) =
      ({ innerEnv := inner₂, outerEnv } : CorrelationFrame).rowAt?
        ({ origin := .outer, source := .repeatable level } : HavingRepetitionRef) := by
  rfl

/-- An outer numeric reference is stable when only the candidate/inner row changes. -/
theorem outer_number_reference_stable (rows : SingleGroupValidationContext)
    (field : FlatNumberField) (outerRow inner₁ inner₂ : RowIndex) :
    ({ origin := HavingOrigin.outer, field } : HavingNumberRef).resolve rows
        { innerRow := inner₁, outerRow } =
      ({ origin := HavingOrigin.outer, field } : HavingNumberRef).resolve rows
        { innerRow := inner₂, outerRow } := by
  rfl

/-- An inner numeric reference is local to its candidate and stable when only the
    captured outer row changes. -/
theorem inner_number_reference_local (rows : SingleGroupValidationContext)
    (field : FlatNumberField) (innerRow outer₁ outer₂ : RowIndex) :
    ({ origin := HavingOrigin.inner, field } : HavingNumberRef).resolve rows
        { innerRow, outerRow := outer₁ } =
      ({ origin := HavingOrigin.inner, field } : HavingNumberRef).resolve rows
        { innerRow, outerRow := outer₂ } := by
  rfl

private theorem verdictTruth_eq_tru_iff_fired (verdict : Verdict) :
    CorrelatedHavingLeaf.verdictTruth verdict = .tru ↔ ∃ polarity, verdict = .fired polarity := by
  cases verdict <;> simp [CorrelatedHavingLeaf.verdictTruth]

/-- The shared environment-indexed evaluator agrees with its independently stated structural predicate. -/
theorem correlatedHaving_truthIn_iff_holdsIn (condition : CorrelatedHaving)
    (context : CorrelationContext) (frame : CorrelationFrame) :
    condition.evalTruthIn context frame = .tru ↔
      condition.HoldsIn context frame := by
  induction condition with
  | leaf leaf =>
      cases leaf with
      | numeric comparison =>
          cases left : comparison.left.lowerForEvaluation.evalAdmittedValidation?
              (HavingNumericAtom.readValidation context frame) <;>
            cases right : comparison.right.lowerForEvaluation.evalAdmittedValidation?
              (HavingNumericAtom.readValidation context frame) <;>
            simp only [CorrelatedHaving.evalTruthIn, CorrelatedHaving.HoldsIn,
              ConditionTree.evalK, CorrelatedHavingLeaf.evalTruthIn,
              CorrelatedHavingLeaf.HoldsIn, NumericComparisonOf.evalWith, left, right]
          all_goals try { solve | simp [CorrelatedHavingLeaf.verdictTruth] }
          rename_i l r
          cases verdict : comparison.op.evalArithmeticWith l r <;>
            simp [CorrelatedHavingLeaf.verdictTruth, verdict]
      | simpleComparison left right comparison =>
          cases result : comparison.evalSimpleValidationReads
              (fun field => Except.ok (ε := Empty) (context.read (frame.envAt left) field))
              (fun field => Except.ok (ε := Empty) (context.read (frame.envAt right) field)) context.world with
          | error impossible => exact nomatch impossible
          | ok verdict =>
              cases verdict <;>
                simp [CorrelatedHaving.evalTruthIn, CorrelatedHaving.HoldsIn,
                  CorrelatedHavingLeaf.evalTruthIn, CorrelatedHavingLeaf.HoldsIn,
                  CorrelatedHavingLeaf.verdictTruth, result]
      | compareStringLiteral op reference expected =>
          exact verdictTruth_eq_tru_iff_fired _
      | stringExpression comparison | selectedComparison comparison | temporalExpression comparison =>
          cases result : comparison.evalValidationRead context.asResolving frame <;>
            simp [CorrelatedHaving.evalTruthIn, CorrelatedHaving.HoldsIn,
              CorrelatedHavingLeaf.evalTruthIn, CorrelatedHavingLeaf.HoldsIn, result,
              verdictTruth_eq_tru_iff_fired]
      | dateValidity operation source =>
          cases result : source.evalValidationRead operation context.asResolving frame <;>
            simp [CorrelatedHaving.evalTruthIn, CorrelatedHaving.HoldsIn,
              CorrelatedHavingLeaf.evalTruthIn, CorrelatedHavingLeaf.HoldsIn, result,
              verdictTruth_eq_tru_iff_fired]
      | dateRange source | uniqueness source =>
          cases result : source.evalValidationRead context.asResolving frame <;>
            simp [CorrelatedHaving.evalTruthIn, CorrelatedHaving.HoldsIn,
              CorrelatedHavingLeaf.evalTruthIn, CorrelatedHavingLeaf.HoldsIn, result,
              verdictTruth_eq_tru_iff_fired]
      | fieldMembership operator source =>
          exact verdictTruth_eq_tru_iff_fired _
      | literalMembership origin operator source =>
          exact verdictTruth_eq_tru_iff_fired _
      | fieldFill operator references =>
          exact verdictTruth_eq_tru_iff_fired _
      | presence polarity reference =>
          exact verdictTruth_eq_tru_iff_fired _
      | stringPattern operation reference compiled =>
          simp only [CorrelatedHaving.evalTruthIn, CorrelatedHaving.HoldsIn,
            CorrelatedHavingLeaf.evalTruthIn, CorrelatedHavingLeaf.HoldsIn, ConditionTree.evalK]
          cases result : compiled.pattern.evalResolved operation
              (reference.observeInAt .validation context frame).asStringComparisonOperand with
          | error error => simp [Except.toOption, CorrelatedHavingLeaf.verdictTruth]
          | ok verdict => simp [Except.toOption, verdictTruth_eq_tru_iff_fired]
      | typeValidity operation reference name =>
          cases result : evalHavingTypeValidityValidation operation reference name context.asResolving frame <;>
            simp [CorrelatedHaving.evalTruthIn, CorrelatedHaving.HoldsIn,
              CorrelatedHavingLeaf.evalTruthIn, CorrelatedHavingLeaf.HoldsIn, result,
              verdictTruth_eq_tru_iff_fired]
      | groupPresence operator origin source =>
          cases result : evalHavingGroupPresenceValidation operator origin source context.asResolving frame <;>
            simp [CorrelatedHaving.evalTruthIn, CorrelatedHaving.HoldsIn,
              CorrelatedHavingLeaf.evalTruthIn, CorrelatedHavingLeaf.HoldsIn, result,
              verdictTruth_eq_tru_iff_fired]
      | groupFill operator first rest =>
          cases result : evalHavingGroupFillValidation operator first rest context.asResolving frame <;>
            simp [CorrelatedHaving.evalTruthIn, CorrelatedHaving.HoldsIn,
              CorrelatedHavingLeaf.evalTruthIn, CorrelatedHavingLeaf.HoldsIn, result,
              verdictTruth_eq_tru_iff_fired]
  | and left right leftInduction rightInduction =>
      change K.and (CorrelatedHaving.evalTruthIn left context frame)
          (CorrelatedHaving.evalTruthIn right context frame) = .tru ↔
        CorrelatedHaving.HoldsIn left context frame ∧
          CorrelatedHaving.HoldsIn right context frame
      rw [K.and_eq_tru_iff, leftInduction, rightInduction]
  | or left right leftInduction rightInduction =>
      change K.or (CorrelatedHaving.evalTruthIn left context frame)
          (CorrelatedHaving.evalTruthIn right context frame) = .tru ↔
        CorrelatedHaving.HoldsIn left context frame ∨
          CorrelatedHaving.HoldsIn right context frame
      rw [K.or_eq_tru_iff, leftInduction, rightInduction]

/-- The established one-group wrapper inherits the shared evaluator/relation bridge. -/
theorem correlatedHaving_truth_iff_holds (condition : CorrelatedHaving)
    (rows : SingleGroupValidationContext) (frame : SingleGroupFilterFrame) :
    condition.evalTruth rows frame = .tru ↔ condition.Holds rows frame := by
  exact correlatedHaving_truthIn_iff_holdsIn condition rows.asCorrelationContext
    (frame.toCorrelationFrame rows)

/-- The environment selector keeps exactly the candidates satisfying the independent filter predicate. -/
theorem correlatedHaving_keepsEnvironment_iff_holdsIn
    (condition : CorrelatedHaving) (context : CorrelationContext)
    (outerEnv innerEnv : Env) :
    condition.keepsEnvironment context outerEnv innerEnv = true ↔
      condition.HoldsIn context { innerEnv, outerEnv } := by
  rw [← correlatedHaving_truthIn_iff_holdsIn]
  unfold CorrelatedHaving.keepsEnvironment
  cases condition.evalTruthIn context { innerEnv, outerEnv } <;> decide

/-- Ordered environment selection is membership plus the semantic `Having` predicate; false and UNKNOWN are excluded by the same clause. -/
theorem correlatedHaving_mem_selectEnvironments_iff
    (condition : CorrelatedHaving) (context : CorrelationContext)
    (outerEnv innerEnv : Env) (candidates : List Env) :
    innerEnv ∈ condition.selectEnvironments context outerEnv candidates ↔
      innerEnv ∈ candidates ∧
        condition.HoldsIn context { innerEnv, outerEnv } := by
  simp [CorrelatedHaving.selectEnvironments,
    correlatedHaving_keepsEnvironment_iff_holdsIn]

/-- Validation selection preserves the first reached structural filter failure instead of returning a partial semantic selection. -/
theorem correlatedHaving_selectResolving_headError
    (condition : CorrelatedHaving)
    (context : ResolvingCorrelationContext Error)
    (outer candidate : Env) (remaining : List Env) (cause : Error)
    (failed : condition.evalTruthInResolving context
      { innerEnv := candidate, outerEnv := outer } = .error cause) :
    condition.selectEnvironmentsResolving context outer
        (candidate :: remaining) = .error cause := by
  rw [CorrelatedHaving.selectEnvironmentsResolving, failed]
  rfl

/-- **The resolving route has its own congruence, and it is the exact soundness condition for a
rewrite on that arm.** A rewrite is sound here precisely when it preserves `evalTruthInResolving` at
every frame — not merely `evalTruthIn`, which is what the pure-route laws preserve.

The resolving evaluator can raise in validation as well as computation (spec/07 §3), and
`correlatedHaving_selectResolving_headError` above shows the raise is positional: the first reached
failure surfaces. Permuting leaves can therefore preserve the pure projection while changing
whether a runtime consumer reaches a failure.

The useful reading for a canonicalizer is the contrapositive of that: every pure-route law it already
has — commutativity, associativity, distribution — transfers to this arm on the fragment where no
leaf raises, and nowhere else. Distribution is the sharpest case again, since duplicating a subtree
duplicates any raise inside it. -/
theorem correlatedHaving_selectResolving_congr
    (first second : CorrelatedHaving)
    (context : ResolvingCorrelationContext Error) (outerEnv : Env)
    (candidates : List Env)
    (agree : ∀ frame : CorrelationFrame,
      first.evalTruthInResolving context frame
        = second.evalTruthInResolving context frame) :
    first.selectEnvironmentsResolving context outerEnv candidates
      = second.selectEnvironmentsResolving context outerEnv candidates := by
  induction candidates with
  | nil => rfl
  | cons candidate remaining ih =>
      simp [CorrelatedHaving.selectEnvironmentsResolving,
        agree { innerEnv := candidate, outerEnv := outerEnv }, ih]

/-- Every checked filtered-star value-list side records the filter encounter independently of what the filter retains. -/
@[simp] theorem checkedStarFieldPath_havingValueListSide_hasHaving
    (checked : CheckedStarFieldPath model) (resolved : ResolvedStarTopology)
    (having : CorrelatedHaving) (filterRead : Env → FieldId → CheckedCell)
    (outer : Env) (classify : Env → ValueListCell kind) :
    (checked.selectedValidationHavingValueListSide resolved having filterRead outer
      classify).hasHaving = true := by
  rfl

/-- A checked filtered star invokes its kind-specific classifier only on retained environments. -/
theorem checkedStarFieldPath_havingBeforeClassification
    (checked : CheckedStarFieldPath model) (resolved : ResolvedStarTopology)
    (having : CorrelatedHaving) (filterRead : Env → FieldId → CheckedCell)
    (outer : Env) (left right : Env → ValueListCell kind)
    (agree : ∀ environment,
      environment ∈ having.selectEnvironments { read := filterRead } outer
        resolved.environments →
      left environment = right environment) :
    checked.selectedValidationHavingValueListSide resolved having filterRead outer left =
      checked.selectedValidationHavingValueListSide resolved having filterRead outer right := by
  simp only [CheckedStarFieldPath.selectedValidationHavingValueListSide]
  congr 1
  apply List.map_congr_left
  intro environment selected
  exact agree environment selected

/-- Runtime adapters propagate a reached filter failure before classifying any target. The pure
truth projection's classifier law above does not account for this observable error channel. -/
theorem checkedStarFieldPath_havingFailureBeforeClassification
    (checked : CheckedStarFieldPath model) (document : Document) (outer : Env)
    (having : CorrelatedHaving) (read : Env → FieldId → CheckedCell)
    (world : Option World) (resolved : ResolvedStarTopology) (error : StarAddressingError)
    (candidates : List Env)
    (classify : Env → ValueListCell kind)
    (topology : checked.path.resolveInCapacity document outer = .ok resolved)
    (domain : model.filterTraversal checked.path
      (document.filterRows.getD document.instantiatedRows) outer .requireSmall =
        .ok { candidates })
    (failure : having.selectEnvironmentsResolving
      ({ read := model.filterRead document read, world } : CorrelationContext).asStarResolving outer candidates = .error error) :
    checked.resolvedValidationHavingValueListSide document outer having read classify world = .error error := by
  simp only [CheckedStarFieldPath.resolvedValidationHavingValueListSide, topology, FlatModel.filterTraversalIn_eq,
    domain, bind, Except.bind]
  rw [failure]

private theorem correlatedKeeps_eq_true_iff (star : SingleCorrelatedStar)
    (context : CapturedSingleGroupContext) (row : RowIndex) :
    star.keeps context row = true ↔
      star.having.condition.Holds context.rows (context.frame row) := by
  simpa [SingleCorrelatedStar.keeps, CorrelatedHaving.Holds,
    CapturedSingleGroupContext.frame,
    SingleGroupFilterFrame.toCorrelationFrame] using
      correlatedHaving_keepsEnvironment_iff_holdsIn star.having.condition
        context.rows.asCorrelationContext (context.rows.envAt context.outerRow)
        (context.rows.envAt row)

private theorem selectCorrelatedRows_sound_on (star : SingleCorrelatedStar)
    (context : CapturedSingleGroupContext) (rows : List RowIndex) :
    SelectCorrelatedRows star context rows (rows.filter (star.keeps context)) := by
  induction rows with
  | nil => exact .nil
  | cons row rows tail =>
      by_cases kept : star.having.condition.Holds context.rows (context.frame row)
      · have keepBool := (correlatedKeeps_eq_true_iff star context row).2 kept
        simpa [keepBool] using SelectCorrelatedRows.keep kept tail
      · cases keepBool : star.keeps context row with
        | false => simpa [keepBool] using SelectCorrelatedRows.drop kept tail
        | true =>
            exact False.elim
              (kept ((correlatedKeeps_eq_true_iff star context row).1 keepBool))

private theorem selectCorrelatedRows_complete_on {star : SingleCorrelatedStar}
    {context : CapturedSingleGroupContext} {rows selected : List RowIndex}
    (derivation : SelectCorrelatedRows star context rows selected) :
    rows.filter (star.keeps context) = selected := by
  induction derivation with
  | nil => rfl
  | @keep row rows selected kept tail inductionHypothesis =>
      have keepBool := (correlatedKeeps_eq_true_iff star context row).2 kept
      simp [keepBool, inductionHypothesis]
  | @drop row rows selected dropped tail inductionHypothesis =>
      cases keepBool : star.keeps context row with
      | false => simp [keepBool, inductionHypothesis]
      | true =>
          exact False.elim
            (dropped ((correlatedKeeps_eq_true_iff star context row).1 keepBool))

/-- Exact ordered agreement between the naive correlated selector and its declarative
    keep/drop relation. -/
theorem selectCorrelatedRows_iff (star : SingleCorrelatedStar)
    (context : CapturedSingleGroupContext) (selected : List RowIndex) :
    star.select context = selected ↔
      SelectCorrelatedRows star context context.rows.candidates selected := by
  constructor
  · intro execution
    rw [← execution]
    exact selectCorrelatedRows_sound_on star context context.rows.candidates
  · intro derivation
    exact selectCorrelatedRows_complete_on derivation

/-- Once correlated selection agrees, the guarded presence consumer observes only the
    outer guard cell and consumer cells in the selected rows. -/
theorem evalGuardedAnyFilledOn_filter_before_consumer
    (star : SingleCorrelatedStar) (guardField : FlatNumberField)
    (left right : CapturedSingleGroupContext)
    (sameSelection : star.select left = star.select right)
    (agreeGuard :
      observeCell .validation (left.rows.read left.outerRow guardField.id) =
        observeCell .validation (right.rows.read right.outerRow guardField.id))
    (agreeSelected : ∀ row, row ∈ star.select left →
      observeCell .validation (left.rows.read row star.valueField.id) =
        observeCell .validation (right.rows.read row star.valueField.id)) :
    star.evalGuardedAnyFilledOn guardField left =
      star.evalGuardedAnyFilledOn guardField right := by
  have guardTruth :
      guardField.filledTruthAt left.rows left.outerRow =
        guardField.filledTruthAt right.rows right.outerRow := by
    unfold FlatNumberField.filledTruthAt
    rw [agreeGuard]
  have selectedTruth := anyFilledTruth_congr star.valueField left.rows right.rows
    (star.select left) agreeSelected
  simp only [SingleCorrelatedStar.evalGuardedAnyFilledOn,
    SingleCorrelatedStar.evalSelectedAnyFilled]
  rw [guardTruth, ← sameSelection, selectedTruth]

/-- `CurrentRepetition(inner) != CurrentRepetition($outer)` is false on the outer row
    itself. Self-exclusion is therefore explicit and structural. -/
theorem currentRepetition_selfExclusion_false
    (rows : SingleGroupValidationContext) (outerRow : RowIndex)
    (positive : outerRow ≠ 0) :
    (CorrelatedHaving.compareRepetitions .notEqual
      { origin := .inner, source := .repeatable rows.group }
      { origin := .outer, source := .repeatable rows.group }).evalTruth rows
      { innerRow := outerRow, outerRow } = .fls := by
  simp [CorrelatedHaving.evalTruth, CorrelatedHaving.evalTruthIn,
    CorrelatedHaving.compareRepetitions, CorrelatedHavingLeaf.evalTruthIn,
    CorrelatedHavingLeaf.compareRepetitions,
    HavingNumericAtom.readValidation,
    NumericComparisonOf.evalWith, AuthoredNumericExpr.lowerForEvaluation,
    LoweredNumericExpr.evalAdmittedValidation?, LoweredNumericExpr.evalNumericOperation?,
    LoweredNumericExpr.isNumericOperation, LoweredNumericExpr.evalNumericOperationTree,
    NumericValidationOp.evalArithmeticWith, NumericValidationOp.eval,
    NumericComparisonOp.eval, CorrelatedHavingLeaf.verdictTruth,
    CorrelationComparisonOp.toNumeric, NumericComparisonOp.holds,
    CorrelationFrame.rowAt?,
    CorrelationFrame.envAt, SingleGroupFilterFrame.toCorrelationFrame,
    SingleGroupValidationContext.envAt, Env.uniqueRowAt?, Env.bindingAt,
    Except.toOption, positive]

/-- A poison found while prefetching the successor of the first kept candidate wins before the consumer can inspect that candidate. -/
theorem computationHavingScan_poisonedSuccessor_precedesCurrent
    (condition : CorrelatedHaving) (context : CorrelationContext)
    (outer first second : Env) (consume : State → Env → State ⊕ Result)
    (initial : State) (cause : FormalCause)
    (firstHolds : condition.evalComputationIn context
      { innerEnv := first, outerEnv := outer } = .ok .holds)
    (secondPoisons : condition.evalComputationIn context
      { innerEnv := second, outerEnv := outer } = .ok (.poison cause)) :
    condition.scanComputation context outer consume [first, second] initial =
      .ok (.poison cause) := by
  simp [CorrelatedHaving.scanComputation,
    CorrelatedHaving.scanComputationCandidates, bind, Except.bind, pure, Except.pure, firstHolds, secondPoisons]

/-- After one successor has been kept, a terminal current target hides every later filter. This separates one-candidate lookahead from eager whole-selection filtering. -/
theorem computationHavingScan_terminalCurrent_hidesAfterSuccessor
    (condition : CorrelatedHaving) (context : CorrelationContext)
    (outer first second third : Env)
    (consume : State → Env → State ⊕ Result) (initial : State)
    (result : Result)
    (firstHolds : condition.evalComputationIn context
      { innerEnv := first, outerEnv := outer } = .ok .holds)
    (secondHolds : condition.evalComputationIn context
      { innerEnv := second, outerEnv := outer } = .ok .holds)
    (currentTerminates : consume initial first = .inr result) :
    condition.scanComputation context outer consume
        [first, second, third] initial = .ok (.terminated result) := by
  simp [CorrelatedHaving.scanComputation,
    CorrelatedHaving.scanComputationCandidates, bind, Except.bind, pure, Except.pure, firstHolds, secondHolds,
    currentTerminates]

/-- A runtime failure during successor lookahead aborts before the pending target, just as an addressed read failure does. -/
theorem computationHavingScan_failedSuccessor_precedesCurrent
    (condition : CorrelatedHaving) (context : CorrelationContext)
    (outer first second : Env) (fault : CorrelationRuntimeFault) (consume : State → Env → State ⊕ Result) (initial : State)
    (firstHolds : condition.evalComputationIn context { innerEnv := first, outerEnv := outer } = .ok .holds)
    (secondFails : condition.evalComputationIn context { innerEnv := second, outerEnv := outer } = .error fault) :
    condition.scanComputation context outer consume [first, second] initial = .error fault := by
  simp [CorrelatedHaving.scanComputation, CorrelatedHaving.scanComputationCandidates,
    firstHolds, secondFails, bind, Except.bind]

/-- A structural failure during successor lookahead wins before the shared scan can consume the pending payload. -/
theorem havingResolvingScan_failedSuccessor_precedesCurrent
    (evaluate : Env → Except Error ComputationConditionResult)
    (consume : State → Env → Except Error (State ⊕ Result))
    (first second : Env) (initial : State) (cause : Error)
    (firstHolds : evaluate first = .ok .holds)
    (secondFails : evaluate second = .error cause) :
    CorrelatedHaving.scanCandidatesResolving evaluate consume
        [first, second] none initial = .error cause := by
  simp [CorrelatedHaving.scanCandidatesResolving, firstHolds, secondFails,
    bind, Except.bind]

/-- A clean successor is prefetched before a terminal payload hides the later filter, separating the shared scan from eager whole-selection filtering. -/
theorem havingResolvingScan_terminalCurrent_hidesAfterSuccessor
    (evaluate : Env → Except Error ComputationConditionResult)
    (consume : State → Env → Except Error (State ⊕ Result))
    (first second third : Env) (initial : State) (result : Result)
    (firstHolds : evaluate first = .ok .holds)
    (secondHolds : evaluate second = .ok .holds)
    (currentTerminates : consume initial first = .ok (.inr result)) :
    CorrelatedHaving.scanCandidatesResolving evaluate consume
        [first, second, third] none initial = .ok (.terminated result) := by
  simp [CorrelatedHaving.scanCandidatesResolving, firstHolds, secondHolds, currentTerminates,
    bind, Except.bind, pure, Except.pure]

/-- Validation's true-only filter specialization preserves the shared scan's one-successor terminal boundary. -/
theorem validationHavingResolvingScan_terminalCurrent_hidesAfterSuccessor
    (condition : CorrelatedHaving) (context : ResolvingCorrelationContext Error)
    (outer first second third : Env)
    (consume : State → Env → Except Error (State ⊕ Result))
    (initial : State) (result : Result)
    (firstHolds : condition.evalTruthInResolving context
      { innerEnv := first, outerEnv := outer } = .ok .tru)
    (secondHolds : condition.evalTruthInResolving context
      { innerEnv := second, outerEnv := outer } = .ok .tru)
    (currentTerminates : consume initial first = .ok (.inr result)) :
    condition.scanValidationResolving context outer consume
        [first, second, third] initial = .ok (.terminated result) := by
  unfold CorrelatedHaving.scanValidationResolving
  apply havingResolvingScan_terminalCurrent_hidesAfterSuccessor
      _ consume first second third initial result _ _ currentTerminates
  · simp [firstHolds, bind, Except.bind, pure, Except.pure]
  · simp [secondHolds, bind, Except.bind, pure, Except.pure]

/-- Adding explicit repetition inequality in front of any rest condition removes the
    captured outer row from the executable selection. -/
theorem explicitSelfExclusion_drops_outer (star : SingleCorrelatedStar)
    (rows : SingleGroupValidationContext) (outerRow : RowIndex)
    (rest : CorrelatedHaving)
    (condition : star.having.condition =
      .and (CorrelatedHaving.compareRepetitions .notEqual
        { origin := .inner, source := .repeatable rows.group }
        { origin := .outer, source := .repeatable rows.group }) rest) :
    outerRow ∉ star.select { rows, outerRow } := by
  by_cases positive : outerRow ≠ 0
  · simp [SingleCorrelatedStar.select, SingleCorrelatedStar.keeps, condition,
      CorrelatedHaving.keepsEnvironment, CorrelatedHaving.evalTruthIn,
      CorrelatedHaving.compareRepetitions, CorrelatedHavingLeaf.evalTruthIn,
      CorrelatedHavingLeaf.compareRepetitions, HavingNumericAtom.readValidation,
      NumericComparisonOf.evalWith, AuthoredNumericExpr.lowerForEvaluation,
      LoweredNumericExpr.evalAdmittedValidation?, LoweredNumericExpr.evalNumericOperation?,
      LoweredNumericExpr.isNumericOperation, LoweredNumericExpr.evalNumericOperationTree,
      NumericValidationOp.evalArithmeticWith, NumericValidationOp.eval,
      NumericComparisonOp.eval, CorrelatedHavingLeaf.verdictTruth,
      CorrelationComparisonOp.toNumeric, NumericComparisonOp.holds,
      SingleGroupValidationContext.envAt, CorrelationFrame.rowAt?, CorrelationFrame.envAt,
      Env.uniqueRowAt?, Env.bindingAt, Except.toOption,
      positive, K.and]
  · have zero : outerRow = 0 := Classical.byContradiction positive
    subst outerRow
    simp [SingleCorrelatedStar.select, SingleCorrelatedStar.keeps, condition,
      CorrelatedHaving.keepsEnvironment, CorrelatedHaving.evalTruthIn,
      CorrelatedHaving.compareRepetitions, CorrelatedHavingLeaf.evalTruthIn,
      CorrelatedHavingLeaf.compareRepetitions, HavingNumericAtom.readValidation,
      NumericComparisonOf.evalWith, AuthoredNumericExpr.lowerForEvaluation,
      LoweredNumericExpr.evalAdmittedValidation?, LoweredNumericExpr.evalNumericOperation?,
      LoweredNumericExpr.isNumericOperation, LoweredNumericExpr.evalNumericOperationTree,
      NumericValidationOp.evalArithmeticWith,
      CorrelatedHavingLeaf.verdictTruth,
      CorrelationComparisonOp.toNumeric,
      SingleGroupValidationContext.envAt, CorrelationFrame.rowAt?, CorrelationFrame.envAt,
      Env.uniqueRowAt?, Env.bindingAt, Except.toOption,
      K.and]
    cases evaluation : rest.evalTruthIn rows.asCorrelationContext
        { innerEnv := [(rows.group, 0)], outerEnv := [(rows.group, 0)] } <;>
      simp_all [CorrelatedHaving.evalTruthIn]

/-- A candidate with a usable numeric cell is selected by reflexive inner/outer field
    equality. No implicit exclusion is present. -/
theorem sameFieldEquality_selfMatches (star : SingleCorrelatedStar)
    (rows : SingleGroupValidationContext) (row : RowIndex)
    (field : FlatNumberField) (value : Rat)
    (condition : star.having.condition = .compareNumbers .equal
      { origin := .inner, field } { origin := .outer, field })
    (candidate : row ∈ rows.candidates)
    (usable : ({ origin := HavingOrigin.inner, field } : HavingNumberRef).resolve rows
      { innerRow := row, outerRow := row } = .value value) :
    row ∈ star.select { rows, outerRow := row } := by
  have innerUsableIn :
      ({ origin := HavingOrigin.inner, field } : HavingNumberRef).resolveIn
        rows.asCorrelationContext
        (({ innerRow := row, outerRow := row } :
          SingleGroupFilterFrame).toCorrelationFrame rows) = .value value := by
    exact usable
  have outerUsable :
      ({ origin := HavingOrigin.outer, field } : HavingNumberRef).resolve rows
        { innerRow := row, outerRow := row } = .value value := by
    simpa [HavingNumberRef.resolve, HavingNumberRef.resolveIn,
      HavingNumberRef.resolveInAt,
      SingleGroupFilterFrame.toCorrelationFrame, CorrelationFrame.envAt] using usable
  have outerUsableIn :
      ({ origin := HavingOrigin.outer, field } : HavingNumberRef).resolveIn
        rows.asCorrelationContext
      (({ innerRow := row, outerRow := row } :
          SingleGroupFilterFrame).toCorrelationFrame rows) = .value value := by
    exact outerUsable
  have innerSelected :
      ({ origin := HavingOrigin.inner, field } : HavingNumberRef).resolveIn
        rows.asCorrelationContext
        { innerEnv := rows.envAt row, outerEnv := rows.envAt row } = .value value := by
    exact innerUsableIn
  have outerSelected :
      ({ origin := HavingOrigin.outer, field } : HavingNumberRef).resolveIn
        rows.asCorrelationContext
        { innerEnv := rows.envAt row, outerEnv := rows.envAt row } = .value value := by
    exact outerUsableIn
  simp [SingleCorrelatedStar.select, candidate, SingleCorrelatedStar.keeps, condition,
    CorrelatedHaving.keepsEnvironment, CorrelatedHaving.evalTruthIn,
    CorrelatedHaving.compareNumbers, CorrelatedHavingLeaf.evalTruthIn,
    CorrelatedHavingLeaf.compareNumbers,
    HavingNumericAtom.readValidation,
    NumericComparisonOf.evalWith, AuthoredNumericExpr.lowerForEvaluation,
    LoweredNumericExpr.evalAdmittedValidation?, LoweredNumericExpr.evalNumericOperation?,
    LoweredNumericExpr.isNumericOperation, LoweredNumericExpr.evalNumericOperationTree,
    NumericValidationOp.evalArithmeticWith, NumericValidationOp.eval,
    NumericComparisonOp.eval, NumericFillability.fixed, CorrelatedHavingLeaf.verdictTruth,
    CorrelationComparisonOp.toNumeric, NumericComparisonOp.holds,
    NumericComparisonOp.fillCanBreak,
    innerSelected, outerSelected]

/-- **A filter whose truth does not depend on the candidate selects all of them or none.** This is
    the internal law behind a measured runtime fact: a filter reference naming a repeatable level the
    star does **not** reopen — an unstarred ancestor of the operand's own path, or a nonrepeatable
    leaf — resolves to the same row in the candidate and captured environments alike, so its leaf is
    candidate-invariant and the whole filter is all-or-nothing within one host row. The Kernel agrees
    on both carriers: an above-level `Gate` gives one host row every candidate and its sibling none,
    and a nonrepeatable leaf does the same across the whole document
    ([checkpoint](../../docs/sources/having-filter-probes.md#src-filter-reference-level-runtime)).

    Stated on the truth function rather than on any reference shape, so it covers every leaf and
    connective at once; the addressing supplies the invariance hypothesis for a non-reopened level. -/
theorem correlatedHaving_selectEnvironments_all_or_none
    (condition : CorrelatedHaving) (context : CorrelationContext) (outerEnv : Env)
    (candidates : List Env)
    (candidateInvariant : ∀ first second : Env,
      condition.evalTruthIn context { innerEnv := first, outerEnv }
        = condition.evalTruthIn context { innerEnv := second, outerEnv }) :
    condition.selectEnvironments context outerEnv candidates = candidates
      ∨ condition.selectEnvironments context outerEnv candidates = [] := by
  simp only [CorrelatedHaving.selectEnvironments]
  match candidates with
  | [] => exact Or.inr rfl
  | first :: rest =>
      by_cases hFirst : condition.keepsEnvironment context outerEnv first = true
      · refine Or.inl (List.filter_eq_self.mpr ?_)
        intro candidate _
        simp only [CorrelatedHaving.keepsEnvironment] at hFirst ⊢
        rw [candidateInvariant candidate first]
        exact hFirst
      · refine Or.inr (List.filter_eq_nil_iff.mpr ?_)
        intro candidate _
        simp only [CorrelatedHaving.keepsEnvironment] at hFirst ⊢
        rw [candidateInvariant candidate first]
        exact hFirst

/-- Occupancy skips a candidate before the shared scan evaluates its filter or consumes its payload. -/
theorem havingResolvingScan_skippedCandidate_isUnread
    (evaluate : Env → Except Error ComputationConditionResult)
    (consume : State → Env → Except Error (State ⊕ Result)) (state : State)
    (candidate : Env) (remaining : List Env) (previous : Option Env)
    (occupancy : FilterOccupancy)
    (skipped : occupancy.allowsAfter previous candidate = false) :
    CorrelatedHaving.scanCandidatesResolving evaluate consume
        (candidate :: remaining) previous state (some occupancy) =
      CorrelatedHaving.scanCandidatesResolving evaluate consume
        remaining previous state (some occupancy) := by
  simp [CorrelatedHaving.scanCandidatesResolving, skipped]

end A12Kernel
