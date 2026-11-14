module

public import A12Kernel.Elaboration.NumericComputation
public import A12Kernel.Semantics.ComputationSelfValidation
public import A12Kernel.Semantics.GroupPresence
import all A12Kernel.Elaboration.NumericComputation
import all A12Kernel.Semantics.ComputationSelfValidation
import all A12Kernel.Semantics.GroupPresence

@[expose] public section

/-! # Laws of the computed target's implicit self-validation message

These are internal consequences of the chosen account, not correspondence claims. The two
directional laws partition the firing region: below its seed the message types OMISSION exactly on
headroom, and above it VALUE regardless of headroom. Both sides are now measured, the second on the
document this project's own captures could not supply.
-/

namespace A12Kernel

/-- The message exists exactly on a stored-versus-computed mismatch.

    The comparison is the ordinary normalized one, so two spellings of the same value produce no
    message — the equal-seed control measures that at an exact integer, and this states it at the
    scale the comparison actually uses. -/
theorem computedNumberSelfValidation_notFired_iff
    (stored computed : Rat) (operands : List ComputationOperandGrowth) :
    computedNumberSelfValidation stored computed operands = .notFired ↔
      normalizedComparisonValue computed = normalizedComparisonValue stored := by
  simp only [computedNumberSelfValidation, NumericComparisonOp.eval,
    NumericComparisonOp.holds]
  by_cases equal : normalizedComparisonValue computed = normalizedComparisonValue stored
  · simp [equal]
  · have fires : (normalizedComparisonValue computed != normalizedComparisonValue stored) = true :=
      by simp [equal]
    simp only [fires, ite_eq_left]
    split <;> simp [equal]

/-- An operand that cannot rise cannot fall either: every fall needs a missing contributor, which
    can also be filled upwards. -/
theorem computedNumber_noShrink_of_closed (operands : List ComputationOperandGrowth)
    (closed : operands.any ComputationOperandGrowth.canGrow = false) :
    operands.any ComputationOperandGrowth.canShrink = false := by
  simp only [List.any_eq_false] at closed ⊢
  intro operand member
  have := closed operand member
  cases operand <;> simp_all [ComputationOperandGrowth.canShrink]

/-- A computation whose every operand is closed types VALUE.

    This is the half that does not depend on direction: with the computed side unable to move and
    the stored side fixed, no legal fill can falsify the firing whichever way the gap runs. The
    at-capacity all-filled document is its measured instance. -/
theorem computedNumberSelfValidation_closed_value
    (stored computed : Rat) (operands : List ComputationOperandGrowth)
    (closed : operands.any ComputationOperandGrowth.canGrow = false)
    (differs : ¬ normalizedComparisonValue computed = normalizedComparisonValue stored) :
    computedNumberSelfValidation stored computed operands = .fired .value := by
  have noShrink : operands.any ComputationOperandGrowth.canShrink = false :=
    computedNumber_noShrink_of_closed operands closed
  simp only [computedNumberSelfValidation, NumericComparisonOp.eval,
    NumericComparisonOp.holds, NumericComparisonOp.fillCanBreak,
    numericDifferenceFillCanClose, computedNumberFillability, closed, noShrink,
    NumericFillability.fixed]
  simp [differs]

/-- Below its seed, the message types OMISSION exactly when some operand can still grow.

    The hypothesis is the region where growth is the closing direction, not a convenience: above
    the seed a grow-only quantity moves further away, which the companion law below states. -/
theorem computedNumberSelfValidation_below_omission_iff
    (stored computed : Rat) (operands : List ComputationOperandGrowth)
    (below : normalizedComparisonValue computed < normalizedComparisonValue stored) :
    computedNumberSelfValidation stored computed operands = .fired .omission ↔
      operands.any ComputationOperandGrowth.canGrow = true := by
  have differs : ¬ normalizedComparisonValue computed = normalizedComparisonValue stored :=
    Rat.ne_of_lt below
  simp only [computedNumberSelfValidation, NumericComparisonOp.eval,
    NumericComparisonOp.holds, NumericComparisonOp.fillCanBreak,
    numericDifferenceFillCanClose, computedNumberFillability, NumericFillability.fixed]
  by_cases growth : operands.any ComputationOperandGrowth.canGrow = true <;>
    simp [differs, below, growth]

/-- Above its seed, the message types OMISSION exactly when some operand can still fall.

    This is the half the directional reading adds over a coarser "can the quantity move at all"
    one: growth only widens the gap, so headroom to grow decides nothing here, and only a `Sum` with
    a missing contributor, all-empty or signed, can close it. -/
theorem computedNumberSelfValidation_above_omission_iff
    (stored computed : Rat) (operands : List ComputationOperandGrowth)
    (above : normalizedComparisonValue stored < normalizedComparisonValue computed) :
    computedNumberSelfValidation stored computed operands = .fired .omission ↔
      operands.any ComputationOperandGrowth.canShrink = true := by
  have differs : ¬ normalizedComparisonValue computed = normalizedComparisonValue stored :=
    fun equal => absurd above (by simp [equal])
  have notBelow : ¬ normalizedComparisonValue computed < normalizedComparisonValue stored :=
    Std.not_gt_of_lt above
  simp only [computedNumberSelfValidation, NumericComparisonOp.eval,
    NumericComparisonOp.holds, NumericComparisonOp.fillCanBreak,
    numericDifferenceFillCanClose, computedNumberFillability, NumericFillability.fixed]
  by_cases shrink : operands.any ComputationOperandGrowth.canShrink = true <;>
    simp [differs, notBelow, shrink]

/-- Above its seed, an operand list that cannot fall types VALUE whatever its headroom to grow.

    Every retained document before the shrink capture sat below its seed or had no fall; this is
    the case the direction discriminator measured, a grow-only count three of five rows deep. -/
theorem computedNumberSelfValidation_above_value
    (stored computed : Rat) (operands : List ComputationOperandGrowth)
    (above : normalizedComparisonValue stored < normalizedComparisonValue computed)
    (fixedDown : operands.any ComputationOperandGrowth.canShrink = false) :
    computedNumberSelfValidation stored computed operands = .fired .value := by
  have differs : ¬ normalizedComparisonValue computed = normalizedComparisonValue stored :=
    fun equal => absurd above (by simp [equal])
  have notBelow : ¬ normalizedComparisonValue computed < normalizedComparisonValue stored :=
    Std.not_gt_of_lt above
  simp only [computedNumberSelfValidation, NumericComparisonOp.eval,
    NumericComparisonOp.holds, NumericComparisonOp.fillCanBreak,
    numericDifferenceFillCanClose, computedNumberFillability, NumericFillability.fixed]
  simp [differs, notBelow, fixedDown]

/-- The two starred channels are independent, at every declared capacity.

    Exhausting capacity closes a row count and leaves a value read inside those same rows open.
    The nearest false generalization is that one starred operand has one headroom: the at-capacity
    empty-row document refutes it, and this states the refutation for any capacity rather than for
    the measured five. -/
theorem starredChannels_separate_at_capacity (rows : Nat) (anyRowCellFilled signed : Bool) :
    (ComputationOperandGrowth.starredGroupCount rows rows).canGrow = false ∧
      (ComputationOperandGrowth.starredRowValues rows rows false anyRowCellFilled signed).canGrow = true := by
  simp [ComputationOperandGrowth.canGrow]

/-- The starred channel is the validation arm's declared-extent movement, not a second rule.

    `FilledGroupCount.availableWithFillability?` already decides a count's movement by comparing it
    to its declared extent, and this states that the computation arm's row channel *is* that
    decision rather than a restatement of it. Without this the two arms could drift apart on the
    same group while both still passed their own cases. -/
theorem starredGroupCount_canGrow_eq_declared_extent_movement
    (instantiated capacity : Nat) :
    (ComputationOperandGrowth.starredGroupCount instantiated capacity).canGrow =
      (((FilledGroupCount.value instantiated).availableWithFillability? capacity).any
        fun available => available.2.canGrow) := by
  simp only [ComputationOperandGrowth.canGrow, FilledGroupCount.availableWithFillability?,
    Option.any_some]
  by_cases below : instantiated < capacity <;>
    simp [below, NumericFillability.growOnly, NumericFillability.fixed]

/-- The gate is the only source of an absent message: the directional verdict itself always
    answers, so the message is untyped exactly when validation's reading of the operation does not.
    A consumer can therefore read `.unknown` as "no message" without a second channel. -/
theorem computedNumberSelfValidationIfDecided_unknown_iff
    (decided : Bool) (stored computed : Rat) (operands : List ComputationOperandGrowth) :
    computedNumberSelfValidationIfDecided decided stored computed operands = .unknown ↔
      decided = false := by
  cases decided with
  | false => simp [computedNumberSelfValidationIfDecided]
  | true =>
      simp only [computedNumberSelfValidationIfDecided, ite_true, computedNumberSelfValidation,
        NumericComparisonOp.eval, NumericComparisonOp.holds]
      by_cases equal : normalizedComparisonValue computed = normalizedComparisonValue stored
      · simp [equal]
      · have fires :
            (normalizedComparisonValue computed != normalizedComparisonValue stored) = true := by
          simp [equal]
        simp only [fires, ite_eq_left]
        split <;> simp

/-! ## The producer -/

/-- A fixed operand can grow exactly when it currently contributes nothing.

    Growth and contribution are one decision read twice, so a message cannot type VALUE on an
    operand the count treats as absent, nor OMISSION on one it treats as present. -/
theorem fixedGroup_canGrow_iff_contributes_zero
    (cells : List CellObservation) (rowInstantiated : Bool) :
    (ComputationOperandGrowth.fixedGroup
        (groupPresentForComputation cells || rowInstantiated)).canGrow = true ↔
      (GroupCountOperandReading.fixed cells rowInstantiated).contribution = 0 := by
  simp only [ComputationOperandGrowth.canGrow, GroupCountOperandReading.contribution,
    groupInstanceContribution]
  cases groupPresentForComputation cells <;> cases rowInstantiated <;> simp

/-- The two readings of a fixed operand refuse together, because they share one descendant read.

    This is what keeps a consumer from reaching a typed message without a channel behind it, or a
    channel for a group the count itself refused. -/
theorem growthOfGroupCountOperand_fixed_refuses_iff
    {model : FlatModel} (context : NumericComputationEvaluationContext)
    (reference : ResolvedGroupReference) (fault : NumericComputationFault) :
    context.growthOfGroupCountOperand model (.fixed reference) = .error fault ↔
      context.readGroupCountOperand model (.fixed reference) = .error fault := by
  simp only [NumericComputationEvaluationContext.growthOfGroupCountOperand,
    NumericComputationEvaluationContext.readGroupCountOperand]
  cases context.readGroupContent model reference <;> simp [Except.map]

/-- The two readings of a starred operand refuse together, a model retaining no row maximum
    included: the row count is read before the missing extent withholds the channel, so an
    addressing fault cannot hide behind the unknown movement. -/
theorem growthOfGroupCountOperand_starred_refuses_iff
    {model : FlatModel} (context : NumericComputationEvaluationContext)
    (source : CheckedStarredGroupSource model) (fault : NumericComputationFault) :
    context.growthOfGroupCountOperand model (.starred source) = .error fault ↔
      context.readGroupCountOperand model (.starred source) = .error fault := by
  simp only [NumericComputationEvaluationContext.growthOfGroupCountOperand,
    NumericComputationEvaluationContext.readGroupCountOperand]
  cases source.inCapacityRowCount context.document context.outer <;> simp

/-- The two readings of a fixed group below a star refuse together, because both read its
    instances once through `readGroupInstances`. -/
theorem growthOfGroupCountOperand_starredPresence_refuses_iff
    {model : FlatModel} (context : NumericComputationEvaluationContext)
    (source : CheckedStarredGroupPresenceSource model) (fault : NumericComputationFault) :
    context.growthOfGroupCountOperand model (.starredPresence source) = .error fault ↔
      context.readGroupCountOperand model (.starredPresence source) = .error fault := by
  simp only [NumericComputationEvaluationContext.growthOfGroupCountOperand,
    NumericComputationEvaluationContext.readGroupCountOperand]
  cases context.readGroupInstances model source <;> simp [Except.map]

/-- Where the count's evaluation is admitted, the shared subtree extent is exactly the cells it reads.

    Both the message-pointer owner and computation descendants expand through
    [`FlatModel.groupSubtreeFields`], so an Explain consumer can align their field identities without
    carrying a second extent. The converse does not hold and must not be assumed: the pointer extent
    is defined for operands this project's checked count refuses, which is the wider-extent case its
    conformance locks. -/
theorem referencedFields_fixed_eq_computationDescendants
    {model : FlatModel} (reference : ResolvedGroupReference)
    (descendants : List FlatFieldDecl)
    (admitted : reference.computationDescendants? model = some descendants) :
    (model.groupSubtreeFields reference.path).map (·.id) = descendants.map (·.id) := by
  simp only [ResolvedGroupReference.computationDescendants?] at admitted
  split at admitted
  · simp at admitted
  · simp at admitted
    rw [← admitted]

end A12Kernel
