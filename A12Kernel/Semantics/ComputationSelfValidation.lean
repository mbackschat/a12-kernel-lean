module

public import A12Kernel.Semantics.ComputationMessage
public import A12Kernel.Semantics.NumericComparison

@[expose] public section

/-! # A computed Number target's implicit self-validation message

A computed target that disagrees with its stored cell carries a formal message of its own, with no
authored condition behind it. This module derives that message's **type**; it constructs no text, no
pointer, no referenced set and no `fillToFix`, which the generated rule's ordinary omission projection
supplies (spec/09 §6).

The type is not a new rule. The fired condition is the computed value differing from the stored
one, and `NumericComparisonOp.notEqual` already types exactly that firing from directional
fillability, so this carrier reuses it outright rather than restating it. What the carrier
supplies is the computed side's fillability, which is where the measured content sits: **each
operator reads headroom against its own quantity**, so two computations over the same starred
group can type differently in one document.

Measured at the [message-polarity checkpoint](../../docs/sources/group-and-iteration-probes.md#src-starred-operand-message-polarity)
over ten documents on both Kernel codegen strategies, and the direction separately afterwards on the
document none of those ten supplies: headroom is necessary but not sufficient, since a quantity whose
computed value already exceeds its seed types VALUE despite having room to grow. Growth itself was
exercised only through row count and cell fill. A `Sum`'s fall was measured later
([shrink checkpoint](../../docs/sources/kernel-31-calibration-probes.md#src-self-validation-sum-shrink)):
an all-empty one, or a signed one with a contributor missing, types OMISSION above its seed.
-/

namespace A12Kernel

/-- What one operand of a computed Number target can still contribute, as a growth channel.

    The constructors are the measured split, not a taxonomy: a count over a fixed group grows by
    content, a count over a starred group grows by rows, and a value read inside starred rows grows
    by either. The separating document holds a starred group at declared capacity with every row
    empty — there the count cannot move and a sum over the same rows still can. A count over a fixed
    group below a star grows by content in any instance, which the same document separates from the
    row count ([checkpoint](../../docs/sources/group-list-and-capacity-probes.md#src-ancestor-starred-group-count-computation)). -/
inductive ComputationOperandGrowth where
  /-- A fixed group operand, contributing an indicator of its subtree content.

      A present operand is **closed**, because the indicator is capped at one and no fill can move
      it further — including a group already present through one instantiated row of a repeatable
      descendant, which can gain rows without gaining contribution. That case is a consequence of
      the cap rather than a measurement: every measured document types its polarity from operands
      with no repeatable descendant. -/
  | fixedGroup (present : Bool)
  /-- A starred group operand counted by rows, at `instantiated` of `capacity` declared rows. -/
  | starredGroupCount (instantiated capacity : Nat)
  /-- A `Sum` reading cells inside starred rows, which a new row or a new value can raise. While a
      contributor is missing it can also fall: before any present value enters it, as the
      both-directional zero identity ([spec/03 A.3](../../spec/03-empty-and-required.md#a3-what-an-all-empty-selection-folds-to-the-aggregate-identities)),
      and afterwards when the field is signed, a missing value then being able to be negative. -/
  | starredRowValues (instantiated capacity : Nat) (everyRowCellFilled anyRowCellFilled signed : Bool)
  /-- A fixed group below a starred level, with `present` of its `extent` instances holding
      content, one instance per environment the star can reopen. An instantiated but empty instance
      leaves it open even at full row capacity. -/
  | fixedGroupInstances (present extent : Nat)
  deriving Repr, DecidableEq

namespace ComputationOperandGrowth

/-- Whether a legal fill can still raise this operand's contribution. -/
def canGrow : ComputationOperandGrowth → Bool
  | .fixedGroup present => !present
  | .starredGroupCount instantiated capacity => instantiated < capacity
  | .starredRowValues instantiated capacity everyRowCellFilled _ _ =>
      instantiated < capacity || !everyRowCellFilled
  | .fixedGroupInstances present extent => present < extent

/-- Whether a legal fill can still lower this operand's contribution.

    Emptying a cell is not a fill, so a count never falls; only a `Sum` with a missing contributor
    does, in the two cases its constructor names, the evaluator's own `Sum` fill
    (`evalDeclaredNumericSumAggregate`). -/
def canShrink : ComputationOperandGrowth → Bool
  | operand@(.starredRowValues _ _ _ anyRowCellFilled signed) =>
      operand.canGrow && (!anyRowCellFilled || signed)
  | _ => false

end ComputationOperandGrowth

/-- The computed side's directional fillability, from the operand list the computation reads. -/
def computedNumberFillability (operands : List ComputationOperandGrowth) : NumericFillability :=
  { canGrow := operands.any ComputationOperandGrowth.canGrow,
    canShrink := operands.any ComputationOperandGrowth.canShrink }

/-- The implicit self-validation verdict of a computed Number target.

    `notFired` is the equal-seed case, which produces no message and no computed outcome at all.
    The stored side is `fixed` because the target is written by the computation rather than by a
    filler; the at-capacity documents discharge that, since a stored side able to shrink would
    have typed them OMISSION. -/
def computedNumberSelfValidation (stored computed : Rat)
    (operands : List ComputationOperandGrowth) : Verdict :=
  NumericComparisonOp.notEqual.eval
    (.value computed (computedNumberFillability operands))
    (.value stored NumericFillability.fixed)

/-- The implicit self-validation verdict once it is known whether validation's own reading of the
    operation answers.

    The message is a generated validation rule
    ([§6](../../spec/09-computations.md#6-the-implicit-validation-rule-precisely)). Where that
    reading leaves the operation unavailable the rule has no answer, `.unknown`, which fires nothing
    and carries no message, even though the computation writes its value. -/
def computedNumberSelfValidationIfDecided (decided : Bool) (stored computed : Rat)
    (operands : List ComputationOperandGrowth) : Verdict :=
  if decided then computedNumberSelfValidation stored computed operands else .unknown

end A12Kernel
