module

public import A12Kernel.Elaboration.NumericComputation.Core
public import A12Kernel.Elaboration.CheckedStarShape
public import A12Kernel.Elaboration.ValidationCondition.Reference
public import A12Kernel.Semantics.ComputationSelfValidation

@[expose] public section

/-! # Checked inputs to a computed target's self-validation message

A computed Number target whose value disagrees with its stored cell carries a formal message. This
module owns the checked reference projections of the measured `NumberOfFilledGroups` and
plain-star `Sum` carriers plus the latter's growth projection. It constructs no text or message.

## Referenced pointers

The extent is each operand's **own reach**. Every operand of this operator is a group, so each names
the fields anywhere in its subtree at any depth and however many there are, which is exactly what
the count reads, and both operand forms use that one extent. Fixed and starred groups differ in
their coordinates rather than their projected field set. Do not carry the subtree rule to a
**field** operand of another carrier: a `Sum` over one flattened field is measured to name that
field alone and not its sibling.

Two properties matter to a consumer and neither is visible from the type. It is an **authored-shape
inventory, not a reached-cell trace**, and the sharp form of that is invariance: the set is
byte-identical between a document with no instantiated row and one whose every row cell is filled,
which a partially-read account cannot produce. And the channel is a **set** — the retained observations arrive ordered by
their rendered spelling, which is the capture's normalization rather than a Kernel guarantee, so no
order is claimed here. Both carriers project through the shared checked source owners, and their
field inventories are derived from those pointers rather than kept as second owners.

The group-count projection recursively expands each fixed or starred group. Reopened levels stay
wildcarded while fixed fields and the nonrepeatable computed target stay exact. The plain-star `Sum`
likewise retains the source wildcard and exact target.
-/

namespace A12Kernel

namespace CheckedGroupCountOperand

/-- Project one group-count operand through the shared group-reference owner.

    The operand retains the same resolved fixed or checked starred certificate as
    [`CheckedEntityGroupSource`], so this adapter introduces no coordinate rule of its own. The
    computation-message observation in [`spec/10`](../../../spec/10-validation-and-polarity.md#41-the-same-rule-fires-either-type)
    covers the fixed-versus-wildcard distinction on this carrier. -/
def referencePointers (operand : CheckedGroupCountOperand model) (environment : Env) :
    Except ReferenceProjectionError (List MessagePointer) :=
  match operand with
  | .fixed reference =>
      CheckedEntityGroupSource.referencePointers (model := model)
        (.fixed reference) environment
  | .starred source =>
      CheckedEntityGroupSource.referencePointers (model := model)
        (.starred source) environment
  | .starredPresence source =>
      CheckedEntityGroupSource.referencePointers (model := model)
        (.starredPresence source) environment

end CheckedGroupCountOperand

/-! ## Plain-star `Sum` projections -/

namespace CheckedNumberEntitySource

/-- Narrow a checked Number source to the measured plain-star `Sum` carrier.

    The shared direct-single-star predicate owns the one-axis declaration shape. This narrowing
    adds the operator-local requirements: one authored operand and a finite declared capacity. -/
def plainStarSumCarrier? (checked : CheckedNumberEntitySource model) :
    Option (CheckedStarNumberSource model × Nat) :=
  match checked.first, checked.rest with
  | .star source, [] =>
      if source.source.isDirectSingleStar then
        source.source.path.axes.head?.bind fun axis =>
          axis.repeatability.map fun capacity => (source, capacity)
      else
        none
  | _, _ => none

/-- Derive the implicit-message growth channel for the measured checked `Sum` carrier.

    The closed carrier is exactly one plain Number star declared directly in one reopened axis
    with finite capacity. The immutable checked document supplies the same in-capacity cells that
    aggregate evaluation reads. Filtered, nested, mixed, direct, unbounded, and formally
    unavailable sources return `none`; structural checked-document failures remain explicit. -/
def plainStarSumGrowth? (checked : CheckedNumberEntitySource model)
    (document : CheckedDocument model) (outer : Env) :
    Except CheckedAddressingError (Option ComputationOperandGrowth) :=
  match checked.plainStarSumCarrier? with
  | none => pure none
  | some (source, capacity) => do
      let resolved ← checked.first.resolveCheckedValidationOperand document outer
      let side := resolved.inCapacityValueListSideAt .computation
      match side.available with
      | .error _ => pure none
      | .ok _ =>
          pure (some (.starredRowValues side.cells.length capacity
            (!side.hasEmpty) side.hasPresent source.field.info.signed))

end CheckedNumberEntitySource

namespace CheckedNumericComputationOperation

/-- Derive the formal-message pointers for either checked filled-group-count operation shape.

    Fixed-only and star-bearing authored lists elaborate to different atom constructors but retain
    the same [`CheckedGroupCountOperand`] certificates here. Each operand delegates to the shared
    group-pointer owner, and the nonrepeatable Number target contributes one exact pointer; a row
    target's pointer is outside this projection, which answers `none` for it. The list order is
    deterministic only; the observed message channel is a set. -/
def filledGroupCountReferencedPointers?
    (checked : CheckedNumericComputationOperation model) :
    Except ReferenceProjectionError (Option (List MessagePointer)) :=
  let project (operands : List (CheckedGroupCountOperand model)) := do
    let operandPointers ← (·.flatten) <$> operands.mapM (·.referencePointers [])
    pure (some (operandPointers ++ [
      MessagePointer.ofCellAddr { field := checked.core.target.id, path := [] }]))
  if !checked.core.readingScope.isEmpty then pure none else
  match checked.core.expression with
  | .atom (.numeric (.filledGroupCount groups)) =>
      project (groups.map CheckedGroupCountOperand.fixed)
  | .atom (.filledGroupCountMixed operands) => project operands
  | _ => pure none

/-- Derive the formal-message pointers for the measured plain-star `Sum` carrier.

    The source delegates to [`CheckedNumberEntitySource.referencePointers`] so the reopened axis
    remains wildcarded, matching the computation-message coordinate observation in
    [`spec/10`](../../../spec/10-validation-and-polarity.md#41-the-same-rule-fires-either-type).
    A nonrepeatable target's pointer is the exact empty path; a row target's is outside this
    projection, which answers `none` for it. The list
    order is deterministic only; the observed message channel is a set. Filtered, nested, mixed,
    direct, unbounded, and non-`Sum` shapes remain outside this projection. -/
def plainStarSumReferencedPointers?
    (checked : CheckedNumericComputationOperation model) :
    Except ReferenceProjectionError (Option (List MessagePointer)) :=
  if !checked.core.readingScope.isEmpty then pure none else
  match checked.core.expression with
  | .atom (.numeric (.aggregate .sum source)) =>
      match source.plainStarSumCarrier? with
      | none => pure none
      | some _ => do
          let sourcePointers ← source.referencePointers []
          pure (some (sourcePointers ++ [
            MessagePointer.ofCellAddr { field := checked.core.target.id, path := [] }]))
  | _ => pure none

end CheckedNumericComputationOperation

end A12Kernel
