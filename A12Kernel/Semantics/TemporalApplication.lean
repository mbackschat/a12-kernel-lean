module

public import A12Kernel.Semantics.TemporalTarget

@[expose] public section

/-! # Temporal delta and exact one-target application

This capsule shares only the source-placement mechanism whose meaning agrees for Time, Date, DateTime, and DateRange. Scalar stored text remains kind-indexed while DateRange supplies its own stored type, and each target family retains its own outcome domain. Application preserves exact text and absent versus present-empty placement without reparsing. Document traversal, missing-ancestor creation, repeatable addressing, scheduling, and multi-target application remain separate.
-/

namespace A12Kernel

/-- Prior temporal value used by source-relative delta classification. Empty placement is intentionally not represented here. -/
inductive PriorTemporalTarget (Stored : Type) where
  | empty
  | filled (value : Stored)
  | unconverted (value : Stored)
  deriving Repr, DecidableEq

/-- Shared source-relative value/clear action for temporal families without a target-error branch. -/
inductive TemporalValueDelta (Stored : Type) where
  | value (stored : Stored)
  | cleared
  deriving Repr, DecidableEq

namespace TemporalValueDelta

/-- Classify one accepted stored temporal value relative to the source. -/
def projectValue [DecidableEq Stored] (value : Stored) :
    PriorTemporalTarget Stored → Option (TemporalValueDelta Stored)
  | .empty => some (.value value)
  | .unconverted _ => some (.value value)
  | .filled previous =>
      if value = previous then none else some (.value value)

/-- Classify an outcome that stores no value relative to the source. -/
def projectNoValue :
    PriorTemporalTarget Stored → Option (TemporalValueDelta Stored)
  | .empty => none
  | .filled _ | .unconverted _ => some .cleared

end TemporalValueDelta

/-- Exact state of one stored date-bearing or scalar temporal target cell. The stored type keeps target families distinct. -/
inductive TemporalTargetState (Stored : Type) where
  | absent
  | presentEmpty
  | presentValue (value : Stored)
  | presentUnconverted (value : Stored)
  deriving Repr, DecidableEq

namespace TemporalTargetState

/-- Empty a present target in place without creating an absent target. -/
def clearValue :
    TemporalTargetState Stored → TemporalTargetState Stored
  | .absent => .absent
  | .presentEmpty | .presentValue _ | .presentUnconverted _ => .presentEmpty

/-- Apply one retained CLEARED result action. Classification already happened against the source, so the destination target exists empty even when it was absent. -/
def applyRetainedClear :
    TemporalTargetState Stored → TemporalTargetState Stored
  | .absent | .presentEmpty | .presentValue _ | .presentUnconverted _ => .presentEmpty

/-- Return the exact stored temporal value when this state contains one. -/
def storedValue : TemporalTargetState Stored → Option Stored
  | .presentValue value | .presentUnconverted value => some value
  | .absent | .presentEmpty => none

/-- Return a stored value compatible with computed typed identity. Unconverted ingress remains source-filled but differs from a computed temporal object (spec/09 §3.3). -/
def computedValue : TemporalTargetState Stored → Option Stored
  | .presentValue value => some value
  | .absent | .presentEmpty | .presentUnconverted _ => none

/-- Report whether the target cell exists independently of its stored value. -/
def isPresent : TemporalTargetState Stored → Bool
  | .absent => false
  | .presentEmpty | .presentValue _ | .presentUnconverted _ => true

/-- Forget placement while retaining the source value needed for delta classification. -/
def toDeltaPrior :
    TemporalTargetState Stored → PriorTemporalTarget Stored
  | .presentValue value => .filled value
  | .presentUnconverted value => .unconverted value
  | .absent | .presentEmpty => .empty

end TemporalTargetState

/-- Exact caller-supplied target-key projection used by date-bearing and scalar temporal whole-result application. Scalar callers retain the `FieldId` default; addressed callers select `CellAddr` explicitly. -/
abbrev TemporalComputationDestination (Stored : Type)
    (Target : Type := FieldId) :=
  Target → TemporalTargetState Stored

namespace TemporalComputationDestination

/-- Replace one temporal target projection while preserving every other field. -/
def update {Target : Type} [DecidableEq Target]
    (destination : TemporalComputationDestination Stored Target)
    (target : Target) (state : TemporalTargetState Stored) :
    TemporalComputationDestination Stored Target :=
  fun candidate => if candidate = target then state else destination candidate

/-- Apply one source-classified CLEARED action without reclassifying it against the destination. -/
def applyRetainedClear {Target : Type} [DecidableEq Target]
    (destination : TemporalComputationDestination Stored Target)
    (target : Target) : TemporalComputationDestination Stored Target :=
  destination.update target (destination target).applyRetainedClear

end TemporalComputationDestination

/-- Time-specific prior target value. -/
abbrev PriorTimeTarget := PriorTemporalTarget StoredTime

/-- Time has the shared value/clear delta domain. -/
abbrev TimeDelta := TemporalValueDelta StoredTime

/-- Exact state of one Time target cell. -/
abbrev TimeTargetState := TemporalTargetState StoredTime

namespace TimeTargetState

/-- Recover the stored Time exactly when the target currently has a nonempty value. -/
def storedValue : TimeTargetState → Option StoredTime :=
  TemporalTargetState.storedValue

end TimeTargetState

namespace TimeTargetOutcome

/-- Project one rich Time outcome relative to exact prior source placement. -/
def projectDelta (outcome : TimeTargetOutcome)
    (prior : PriorTimeTarget) : Option TimeDelta :=
  match outcome with
  | .accepted value => TemporalValueDelta.projectValue value prior
  | .noValue | .poison _ => TemporalValueDelta.projectNoValue prior

/-- Apply one Time outcome without reparsing its stored text. -/
def applyTo : TimeTargetOutcome → TimeTargetState → TimeTargetState
  | .accepted value, _ => .presentValue value
  | .noValue, prior => prior.clearValue
  | .poison _, prior => prior.clearValue

end TimeTargetOutcome

/-- Shared source-relative action for temporal families whose target can reject a rendered attempt,
which it retains exactly. -/
inductive TemporalErroredDelta (Stored Error : Type) where
  | value (stored : Stored)
  | cleared
  | errored (attempted : Stored) (cause : Error)
  deriving Repr, DecidableEq

namespace TemporalErroredDelta

/-- Lift a shared value/clear action into the error-bearing delta domain. -/
def ofValueDelta :
    Option (TemporalValueDelta Stored) → Option (TemporalErroredDelta Stored Error)
  | none => none
  | some (.value stored) => some (.value stored)
  | some .cleared => some .cleared

/-- Classify an accepted stored value relative to the source value. -/
def projectValue [DecidableEq Stored] (value : Stored) (prior : PriorTemporalTarget Stored) :
    Option (TemporalErroredDelta Stored Error) :=
  ofValueDelta (TemporalValueDelta.projectValue value prior)

/-- Classify an outcome that stores no value relative to the source value. -/
def projectNoValue (prior : PriorTemporalTarget Stored) :
    Option (TemporalErroredDelta Stored Error) :=
  ofValueDelta (TemporalValueDelta.projectNoValue prior)

end TemporalErroredDelta

/-- Date-specific prior target value. -/
abbrev PriorFullDateTarget := PriorTemporalTarget StoredDate

/-- Source-relative action for one checked full-Date outcome. -/
abbrev FullDateDelta := TemporalErroredDelta StoredDate FullDateTargetError

namespace FullDateTargetOutcome

/-- Classify one rich target outcome relative to the computation source. Accepted values are change-sensitive; target errors are unconditional; quiet no-value and poison clear only a source-filled target. -/
def projectDelta (outcome : FullDateTargetOutcome)
    (prior : PriorFullDateTarget) : Option FullDateDelta :=
  match outcome with
  | .accepted value => TemporalErroredDelta.projectValue value prior
  | .errored attempted cause => some (.errored attempted cause)
  | .noValue | .poison _ => TemporalErroredDelta.projectNoValue prior

/-- Exact stored value supplied by an accepted outcome, independently of placement. -/
def appliedValue : FullDateTargetOutcome → Option StoredDate
  | .accepted value => some value
  | .noValue | .errored _ _ | .poison _ => none

end FullDateTargetOutcome

/-- Exact state of one full-Date target cell. -/
abbrev FullDateTargetState := TemporalTargetState StoredDate

namespace FullDateTargetState

/-- Date specialization of placement-preserving clearing. -/
def clearValue : FullDateTargetState → FullDateTargetState :=
  TemporalTargetState.clearValue

/-- Date specialization of stored-value projection. -/
def storedValue : FullDateTargetState → Option StoredDate :=
  TemporalTargetState.storedValue

/-- Date specialization of placement presence. -/
def isPresent : FullDateTargetState → Bool :=
  TemporalTargetState.isPresent

/-- Date specialization of source-relative prior projection. -/
def toDeltaPrior :
    FullDateTargetState → PriorFullDateTarget :=
  TemporalTargetState.toDeltaPrior

end FullDateTargetState

namespace FullDateTargetOutcome

/-- Apply one checked full-Date outcome to an exact target cell. Accepted text creates or overwrites the value; every other outcome clears an existing target in place and leaves absence unchanged. -/
def applyTo : FullDateTargetOutcome → FullDateTargetState → FullDateTargetState
  | .accepted value, _ => .presentValue value
  | .noValue, prior => prior.clearValue
  | .errored _ _, prior => prior.clearValue
  | .poison _, prior => prior.clearValue

end FullDateTargetOutcome

/-- DateTime-specific prior target value. -/
abbrev PriorDateTimeTarget := PriorTemporalTarget StoredDateTime

/-- Source-relative action for one checked DateTime outcome. -/
abbrev DateTimeDelta := TemporalErroredDelta StoredDateTime DateTimeTargetError

/-- Exact state of one DateTime target cell. -/
abbrev DateTimeTargetState := TemporalTargetState StoredDateTime

namespace DateTimeTargetState

/-- DateTime specialization of placement-preserving clearing. -/
def clearValue : DateTimeTargetState → DateTimeTargetState :=
  TemporalTargetState.clearValue

/-- DateTime specialization of stored-value projection. -/
def storedValue : DateTimeTargetState → Option StoredDateTime :=
  TemporalTargetState.storedValue

/-- DateTime specialization of placement presence. -/
def isPresent : DateTimeTargetState → Bool :=
  TemporalTargetState.isPresent

/-- DateTime specialization of source-relative prior projection. -/
def toDeltaPrior :
    DateTimeTargetState → PriorDateTimeTarget :=
  TemporalTargetState.toDeltaPrior

end DateTimeTargetState

namespace DateTimeTargetOutcome

/-- Classify one rich DateTime target outcome relative to the computation source. Accepted text is change-sensitive; target errors are unconditional; quiet no-value and poison clear only a source-filled target. -/
def projectDelta (outcome : DateTimeTargetOutcome)
    (prior : PriorDateTimeTarget) : Option DateTimeDelta :=
  match outcome with
  | .accepted value => TemporalErroredDelta.projectValue value prior
  | .errored attempted cause => some (.errored attempted cause)
  | .noValue | .poison _ => TemporalErroredDelta.projectNoValue prior

/-- Exact stored value supplied by an accepted DateTime outcome, independently of placement. -/
def appliedValue : DateTimeTargetOutcome → Option StoredDateTime
  | .accepted value => some value
  | .noValue | .errored _ _ | .poison _ => none

/-- Apply one checked DateTime outcome to an exact target cell. Accepted text creates or overwrites the value; every other outcome clears an existing target in place and leaves absence unchanged, as for a full Date. -/
def applyTo :
    DateTimeTargetOutcome → DateTimeTargetState → DateTimeTargetState
  | .accepted value, _ => .presentValue value
  | .noValue, prior => prior.clearValue
  | .errored _ _, prior => prior.clearValue
  | .poison _, prior => prior.clearValue

end DateTimeTargetOutcome

namespace DateRangeTargetOutcome

/-- Apply one DateRange outcome through the existing exact value/clear state without reparsing its stored text or indexing DateRange as a scalar temporal kind. -/
def applyTo :
    DateRangeTargetOutcome → TemporalTargetState StoredDateRange →
      TemporalTargetState StoredDateRange
  | .accepted value, _ => .presentValue value
  | .noValue, prior => TemporalTargetState.clearValue prior
  | .errored _ _, prior => TemporalTargetState.clearValue prior
  | .poison _, prior => TemporalTargetState.clearValue prior

end DateRangeTargetOutcome

end A12Kernel
