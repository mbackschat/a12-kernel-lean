module

public import A12Kernel.Elaboration.TemporalValueComputationApplication

@[expose] public section

/-! # Error-bearing temporal whole-result application

This capsule shares the immutable clear/error/change fold used by temporal targets with target-local rejection. FullDate and DateRange retain their own payloads, destination aliases, outcome transitions, and application-error types.
-/

namespace A12Kernel

namespace TemporalErroredComputationRunView

/-- Targets consumed by error-bearing application; unchanged successes and residual messages are absent. -/
def actionTargets {Target : Type}
    (view : TemporalComputationRunView ComputedInstance ComputedError
      ResidualMessage Target)
    (errorTarget : ComputedError → Target)
    (changedTarget : ComputedInstance → Target) : List Target :=
  view.cleared ++ view.withErrors.map errorTarget ++
    view.withChanges.map changedTarget

/-- Source-compatible alias for the shared exact temporal target-key duplicate scan. -/
def firstDuplicateTarget? {Target : Type} [DecidableEq Target]
    (targets : List Target) : Option Target :=
  TemporalComputationApplicationTarget.firstDuplicate? targets

/-- Apply retained clears, rejected attempts, then source-relative changed successes. Duplicate targets fail before destination lookup. -/
def applyTo {Target : Type} [DecidableEq Target]
    (view : TemporalComputationRunView ComputedInstance ComputedError
      ResidualMessage Target)
    (destination : Destination)
    (errorTarget : ComputedError → Target)
    (changedTarget : ComputedInstance → Target)
    (duplicateError : Target → ApplicationError)
    (applyRetainedClear : Destination → Target → Destination)
    (applyError : Destination → ComputedError → Destination)
    (applyChanged : Destination → ComputedInstance → Destination) :
    Except ApplicationError Destination :=
  match TemporalComputationApplicationTarget.firstDuplicate?
      (actionTargets view errorTarget changedTarget) with
  | some duplicate => .error (duplicateError duplicate)
  | none =>
      let afterCleared := view.cleared.foldl applyRetainedClear destination
      let afterErrors := view.withErrors.foldl applyError afterCleared
      .ok (view.withChanges.foldl applyChanged afterErrors)

end TemporalErroredComputationRunView

/-- Exact caller-supplied target-state projection shared by root and addressed FullDate fragments. -/
abbrev FullDateComputationDestination (Target : Type := FieldId) :=
  TemporalComputationDestination StoredDate Target

namespace FullDateComputationDestination

def update {Target : Type} [DecidableEq Target]
    (destination : FullDateComputationDestination Target)
    (target : Target) (state : FullDateTargetState) :
    FullDateComputationDestination Target :=
  TemporalComputationDestination.update destination target state

def applyOutcome {Target : Type} [DecidableEq Target]
    (destination : FullDateComputationDestination Target)
    (target : Target) (outcome : FullDateTargetOutcome) :
    FullDateComputationDestination Target :=
  destination.update target (outcome.applyTo (destination target))

def applyRetainedClear {Target : Type} [DecidableEq Target]
    (destination : FullDateComputationDestination Target)
    (target : Target) : FullDateComputationDestination Target :=
  TemporalComputationDestination.applyRetainedClear destination target

end FullDateComputationDestination

namespace FullDateComputationRunView

inductive FullDateComputationRunApplicationError
    (Target : Type := FieldId) where
  | duplicateActionTarget (field : Target)
  | targetField (field : Target) (cause : ResolveError)
  | nonFullDateTarget (field : Target)
  | repeatableTarget (field : Target)
  deriving Repr, DecidableEq

def actionTargets {Target : Type}
    (view : FullDateComputationRunView ResidualMessage Target) :
    List Target :=
  TemporalErroredComputationRunView.actionTargets view
    (fun computed => computed.targetField)
    (fun computed => computed.targetField)

def applyTo {Target : Type} [DecidableEq Target]
    (view : FullDateComputationRunView ResidualMessage Target)
    (destination : FullDateComputationDestination Target) :
    Except (FullDateComputationRunApplicationError Target)
      (FullDateComputationDestination Target) :=
  TemporalErroredComputationRunView.applyTo view destination
    (fun computed => computed.targetField)
    (fun computed => computed.targetField)
    FullDateComputationRunApplicationError.duplicateActionTarget
    FullDateComputationDestination.applyRetainedClear
    (fun current computed => current.applyOutcome computed.targetField
      (.errored computed.attempted computed.cause))
    (fun current computed => current.applyOutcome computed.targetField
      (.accepted computed.value))

/-- A complete-Date target is its declared complete-date component set, per the shared family predicate. -/
private def acceptsActionKind : FieldKind → Bool :=
  TemporalComputationApplicationTarget.acceptsDeclaredComponents TemporalComponents.fullDate

@[no_expose] def validateActionTargets (model : FlatModel) (targets : List FieldId) :
    Except FullDateComputationRunApplicationError Unit :=
  TemporalComputationApplicationTarget.validateAllNonrepeatable
    model acceptsActionKind FullDateComputationRunApplicationError.targetField
    FullDateComputationRunApplicationError.nonFullDateTarget
    FullDateComputationRunApplicationError.repeatableTarget targets

/-- Apply one retained nonrepeatable FullDate result to the exact root Date-state projection of a separately supplied checked destination. The retained result is not model-indexed, so source/destination model compatibility remains a caller precondition. -/
def applyToChecked (view : FullDateComputationRunView ResidualMessage)
    (destination : CheckedDocument model) :
    Except FullDateComputationRunApplicationError
      FullDateComputationDestination :=
  match FieldId.firstDuplicate? view.actionTargets with
  | some duplicate => .error (.duplicateActionTarget duplicate)
  | none => do
      validateActionTargets model view.actionTargets
      view.applyTo destination.sourceFullDateTargetState

end FullDateComputationRunView

/-- Exact caller-supplied target-state projection shared by scalar and addressed DateRange fragments. -/
abbrev DateRangeComputationDestination (Target : Type := FieldId) :=
  TemporalComputationDestination StoredDateRange Target

namespace DateRangeComputationDestination

def update {Target : Type} [DecidableEq Target]
    (destination : DateRangeComputationDestination Target)
    (target : Target) (state : TemporalTargetState StoredDateRange) :
    DateRangeComputationDestination Target :=
  TemporalComputationDestination.update destination target state

def applyOutcome {Target : Type} [DecidableEq Target]
    (destination : DateRangeComputationDestination Target)
    (target : Target) (outcome : DateRangeTargetOutcome) :
    DateRangeComputationDestination Target :=
  destination.update target (outcome.applyTo (destination target))

def applyRetainedClear {Target : Type} [DecidableEq Target]
    (destination : DateRangeComputationDestination Target)
    (target : Target) : DateRangeComputationDestination Target :=
  TemporalComputationDestination.applyRetainedClear destination target

end DateRangeComputationDestination

namespace DateRangeComputationRunView

inductive DateRangeComputationRunApplicationError
    (Target : Type := FieldId) where
  | duplicateActionTarget (field : Target)
  | targetField (field : Target) (cause : ResolveError)
  | nonDateRangeTarget (field : Target)
  | repeatableTarget (field : Target)
  deriving Repr, DecidableEq

def actionTargets {Target : Type}
    (view : DateRangeComputationRunView ResidualMessage Target) :
    List Target :=
  TemporalErroredComputationRunView.actionTargets view
    (fun computed => computed.targetField)
    (fun computed => computed.targetField)

def applyTo {Target : Type} [DecidableEq Target]
    (view : DateRangeComputationRunView ResidualMessage Target)
    (destination : DateRangeComputationDestination Target) :
    Except (DateRangeComputationRunApplicationError Target)
      (DateRangeComputationDestination Target) :=
  TemporalErroredComputationRunView.applyTo view destination
    (fun computed => computed.targetField)
    (fun computed => computed.targetField)
    DateRangeComputationRunApplicationError.duplicateActionTarget
    DateRangeComputationDestination.applyRetainedClear
    (fun current computed => current.applyOutcome computed.targetField
      (.errored computed.attempted computed.cause))
    (fun current computed => current.applyOutcome computed.targetField
      (.accepted computed.value))

/-- Validate one retained action against the nonrepeatable DateRange target boundary represented by this result. -/
def validateActionTarget (model : FlatModel) (target : FieldId) :
    Except DateRangeComputationRunApplicationError Unit :=
  TemporalComputationApplicationTarget.validateNonrepeatable
    model target (· == .dateRange)
    DateRangeComputationRunApplicationError.targetField
    DateRangeComputationRunApplicationError.nonDateRangeTarget
    DateRangeComputationRunApplicationError.repeatableTarget

/-- Validate every unique DateRange action target before reading the destination projection. -/
def validateActionTargets (model : FlatModel) : List FieldId →
    Except DateRangeComputationRunApplicationError Unit :=
  TemporalComputationApplicationTarget.validateAllNonrepeatable
    model (· == .dateRange)
    DateRangeComputationRunApplicationError.targetField
    DateRangeComputationRunApplicationError.nonDateRangeTarget
    DateRangeComputationRunApplicationError.repeatableTarget

/-- Apply one retained nonrepeatable DateRange result to a separately supplied checked destination. The returned function is the exact root DateRange-state projection, not a reconstructed document. The retained result is not model-indexed, so source/destination model compatibility remains a caller precondition. -/
def applyToChecked (view : DateRangeComputationRunView ResidualMessage)
    (destination : CheckedDocument model) :
    Except DateRangeComputationRunApplicationError
      DateRangeComputationDestination :=
  match FieldId.firstDuplicate? view.actionTargets with
  | some duplicate => .error (.duplicateActionTarget duplicate)
  | none => do
      validateActionTargets model view.actionTargets
      view.applyTo destination.sourceDateRangeTargetState

end DateRangeComputationRunView

end A12Kernel
