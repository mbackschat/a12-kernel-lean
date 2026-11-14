module

public import A12Kernel.Semantics.FlatValidation
public import A12Kernel.Semantics.DateRangeOverlap
public import A12Kernel.Elaboration.FullDateInput
import all A12Kernel.Semantics.FlatValidation
import all A12Kernel.Semantics.DateRangeOverlap
import all A12Kernel.Elaboration.FullDateInput

@[expose] public section

/-! # Admitted temporal payload laws -/

namespace A12Kernel

/-- The same clean checked Date payload, in a field whose format is a date, supplies exact comparison identity and fixed direct numeric components. -/
theorem flatTemporalDate_projects_instant_and_component
    (context : FlatContext) (field : FlatTemporalField)
    (date : DateValue)
    (part : DateNumericPart)
    (family : field.components.family? = some .date)
    (observed : context.observeValidationAt field.id =
      .value (.temporal (.date date))) :
    context.resolveTemporalComparisonOperand field = .value date.instant true ∧
      context.resolveDateNumericOperand field part =
        .value (part.extract date.parts) .fixed := by
  simp only [FlatContext.observeValidationAt, FlatContext.observeAt] at observed
  simp [FlatContext.observeValidationAt, FlatContext.observeAt,
    FlatContext.resolveTemporalComparisonOperand, FlatContext.resolveTemporalFieldBy,
    FlatTemporalField.holdsValue, FlatContext.resolveDateNumericOperand, FlatContext.resolveTemporalNumericOperandBy, CellObservation.asTemporalNumericOperand, observed, family,
    TemporalValue.kind, TemporalValue.instant, DateNumericPart.projectTemporal?, TemporalValue.dateParts?]

/-- The universal range reaches the established resolved range whenever both endpoint projections succeed. -/
theorem dateRangeValue_toResolvedDateRange_of_endpoints
    (value : DateRangeValue) (start finish : FullDate)
    (startResolved : value.start.toFullDate? = some start)
    (finishResolved : value.finish.toFullDate? = some finish) :
    value.toResolvedDateRange? = some { start, finish } := by
  simp [DateRangeValue.toResolvedDateRange?, startResolved, finishResolved]

/-- Every successfully resolved stored Date retains the exact decoded components supplied by the input boundary. -/
theorem resolveStoredDate_identity
    (profile : ModelZone.ConcreteProfile) (date : CivilDate)
    (value : DateValue)
    (resolved : profile.resolveStoredDate? date = some value) :
    value.parts = date.parts := by
  unfold ModelZone.ConcreteProfile.resolveStoredDate? at resolved
  change (FullDate.ofCivil? date).bind (fun full =>
    (LocalDateTime.ofDateHms? full 0 0 0).bind (fun localDateTime =>
      (profile.resolveLocal? localDateTime).bind fun instant => some {
        instant, parts := date.parts })) = some value at resolved
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at resolved
  rcases resolved with ⟨_, _, _, _, _, _, rfl⟩
  simp

/-- The same clean checked DateTime payload, in a field whose format is a complete instant, supplies exact comparison identity and both fixed numeric component families. -/
theorem flatTemporalDateTime_projects_all_consumers
    (context : FlatContext) (field : FlatTemporalField)
    (instant : Instant) (date : DateParts) (time : TimeOfDay)
    (datePart : DateNumericPart)
    (timePart : TimeNumericPart)
    (family : field.components.family? = some .dateTime)
    (observed : context.observeValidationAt field.id =
      .value (.temporal (.dateTime instant date time))) :
    context.resolveTemporalComparisonOperand field = .value instant true ∧
      context.resolveDateNumericOperand field datePart =
        .value (datePart.extract date) .fixed ∧
      context.resolveTimeNumericOperand field timePart =
        .value (timePart.extract time) .fixed := by
  simp only [FlatContext.observeValidationAt, FlatContext.observeAt] at observed
  simp [FlatContext.observeValidationAt, FlatContext.observeAt,
    FlatContext.resolveTemporalComparisonOperand, FlatContext.resolveTemporalFieldBy,
    FlatTemporalField.holdsValue, FlatContext.resolveDateNumericOperand, FlatContext.resolveTemporalNumericOperandBy, CellObservation.asTemporalNumericOperand,
    FlatContext.resolveTimeNumericOperand, observed, family,
    TemporalValue.kind, TemporalValue.instant, DateNumericPart.projectTemporal?, TemporalValue.dateParts?,
    TemporalValue.time?]

end A12Kernel
