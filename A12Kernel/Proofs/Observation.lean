module

public import A12Kernel.Semantics.Observation
import all A12Kernel.Semantics.Observation

@[expose] public section

/-! # A12Kernel.Proofs.Observation — cell-boundary invariants and phase laws -/

namespace A12Kernel

/-- Every parser-result projection satisfies the placement/value invariant independently of its admission policy. -/
theorem checkRawCellWith_wellFormed (classify : α → Except BaseFormalCause (Option β))
    (raw : RawCell α) : (checkRawCellWith classify raw).WellFormed := by
  cases raw with
  | empty | presentEmpty | rejected =>
      simp [checkRawCellWith, CheckedCell.WellFormed]
  | parsed value =>
      cases classified : classify value <;>
        simp [checkRawCellWith, classified, CheckedCell.WellFormed]

theorem formalCheck_wellFormed (policy : FieldPolicy) (raw : RawCell) :
    (formalCheck policy raw).WellFormed := by
  exact checkRawCellWith_wellFormed _ raw

/-- Identity admission for an already-decoded typed value retains that value exactly. -/
theorem checkAdmittedRawCell_parsed (value : α) :
    checkAdmittedRawCell (.parsed value) =
      ({ rawPresent := true, parsed := some value, findings := [] } : CheckedCell α) := by
  rfl

/-- The admitted typed parser-result route satisfies the shared checked-cell invariant. -/
theorem checkAdmittedRawCell_wellFormed (raw : RawCell α) :
    (checkAdmittedRawCell raw).WellFormed := by
  exact checkRawCellWith_wellFormed _ raw

/-- Every phase reads an admitted typed value exactly; no scalar normalization or substitution is introduced. -/
theorem observeAdmittedRawCell_parsed (phase : Phase) (value : α) :
    observeAdmittedRawCell phase (.parsed value) = .value value := by
  cases phase <;> rfl

/-- Typed parser rejection preserves its cause as validation unavailability, except a wide Base Year's
date-format finding, which reads as empty. -/
theorem observeAdmittedRawCell_rejected_validation
    (cause : BaseFormalCause) (ordinary : cause ≠ .wideBaseYearDateFormat) :
    observeAdmittedRawCell .validation (.rejected cause : RawCell α) =
      .unknown cause.toFormalCause := by
  cases cause <;> first | contradiction | rfl

/-- Typed parser rejection preserves its cause as computation poison, except a wide Base Year's
date-format finding, which a computation reads as empty. -/
theorem observeAdmittedRawCell_rejected_computation
    (cause : BaseFormalCause) (ordinary : cause ≠ .wideBaseYearDateFormat) :
    observeAdmittedRawCell .computation (.rejected cause : RawCell α) =
      .poison cause.toFormalCause := by
  cases cause <;> first | contradiction | rfl

/-- A wide Base Year's date-format finding reads as empty in both phases. -/
theorem wideBaseYearDateFormat_reads_empty (phase : Phase) :
    observeAdmittedRawCell phase (.rejected .wideBaseYearDateFormat : RawCell α) = .empty := by
  cases phase <;> rfl

theorem withFinding_preserves_wellFormed {α : Type} (cell : CheckedCell α)
    (cause : FormalCause)
    (h : cell.WellFormed) : (cell.withFinding cause).WellFormed := by
  exact h

/-- A clean absent cell crosses the shared observation boundary without acquiring a
    kind- or phase-specific substitute. The consuming semantic clause owns that choice. -/
theorem formalCheck_empty_observes_empty (policy : FieldPolicy) (phase : Phase) :
    observeCell phase (formalCheck policy .empty) = .empty := by
  cases phase <;> rfl

/-- A present cell with no raw value preserves its physical placement while carrying no
    evaluation value or finding. -/
theorem formalCheck_presentEmpty_preservesPlacement (policy : FieldPolicy) :
    formalCheck policy .presentEmpty = {
      rawPresent := true
      parsed := none
      findings := [] } := by
  rfl

/-- Present-empty and absent remain different checked cells for every field policy. -/
theorem formalCheck_presentEmpty_notAbsent (policy : FieldPolicy) :
    formalCheck policy .presentEmpty ≠ formalCheck policy .empty := by
  simp [formalCheck, checkRawCellWith]

/-- Present-empty supplies the same unspecified evaluation observation as absence; the
    consuming semantic clause still owns any kind- or operator-specific substitution. -/
theorem formalCheck_presentEmpty_observes_empty (policy : FieldPolicy) (phase : Phase) :
    observeCell phase (formalCheck policy .presentEmpty) = .empty := by
  cases phase <;> rfl

/-- Raw empty String text and a present cell with no raw value share one checked
    present-empty state. -/
theorem formalCheck_parsedEmptyString_eq_presentEmpty :
    formalCheck { kind := .string } (.parsed (.str "")) =
      formalCheck { kind := .string } .presentEmpty := by
  rfl

/-- A parser-boundary empty String supplies the same unspecified evaluation observation
    as an absent raw value while retaining a distinct checked placement. -/
theorem formalCheck_parsedEmptyString_observes_empty (phase : Phase) :
    observeCell phase (formalCheck { kind := .string } (.parsed (.str ""))) = .empty := by
  rw [formalCheck_parsedEmptyString_eq_presentEmpty]
  exact formalCheck_presentEmpty_observes_empty _ phase

/-- A clean synthetic computation cell exposes its parsed value without adding a phase-specific interpretation. -/
theorem computation_observes_clean_value {α : Type} (value : α) :
    observeCell .computation {
      rawPresent := true
      parsed := some value
      findings := [] } = .value value := by
  rfl

/-- A synthetic computation cell with one finding other than the two empty-read ones exposes that finding as poison and ignores its absent parsed payload. -/
theorem computation_observes_single_poison (cause : FormalCause)
    (notRequired : cause ≠ .required) (notWide : cause ≠ .wideBaseYearDateFormat) :
    observeCell .computation ({
      rawPresent := true
      parsed := none
      findings := [cause] } : CheckedCell Value) =
        (.poison cause : CellObservation Value) := by
  cases cause <;> first | contradiction | rfl

/-- Any typed checked cell uses the same validation face for its first formal finding, other than a wide
Base Year's date-format finding. -/
theorem typed_validation_observes_single_unknown (α : Type)
    (cause : FormalCause) (notWide : cause ≠ .wideBaseYearDateFormat) :
    observeCell .validation
      ({ rawPresent := true, parsed := none, findings := [cause] } : CheckedCell α) =
        .unknown cause := by
  cases cause <;> first | contradiction | rfl

/-- Any typed checked cell uses the same computation poison face for a formal finding other than the two empty-read ones. -/
theorem typed_computation_observes_single_poison (α : Type)
    (cause : FormalCause) (notRequired : cause ≠ .required) (notWide : cause ≠ .wideBaseYearDateFormat) :
    observeCell .computation
      ({ rawPresent := true, parsed := none, findings := [cause] } : CheckedCell α) =
        .poison cause := by
  cases cause <;> first | contradiction | rfl

theorem required_empty_observes_unknown_in_validation (policy : FieldPolicy) :
    observeCell .validation ((formalCheck policy .empty).withFinding .required) =
      .unknown .required := by
  rfl

theorem required_empty_observes_empty_in_computation (policy : FieldPolicy) :
    observeCell .computation ((formalCheck policy .empty).withFinding .required) = .empty := by
  rfl

theorem ordinary_finding_still_poisons_computation (policy : FieldPolicy)
    (cause : BaseFormalCause) (ordinary : cause ≠ .wideBaseYearDateFormat) :
    observeCell .computation ((formalCheck policy (.rejected cause)).withFinding .required) =
      .poison cause.toFormalCause := by
  cases cause
  case wideBaseYearDateFormat => contradiction
  all_goals (simp [formalCheck, BaseFormalCause.toFormalCause,
    CheckedCell.withFinding, observeCell] <;> rfl)

end A12Kernel
