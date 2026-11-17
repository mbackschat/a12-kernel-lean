module

public import A12Kernel.Elaboration.CheckedIndexPreliminary
import all A12Kernel.Elaboration.CheckedIndexPreliminaryCore
import all A12Kernel.Elaboration.CheckedIndexPreliminary
import all A12Kernel.Elaboration.CheckedDocument
import all A12Kernel.Elaboration.ValidationRelevance
import all A12Kernel.Elaboration.GroupPresenceInput

@[expose] public section

/-! # Checked full and partial generated-preliminary laws -/

namespace A12Kernel

private theorem Except.map_after_mapError
    (result : Except ε α) (mapError : ε → δ) (mapValue : α → β) :
    (result.mapError mapError).map mapValue =
      (result.map mapValue).mapError mapError := by
  cases result <;> rfl

@[simp] theorem indexPreliminary_mandatory_contract :
    IndexPreliminaryKind.mandatory.cause = .indexRequired ∧
      IndexPreliminaryKind.mandatory.verdict = .fired .omission ∧
      IndexPreliminaryKind.mandatory.errorCode = "mandatoryField" := by
  simp [IndexPreliminaryKind.cause, IndexPreliminaryKind.verdict,
    IndexPreliminaryKind.errorCode]

@[simp] theorem indexPreliminary_unique_contract :
    IndexPreliminaryKind.unique.cause = .duplicateIndex ∧
      IndexPreliminaryKind.unique.verdict = .fired .value ∧
      IndexPreliminaryKind.unique.errorCode = "uniqueIndex" := by
  simp [IndexPreliminaryKind.cause, IndexPreliminaryKind.verdict,
    IndexPreliminaryKind.errorCode]

/-- Away from an injected default, preliminary findings alter only the addressed finding list; the base parsed payload remains available for duplicate-index content. -/
theorem checkedIndexPreliminary_preserves_parsed
    (preliminary : CheckedIndexPreliminary model) (address : CellAddr)
    (notDefaulted : preliminary.defaultStoredAt? address = none) :
    (preliminary.readAuthoredValidation address).map (·.parsed) =
      (preliminary.base.read address).map (·.parsed) := by
  unfold CheckedIndexPreliminary.readAuthoredValidation
  unfold CheckedIndexPreliminary.readPreparedCell
  cases readResult : preliminary.base.read address with
  | error error => rfl
  | ok cell =>
      simp only [bind, Except.bind, Except.map]
      unfold CheckedIndexPreliminary.stagedCell
      have noDefault :
          preliminary.defaulted.find? (fun defaulted =>
            defaulted.address == address) = none := by
        simpa [CheckedIndexPreliminary.defaultStoredAt?] using notDefaulted
      rw [noDefault]
      unfold CheckedIndexPreliminary.annotateCell
      cases preliminary.findingAt? address <;> rfl

/-- A selected injected default reads as its exact stored Enumeration token when no independent finding shadows it. -/
theorem checkedIndexPreliminary_default_read
    (preliminary : CheckedIndexPreliminary model) (address : CellAddr)
    (defaulted : CheckedIndexDefault) (base : CheckedCell)
    (selected : preliminary.defaulted.find? (fun candidate =>
      candidate.address == address) = some defaulted)
    (baseRead : preliminary.base.read address = .ok base)
    (noFinding : preliminary.findingAt? address = none) :
    preliminary.readAuthoredValidation address =
      .ok (checkAdmittedRawCell (.parsed (.enum defaulted.stored))) := by
  unfold CheckedIndexPreliminary.readAuthoredValidation
  unfold CheckedIndexPreliminary.readPreparedCell
  rw [baseRead]
  simp only [bind, Except.bind]
  unfold CheckedIndexPreliminary.stagedCell
  rw [selected]
  unfold CheckedIndexPreliminary.annotateCell
  rw [noFinding]
  rfl

/-- Validation and computation receive the same prepared cell; their distinct observation phases alone decide whether a generated required finding is visible. -/
@[simp] theorem checkedIndexPreliminary_computation_read_exact
    (preliminary : CheckedIndexPreliminary model) (address : CellAddr) :
    preliminary.readComputation address =
      preliminary.readAuthoredValidation address := by
  rfl

theorem checkedPartialPreliminary_annotation_preserves_parsed
    (view : CheckedPartialPreliminary model) (address : CellAddr)
    (relevant : view.isAddressRelevant address = true)
    (available : view.silentlyUnavailable.contains address = false) :
    (view.readAuthoredValidation address).map
        (fun read => match read with
          | .checked cell => cell.parsed
          | .silentlyUnavailable => none) =
      (view.index.readAuthoredValidation address |>.mapError
        CheckedIndexPreliminaryError.document).map (·.parsed) := by
  unfold CheckedPartialPreliminary.readAuthoredValidation
  simp only [relevant, available]
  cases readResult : view.index.readAuthoredValidation address with
  | error error => rfl
  | ok cell =>
      simp only [Except.mapError, Except.map]
      unfold CheckedPartialPreliminary.annotateRequiredCell
      cases verdictResult : view.requiredVerdictAt? address with
      | none => rfl
      | some verdict =>
          cases verdict with
          | notFired => rfl
          | unknown => rfl
          | fired polarity =>
              cases polarity <;> rfl

/-- At an available relevant address, the partial preliminary view changes only addressed findings. Relevance selection and both generated channels preserve the parsed base payload. -/
theorem checkedPartialPreliminary_preserves_parsed
    (view : CheckedPartialPreliminary model) (address : CellAddr)
    (relevant : view.isAddressRelevant address = true)
    (available : view.silentlyUnavailable.contains address = false)
    (notDefaulted : view.index.defaultStoredAt? address = none) :
    (view.readAuthoredValidation address).map
        (fun read => match read with
          | .checked cell => cell.parsed
          | .silentlyUnavailable => none) =
      (view.index.base.read address |>.mapError
        CheckedIndexPreliminaryError.document).map (·.parsed) := by
  rw [checkedPartialPreliminary_annotation_preserves_parsed
    view address relevant available]
  rw [Except.map_after_mapError, Except.map_after_mapError]
  exact congrArg
    (fun result =>
      result.mapError CheckedIndexPreliminaryError.document)
    (checkedIndexPreliminary_preserves_parsed view.index address notDefaulted)

/-- At one relevant available address, the ordinary partial projection applies exactly the same index-then-required annotations as `annotateAuthoredCell` whenever its authored read starts from the same caller-supplied cell. -/
theorem checkedPartialPreliminary_available_read_of_index_annotation
    (view : CheckedPartialPreliminary model) (address : CellAddr)
    (cell : CheckedCell)
    (relevant : view.isAddressRelevant address = true)
    (available : view.silentlyUnavailable.contains address = false)
    (read : view.index.readAuthoredValidation address =
      .ok (view.index.annotateCell address cell)) :
    view.readAuthoredValidation address =
      .ok (.checked (view.annotateAuthoredCell address cell)) := by
  unfold CheckedPartialPreliminary.readAuthoredValidation
  simp only [relevant, available, read, Except.mapError]
  rfl

/-- Silent default suppression is a distinct call-local read outcome, not a fabricated formal cause. -/
theorem checkedPartialPreliminary_silent_read
    (view : CheckedPartialPreliminary model) (address : CellAddr)
    (relevant : view.isAddressRelevant address = true)
    (silent : view.silentlyUnavailable.contains address = true) :
    view.readAuthoredValidation address = .ok .silentlyUnavailable := by
  have member : address ∈ view.silentlyUnavailable := by
    simpa using silent
  simp [CheckedPartialPreliminary.readAuthoredValidation, relevant, member]
  rfl

/-- Every cause-free unavailable address belongs to the normalized partial relevance set; excluded defaults cannot leak into group state through this channel. -/
theorem checkedPartialPreliminary_silent_is_relevant
    (view : CheckedPartialPreliminary model) (address : CellAddr)
    (silent : address ∈ view.silentlyUnavailable) :
    view.isAddressRelevant address = true :=
  view.silentRelevant address silent

/-- A successful partial group projection carries exactly the relevance derived from the view's normalized entity set; callers cannot relabel the selected slice. -/
theorem checkedPartialPreliminary_groupPresence_relevance
    (view : CheckedPartialPreliminary model)
    (groupPath : GroupPath) (environment : Env)
    (structuralError : Bool) :
    (view.groupPresenceInput groupPath environment structuralError).map
        (fun input => input.relevance) =
      (view.groupPresenceInput groupPath environment structuralError).map
        (fun _ =>
          view.relevance.groupRelevance model groupPath environment) := by
  cases result :
      view.groupPresenceInput groupPath environment structuralError with
  | error error => rfl
  | ok input =>
      simp only [Except.map]
      unfold CheckedPartialPreliminary.groupPresenceInput at result
      unfold CheckedDocument.groupPresenceInputFromSlice FlatModel.groupPresenceInputFromSlice at result
      split at result
      · contradiction
      · split at result
        · contradiction
        · injection result with result
          subst input
          rfl

end A12Kernel
