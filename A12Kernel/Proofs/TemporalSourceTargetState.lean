module

public import A12Kernel.Elaboration.TemporalComputationResult
import all A12Kernel.Elaboration.TemporalComputationResult

@[expose] public section

/-! # Nonrepeatable temporal source target-state laws -/

namespace A12Kernel

theorem sourceNonemptyStoredTargetState_absent
    (input : CheckedDocument model) (field : FieldId)
    (makeStored : (text : String) → text ≠ "" → Stored)
    (absent : input.source.cells.find? (fun cell =>
      cell.address == ({ field, path := [] } : CellAddr)) = none) :
    input.sourceNonemptyStoredTargetState field makeStored = .absent := by
  simp [CheckedDocument.sourceNonemptyStoredTargetState,
    CheckedDocument.sourceNonemptyStoredTargetStateAt, absent]

theorem sourceNonemptyStoredTargetState_empty
    (input : CheckedDocument model) (field : FieldId)
    (makeStored : (text : String) → text ≠ "" → Stored)
    (cell : ClassifiedCellInput)
    (found : input.source.cells.find? (fun candidate =>
      candidate.address == ({ field, path := [] } : CellAddr)) = some cell)
    (empty : cell.stored = "") :
    input.sourceNonemptyStoredTargetState field makeStored = .presentEmpty := by
  simp [CheckedDocument.sourceNonemptyStoredTargetState,
    CheckedDocument.sourceNonemptyStoredTargetStateAt, found, empty]

theorem sourceNonemptyStoredTargetState_nonempty
    (input : CheckedDocument model) (field : FieldId)
    (makeStored : (text : String) → text ≠ "" → Stored)
    (cell : ClassifiedCellInput)
    (found : input.source.cells.find? (fun candidate =>
      candidate.address == ({ field, path := [] } : CellAddr)) = some cell)
    (nonempty : cell.stored ≠ "")
    (classified : cell.sourceRepresentation = .classified) :
    input.sourceNonemptyStoredTargetState field makeStored =
      .presentValue (makeStored cell.stored nonempty) := by
  simp [CheckedDocument.sourceNonemptyStoredTargetState,
    CheckedDocument.sourceNonemptyStoredTargetStateAt, found, nonempty, classified]

theorem sourceDateRangeTargetState_nonempty
    (input : CheckedDocument model) (field : FieldId)
    (cell : ClassifiedCellInput)
    (found : input.source.cells.find? (fun candidate =>
      candidate.address == ({ field, path := [] } : CellAddr)) = some cell)
    (nonempty : cell.stored ≠ "")
    (classified : cell.sourceRepresentation = .classified) :
    input.sourceDateRangeTargetState field =
      .presentValue ({ text := cell.stored, nonempty } : StoredDateRange) := by
  simp [CheckedDocument.sourceDateRangeTargetState,
    CheckedDocument.sourceDateRangeTargetStateAt,
    CheckedDocument.sourceNonemptyStoredTargetStateAt, found, nonempty, classified]

end A12Kernel
