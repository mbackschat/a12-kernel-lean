module

public import A12Kernel.Elaboration.ParallelNumericStep
public import A12Kernel.Elaboration.ParallelJoinedRowStep
public import A12Kernel.Elaboration.SelectedIndexPreliminaries
import all A12Kernel.Elaboration.CheckedDocument
import all A12Kernel.Elaboration.ParallelComputationClearing
import all A12Kernel.Elaboration.ParallelNumericDirectRun
import all A12Kernel.Elaboration.ParallelNumericAlternativeTable
import all A12Kernel.Elaboration.ParallelNumericMixedTable
import all A12Kernel.Elaboration.ParallelNumericStep
import all A12Kernel.Elaboration.ParallelJoinedRowStep
import all A12Kernel.Elaboration.ParallelInstanceView

public section

/-! # Parallel steps over agreeing index preliminaries

A parallel Number or joined-row step reads its index preliminary only for the columns of the repeatable groups
it joins and for its base document's rows; every other cell it reads from the document it is given. So two
preliminaries agreeing on the repeatable index fields run a step alike, which lets a computation run derive the
preliminary once from its input in place of once per step from the document that step reads. -/

namespace A12Kernel

namespace CheckedIndexPreliminary.AgreeOn

variable {model : FlatModel} {first second : CheckedIndexPreliminary model}

/-- Agreeing preliminaries resolve a model repeatable group's column alike. -/
theorem resolveRepeatable (agree : first.AgreeOn model.repeatableIndexField second) {group : RepeatableGroupDecl}
    (owned : model.repeatableGroups.contains group = true) (outer : Env) :
    first.resolveIndexColumn (.repeatable group) outer = second.resolveIndexColumn (.repeatable group) outer :=
  agree.resolveIndexColumn _ outer _ fun field indexed => by
    unfold FlatModel.repeatableIndexField
    exact List.any_eq_true.mpr ⟨group, List.contains_iff_mem.mp owned, by simpa [SemanticIndexGroup.indexField] using indexed⟩

theorem entryForKey (agree : first.AgreeOn model.repeatableIndexField second) {group : RepeatableGroupDecl}
    (owned : model.repeatableGroups.contains group = true) (held : HeldIndexColumns first)
    (held' : HeldIndexColumns second) (outer : Env) (wanted : SemanticIndexKey) :
    held.entryForKey group outer wanted = held'.entryForKey group outer wanted := by
  rw [held.entryForKey_eq, held'.entryForKey_eq, agree.resolveRepeatable owned]

theorem entryAtRow (agree : first.AgreeOn model.repeatableIndexField second) {group : RepeatableGroupDecl}
    (owned : model.repeatableGroups.contains group = true) (held : HeldIndexColumns first)
    (held' : HeldIndexColumns second) (outer : Env) (row : Option (List Nat)) :
    held.entryAtRow group outer row = held'.entryAtRow group outer row := by
  rw [held.entryAtRow_eq, held'.entryAtRow_eq, agree.resolveRepeatable owned]

theorem entryAtEnvironment (agree : first.AgreeOn model.repeatableIndexField second) {group : RepeatableGroupDecl}
    (owned : model.repeatableGroups.contains group = true) (held : HeldIndexColumns first)
    (held' : HeldIndexColumns second) (outer : Env) (environment : Env) :
    held.entryAtEnvironment group outer environment = held'.entryAtEnvironment group outer environment := by
  rw [held.entryAtEnvironment_eq, held'.entryAtEnvironment_eq, agree.resolveRepeatable owned]

theorem keyOnlyEnvironment? (agree : first.AgreeOn model.repeatableIndexField second) (outer : Env)
    (group : RepeatableGroupDecl) :
    first.base.keyOnlyEnvironment? outer group = second.base.keyOnlyEnvironment? outer group := by
  unfold CheckedDocument.keyOnlyEnvironment?
  rw [agree.1.1]

theorem actualRowEnvironments (agree : first.AgreeOn model.repeatableIndexField second)
    (scope : List RepeatableLevel) :
    first.base.actualRowEnvironments scope = second.base.actualRowEnvironments scope := by
  unfold CheckedDocument.actualRowEnvironments
  rw [agree.1.1]

end CheckedIndexPreliminary.AgreeOn

namespace CheckedParallelTargetJoin

variable {model : FlatModel} {first second : CheckedIndexPreliminary model}

theorem targetCoverage_agree (join : CheckedParallelTargetJoin model)
    (agree : first.AgreeOn model.repeatableIndexField second) :
    join.targetCoverage first = join.targetCoverage second := by
  have rows := agree.actualRowEnvironments join.targetDeclaration.repeatableScope
  have left := agree.resolveRepeatable join.groups.leftGroupOwned
  have right := agree.resolveRepeatable join.groups.rightGroupOwned
  simp only [targetCoverage, targetCoverageWithMarks, invalidIndexMarks, targetEnvironments,
    CheckedDocument.environmentOverLimit, rows, left, right]

end CheckedParallelTargetJoin

namespace CheckedIsolatedParallelNumericDirectRun

variable {model : FlatModel} {first second : CheckedIndexPreliminary model}

theorem targetCoverage_agree (primary : CheckedParallelTargetJoin model)
    (additional : List (CheckedParallelTargetJoin model)) (agree : first.AgreeOn model.repeatableIndexField second) :
    targetCoverage primary additional first = targetCoverage primary additional second := by
  have joins : ∀ join : CheckedParallelTargetJoin model, join.targetCoverage first = join.targetCoverage second :=
    fun join => join.targetCoverage_agree agree
  simp only [targetCoverage, joins]

theorem joinTargetKeyFor_agree (join : CheckedParallelTargetJoin model)
    (agree : first.AgreeOn model.repeatableIndexField second) (held : HeldIndexColumns first)
    (held' : HeldIndexColumns second) (targetEnvironment : Env) (address : CellAddr) :
    joinTargetKeyFor join first targetEnvironment address held =
      joinTargetKeyFor join second targetEnvironment address held' := by
  simp only [joinTargetKeyFor, agree.entryAtRow join.groups.leftGroupOwned held held']

theorem partnerEnvironments_agree (joins : List (CheckedParallelTargetJoin model))
    (agree : first.AgreeOn model.repeatableIndexField second) (held : HeldIndexColumns first)
    (held' : HeldIndexColumns second) (targetEnvironment : Env) (key : SemanticIndexKey) :
    partnerEnvironments joins first targetEnvironment key held =
      partnerEnvironments joins second targetEnvironment key held' := by
  have entries : ∀ (join : CheckedParallelTargetJoin model) outer wanted,
      held.entryForKey join.groups.rightGroup outer wanted = held'.entryForKey join.groups.rightGroup outer wanted :=
    fun join => agree.entryForKey join.groups.rightGroupOwned held held'
  simp only [partnerEnvironments, entries, agree.keyOnlyEnvironment?]

theorem operandCellsWith_agree (checked : CheckedIsolatedParallelNumericDirectRun model)
    (agree : first.AgreeOn model.repeatableIndexField second) (held : HeldIndexColumns first)
    (held' : HeldIndexColumns second) (read : CellAddr → Except CheckedDocumentError CheckedCell)
    (targetEnvironment : Env) (key : SemanticIndexKey) :
    checked.operandCellsWith first read targetEnvironment key held =
      checked.operandCellsWith second read targetEnvironment key held' := by
  have entries : ∀ (route : CheckedParallelNumericTargetRoute model) outer wanted,
      held.entryForKey route.groups.rightGroup outer wanted = held'.entryForKey route.groups.rightGroup outer wanted :=
    fun route => agree.entryForKey route.groups.rightGroupOwned held held'
  simp only [operandCellsWith, operandCellsForRoute, entries]

theorem executeTargetWith_agree (checked : CheckedIsolatedParallelNumericDirectRun model)
    (agree : first.AgreeOn model.repeatableIndexField second) (held : HeldIndexColumns first)
    (held' : HeldIndexColumns second) (read : CellAddr → Except CheckedDocumentError CheckedCell)
    (ordinaryAt : Env → NumericComputationEvaluationContext) (targetEnvironment : Env) (address : CellAddr) :
    checked.executeTargetWith first read ordinaryAt targetEnvironment address held =
      checked.executeTargetWith second read ordinaryAt targetEnvironment address held' := by
  simp only [executeTargetWith, targetKeyFor, joinTargetKeyFor_agree _ agree held held',
    operandCellsWith_agree checked agree held held', partnerEnvironments_agree _ agree held held']

end CheckedIsolatedParallelNumericDirectRun

namespace CheckedParallelNumericAlternativeTable

variable {model : FlatModel} {first second : CheckedIndexPreliminary model}

theorem executeTargetWith_agree (table : CheckedParallelNumericAlternativeTable model)
    (agree : first.AgreeOn model.repeatableIndexField second) (held : HeldIndexColumns first)
    (held' : HeldIndexColumns second) (read : CellAddr → Except CheckedDocumentError CheckedCell)
    (ordinaryAt : Env → NumericComputationEvaluationContext) (target : ParallelNumericTargetCoverage) :
    table.executeTargetWith first read ordinaryAt target held =
      table.executeTargetWith second read ordinaryAt target held' := by
  have cells : ∀ operation : CheckedIsolatedParallelNumericDirectRun model, ∀ environment key,
      operation.operandCellsWith first read environment key held =
        operation.operandCellsWith second read environment key held' :=
    fun operation => operation.operandCellsWith_agree agree held held' read
  simp only [executeTargetWith, operandCellsWith, CheckedIsolatedParallelNumericDirectRun.targetKeyFor,
    CheckedIsolatedParallelNumericDirectRun.joinTargetKeyFor_agree _ agree held held', cells,
    CheckedIsolatedParallelNumericDirectRun.partnerEnvironments_agree _ agree held held']

end CheckedParallelNumericAlternativeTable

namespace CheckedMixedParallelNumericTable

variable {model : FlatModel} {first second : CheckedIndexPreliminary model}

theorem executeTarget_agree (table : CheckedMixedParallelNumericTable model)
    (agree : first.AgreeOn model.repeatableIndexField second) (held : HeldIndexColumns first)
    (held' : HeldIndexColumns second) (document : CheckedDocument model) (target : ParallelNumericTargetCoverage) :
    table.executeTarget first document target held = table.executeTarget second document target held' := by
  have cells : ∀ operation : CheckedIsolatedParallelNumericDirectRun model, ∀ environment key,
      operation.operandCellsWith first document.read environment key held =
        operation.operandCellsWith second document.read environment key held' :=
    fun operation => operation.operandCellsWith_agree agree held held' document.read
  simp only [executeTarget, agree.entryAtEnvironment table.primary.groups.leftGroupOwned held held', cells,
    CheckedIsolatedParallelNumericDirectRun.partnerEnvironments_agree _ agree held held']

end CheckedMixedParallelNumericTable

variable {model : FlatModel} {first second : CheckedIndexPreliminary model}

/-- A parallel Number step runs alike over agreeing preliminaries. -/
theorem CheckedParallelNumericStep.executeWith_agree (step : CheckedParallelNumericStep model)
    (agree : first.AgreeOn model.repeatableIndexField second) (document : CheckedDocument model) :
    step.executeWith first document = step.executeWith second document := by
  have coverage := fun primary additional =>
    CheckedIsolatedParallelNumericDirectRun.targetCoverage_agree (model := model) primary additional agree
  have single : ∀ (operation : CheckedIsolatedParallelNumericDirectRun model) groups rows read ordinaryAt environment
      address, operation.executeTargetWith first read ordinaryAt environment address (HeldIndexColumns.hold first groups rows) =
        operation.executeTargetWith second read ordinaryAt environment address (HeldIndexColumns.hold second groups rows) :=
    fun operation _ _ => operation.executeTargetWith_agree agree _ _
  have alternatives : ∀ (table : CheckedParallelNumericAlternativeTable model) groups rows read ordinaryAt target,
      table.executeTargetWith first read ordinaryAt target (HeldIndexColumns.hold first groups rows) =
        table.executeTargetWith second read ordinaryAt target (HeldIndexColumns.hold second groups rows) :=
    fun table _ _ => table.executeTargetWith_agree agree _ _
  have mixed : ∀ (table : CheckedMixedParallelNumericTable model) groups rows target,
      table.executeTarget first document target (HeldIndexColumns.hold first groups rows) =
        table.executeTarget second document target (HeldIndexColumns.hold second groups rows) :=
    fun table _ _ => table.executeTarget_agree agree _ _ document
  cases step <;> simp only [CheckedParallelNumericStep.executeWith, coverage, single, alternatives, mixed]

/-- A joined-row step runs alike over agreeing preliminaries. -/
theorem CheckedParallelJoinedRowStep.executeWith_agree (step : CheckedParallelJoinedRowStep model)
    (agree : first.AgreeOn model.repeatableIndexField second) (world : World) (matchers : StringTargetMatchers)
    (document : CheckedDocument model) :
    step.executeWith world matchers first document = step.executeWith world matchers second document := by
  have coverage := fun primary additional =>
    CheckedIsolatedParallelNumericDirectRun.targetCoverage_agree (model := model) primary additional agree
  have key : ∀ (join : CheckedParallelTargetJoin model) groups rows environment address,
      CheckedIsolatedParallelNumericDirectRun.joinTargetKeyFor join first environment address
          (HeldIndexColumns.hold first groups rows) =
        CheckedIsolatedParallelNumericDirectRun.joinTargetKeyFor join second environment address
          (HeldIndexColumns.hold second groups rows) :=
    fun join _ _ => CheckedIsolatedParallelNumericDirectRun.joinTargetKeyFor_agree join agree _ _
  have partners : ∀ (joins : List (CheckedParallelTargetJoin model)) groups rows environment key,
      CheckedIsolatedParallelNumericDirectRun.partnerEnvironments joins first environment key
          (HeldIndexColumns.hold first groups rows) =
        CheckedIsolatedParallelNumericDirectRun.partnerEnvironments joins second environment key
          (HeldIndexColumns.hold second groups rows) :=
    fun joins _ _ => CheckedIsolatedParallelNumericDirectRun.partnerEnvironments_agree joins agree _ _
  simp only [CheckedParallelJoinedRowStep.executeWith, coverage, key, partners]

theorem CheckedParallelNumericStep.executeFrom_agree (step : CheckedParallelNumericStep model)
    {derived derived' : Except CheckedIndexPreliminaryError (CheckedIndexPreliminary model)}
    (agree : CheckedIndexPreliminary.ResultAgree model.repeatableIndexField derived derived')
    (document : CheckedDocument model) :
    step.executeFrom derived document = step.executeFrom derived' document := by
  cases derived <;> cases derived' <;> simp only [CheckedIndexPreliminary.ResultAgree] at agree
  · subst agree; rfl
  · simp only [CheckedParallelNumericStep.executeFrom, Except.mapError, bind, Except.bind]
    exact step.executeWith_agree agree document

theorem CheckedParallelJoinedRowStep.executeFrom_agree (step : CheckedParallelJoinedRowStep model)
    (world : World) (matchers : StringTargetMatchers)
    {derived derived' : Except CheckedIndexPreliminaryError (CheckedIndexPreliminary model)}
    (agree : CheckedIndexPreliminary.ResultAgree model.repeatableIndexField derived derived')
    (document : CheckedDocument model) :
    step.executeFrom world matchers derived document = step.executeFrom world matchers derived' document := by
  cases derived <;> cases derived' <;> simp only [CheckedIndexPreliminary.ResultAgree] at agree
  · subst agree; rfl
  · simp only [CheckedParallelJoinedRowStep.executeFrom, Except.mapError, bind, Except.bind]
    exact step.executeWith_agree agree world matchers document

/-- A step's guard reads keyed columns alike from any holder of its document's selected preliminaries. -/
theorem CheckedParallelNumericStep.executeFrom_reader (step : CheckedParallelNumericStep model)
    (derived : Except CheckedIndexPreliminaryError (CheckedIndexPreliminary model)) {document : CheckedDocument model}
    (selected : SelectedIndexPreliminaries document) :
    step.executeFrom derived document selected = step.executeFrom derived document := by
  simp only [CheckedParallelNumericStep.executeFrom, CheckedParallelNumericStep.executeWith,
    CheckedDocument.parallelGuardContextAtWith_eq]

theorem CheckedParallelJoinedRowStep.executeFrom_reader (step : CheckedParallelJoinedRowStep model)
    (world : World) (matchers : StringTargetMatchers)
    (derived : Except CheckedIndexPreliminaryError (CheckedIndexPreliminary model)) {document : CheckedDocument model}
    (selected : SelectedIndexPreliminaries document) :
    step.executeFrom world matchers derived document selected = step.executeFrom world matchers derived document := by
  simp only [CheckedParallelJoinedRowStep.executeFrom, CheckedParallelJoinedRowStep.executeWith,
    CheckedDocument.parallelGuardContextAtWith_eq]

/-- A step run over a held preliminary that agrees with its document's runs as one deriving its own. -/
theorem CheckedParallelNumericStep.executeFrom_selected (step : CheckedParallelNumericStep model)
    {document : CheckedDocument model} (selected : SelectedIndexPreliminaries document) :
    step.executeFrom ((selected.agreeingFields step.selectedFields).getD
      (document.applySelectedFullIndexPreliminary step.selectedFields)) document = step.execute document := by
  cases answered : selected.agreeingFields step.selectedFields with
  | none => rfl
  | some result => exact step.executeFrom_agree (selected.agreeingFields_sound _ _ answered) document

theorem CheckedParallelJoinedRowStep.executeFrom_selected (step : CheckedParallelJoinedRowStep model)
    (world : World) (matchers : StringTargetMatchers) {document : CheckedDocument model}
    (selected : SelectedIndexPreliminaries document) :
    step.executeFrom world matchers ((selected.agreeingFields step.selectedFields).getD
      (document.applySelectedFullIndexPreliminary step.selectedFields)) document =
        step.execute world matchers document := by
  cases answered : selected.agreeingFields step.selectedFields with
  | none => rfl
  | some result => exact step.executeFrom_agree world matchers (selected.agreeingFields_sound _ _ answered) document

end A12Kernel
