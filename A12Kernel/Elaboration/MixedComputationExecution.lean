module

public import A12Kernel.Elaboration.MixedComputationPlan
import all A12Kernel.Elaboration.MixedComputationPlan
import all A12Kernel.Elaboration.CheckedDocument
import all A12Kernel.Elaboration.CheckedCellOverlay

public section

/-! # Running a mixed computation plan

A run's steps each read their own view of the input: the targets completed so far placed, the others hidden.
Their keyed reads of a repeatable group's index field read the input's selected preliminary, derived once per
run, wherever the plan allows it (`CheckedMixedComputationPlan.sharesIndexColumns`) and every completed step
has placed only targets: the views then agree with the input on every field no step targets, which includes
every index field, and on the content of every non-repeatable nominating group no step computes into, so each
derives the same column (`CheckedDocument.AgreeOn.applySelectedFullIndexPreliminary`). A selection of a key
nominated in a group a step computes into is derived per read (`shareable`). Derived per step, each keyed read cost the whole
document, and a run reading a key per step grew with its steps squared (scaling guard `compute`, 2026-11-17).
A keyed read of an untargeted field likewise takes the column lookup the input's selected preliminaries hold
for the reading row's parent, built once per run. -/

namespace A12Kernel

namespace CheckedMixedComputationPlan

private theorem executeStep_selected (plan : CheckedMixedComputationPlan model compilePattern) (world : World)
    (patterns : PreparedFlatStringPatterns model compilePattern) (input : CheckedDocument model)
    (state : MixedComputationState) (selected : SelectedIndexPreliminaries (plan.documentFor state input))
    (step : MixedComputationStep model compilePattern) :
    plan.executeStep world patterns input state selected step =
      plan.executeStep world patterns input state (.direct _) step := by
  cases step <;> simp only [executeStep, CheckedDocument.heldColumnReader_eq,
    CheckedDocument.resolveSemanticIndexColumnWith_selected, CheckedRowComputationStep.runHeld_eq,
    CheckedDocumentComputationStep.run_selected, CheckedParallelNumericStep.executeFrom_reader,
    CheckedParallelJoinedRowStep.executeFrom_reader, CheckedParallelNumericStep.executeFrom_selected,
    CheckedParallelJoinedRowStep.executeFrom_selected]

/-- A step only adds placements: each completed placement stays. -/
private theorem executeStep_extends (plan : CheckedMixedComputationPlan model compilePattern) (world : World)
    (patterns : PreparedFlatStringPatterns model compilePattern) (input : CheckedDocument model)
    (state next : MixedComputationState) (step : MixedComputationStep model compilePattern)
    (ran : plan.executeStep world patterns input state (.direct _) step = .ok next) :
    ∃ fixed rows, next.fixedRev = fixed ++ state.fixedRev ∧ next.rowsRev = rows ++ state.rowsRev := by
  cases step <;> simp only [executeStep, bind, Except.bind, Except.mapError, pure, Except.pure] at ran <;>
    (repeat' split at ran) <;> (try cases ran) <;>
    first
      | exact ⟨[_], [], rfl, rfl⟩
      | exact ⟨[], _, rfl, rfl⟩

private theorem targeted (plan : CheckedMixedComputationPlan model compilePattern) (field : FieldId)
    (member : field ∈ plan.targetFields) : plan.targetSet.contains field = true := by
  rw [plan.targetSet_eq, KeySet.contains_of]
  simpa [targetFields] using member

/-- Every step's view agrees with the input on each field no step targets, while every placement so far is
a target's. -/
private theorem agreeOn_untargeted (plan : CheckedMixedComputationPlan model compilePattern)
    (input : CheckedDocument model) (state : MixedComputationState)
    (clean : ∀ placement ∈ state.fixedRev ++ state.rowsRev, plan.targetSet.contains placement.address.field = true) :
    (plan.filterInput input).AgreeOn (fun field => !plan.targetSet.contains field) (plan.documentFor state input) := by
  apply CheckedDocument.agreeOn_overlayCells
  · intro field member
    simp [targeted plan field member]
  · intro placement member
    have placed := clean placement (by
      simp only [MixedComputationState.fixed, MixedComputationState.rows, List.mem_append, List.mem_reverse] at member ⊢
      exact member)
    simp [placed]

private theorem agreeOn_documentFor (plan : CheckedMixedComputationPlan model compilePattern)
    (input : CheckedDocument model) (state : MixedComputationState) (sharing : plan.sharesIndexColumns = true)
    (clean : ∀ placement ∈ state.fixedRev ++ state.rowsRev, plan.targetSet.contains placement.address.field = true) :
    (plan.filterInput input).AgreeOn model.repeatableIndexField (plan.documentFor state input) := by
  rw [plan.sharesIndexColumns_eq, Bool.not_eq_true', List.any_eq_false] at sharing
  apply (agreeOn_untargeted plan input state clean).mono
  intro field repeatable
  cases targetedField : plan.targetSet.contains field with
  | false => rfl
  | true =>
      rw [plan.targetSet_eq, KeySet.contains_of] at targetedField
      obtain ⟨step, authored, same⟩ : ∃ step ∈ plan.authored, step.targetField = field := by
        simpa using targetedField
      have := sharing step authored
      rw [plan.indexFields.property, same, repeatable] at this
      exact absurd rfl this

private theorem thunk_pure_get (value : α) : (Thunk.pure value).get = value := rfl

/-- Under a plan leaving the nominations untouched, no target lies below a nominating group. -/
private theorem untargeted_of_nominated (plan : CheckedMixedComputationPlan model compilePattern)
    (untouched : plan.nominationsUntouched = true) (field : FieldId)
    (targetedField : plan.targetSet.contains field = true) :
    model.underNonrepeatableNomination field = false := by
  rw [plan.nominationsUntouched_eq, Bool.not_eq_true', List.any_eq_false] at untouched
  rw [plan.targetSet_eq, KeySet.contains_of] at targetedField
  obtain ⟨step, authored, same⟩ : ∃ step ∈ plan.authored, step.targetField = field := by
    simpa using targetedField
  have := untouched step authored
  rw [plan.nominationReach.property, same] at this
  simpa using this

/-- The selections a run shares: those naming no nominated key, or all of them where no step computes a field
below a nominating group. -/
private def shareable (plan : CheckedMixedComputationPlan model compilePattern) (field : FieldId) : Bool :=
  !plan.nominatedKeys.val.contains field || plan.nominationsUntouched

/-- Every step's view agrees with the input on each nominated key and, for the nominations it shares, on what
their check reads, while every placement so far is a target's. -/
private theorem nominationsAgree_documentFor (plan : CheckedMixedComputationPlan model compilePattern)
    (input : CheckedDocument model) (state : MixedComputationState) (sharing : plan.sharesIndexColumns = true)
    (clean : ∀ placement ∈ state.fixedRev ++ state.rowsRev, plan.targetSet.contains placement.address.field = true) :
    (plan.filterInput input).NominationsAgree plan.shareable (plan.documentFor state input) := by
  refine ⟨(agreeOn_untargeted plan input state clean).mono fun field keyed => ?_,
    fun nomination member chosen => ?_⟩
  · cases targetedField : plan.targetSet.contains field with
    | false => rfl
    | true =>
        rw [plan.sharesIndexColumns_eq, Bool.not_eq_true', List.any_eq_false] at sharing
        rw [plan.targetSet_eq, KeySet.contains_of] at targetedField
        obtain ⟨step, authored, same⟩ : ∃ step ∈ plan.authored, step.targetField = field := by
          simpa using targetedField
        have := sharing step authored
        rw [plan.nominatedKeys.property, same, keyed] at this
        simp at this
  · have untouched : plan.nominationsUntouched = true := by
      unfold shareable at chosen
      have keyed : (model.nonrepeatableIndexFields.any fun other => other.2 == nomination.2) = true :=
        List.any_eq_true.mpr ⟨nomination, member, beq_self_eq_true _⟩
      rw [plan.nominatedKeys.property, keyed] at chosen
      simpa using chosen
    have reach := untargeted_of_nominated plan untouched
    have outside : ∀ placement : CheckedCellPlacement, model.placementUnder nomination.1 placement = true →
        plan.targetSet.contains placement.address.field = false := by
      intro placement under
      cases targetedField : plan.targetSet.contains placement.address.field with
      | false => rfl
      | true =>
          have := reach _ targetedField
          rw [FlatModel.underNonrepeatableNomination, List.any_eq_false] at this
          have := this nomination member
          unfold FlatModel.placementUnder at under
          split at under
          · rename_i found
            simp_all
          · cases under
    unfold documentFor CheckedDocument.overlayCells CheckedDocument.replacingCells
    simp only [CheckedDocument.checkedCells, thunk_pure_get]
    have placedOutside : (state.fixed ++ state.rows).filter (model.placementUnder nomination.1) = [] := by
      rw [List.filter_eq_nil_iff]
      intro placement placed under
      have := outside placement under
      rw [clean placement (by
        simp only [MixedComputationState.fixed, MixedComputationState.rows, List.mem_append, List.mem_reverse] at placed ⊢
        exact placed)] at this
      cases this
    rw [List.filter_append, placedOutside, List.append_nil]
    unfold overlayKept
    rw [List.filter_filter]
    apply List.filter_congr
    intro placement _
    cases under : model.placementUnder nomination.1 placement with
    | false => simp
    | true =>
        have unhit := outside placement under
        have notHidden : placement.address.field ∉ plan.targetFields := fun hidden => by
          rw [targeted plan _ hidden] at unhit
          cases unhit
        have notPlaced : (state.fixed ++ state.rows).any (·.address == placement.address) = false := by
          rw [List.any_eq_false]
          intro other placed same
          have := clean other (by
            simp only [MixedComputationState.fixed, MixedComputationState.rows, List.mem_append, List.mem_reverse] at placed ⊢
            exact placed)
          rw [beq_iff_eq.mp same, unhit] at this
          cases this
        simp [notHidden, notPlaced]

/-- The placements `next` holds beyond the ones `state` held, counted by the tables filing them: measuring
the lists cost every placement so far per step. -/
private def added (state next : MixedComputationState) : List CheckedCellPlacement :=
  next.fixedRev.take (next.fixedTable.count - state.fixedTable.count) ++
    next.rowsRev.take (next.rowsTable.count - state.rowsTable.count)

private theorem added_eq (state next : MixedComputationState) :
    added state next = next.fixedRev.take (next.fixedRev.length - state.fixedRev.length) ++
      next.rowsRev.take (next.rowsRev.length - state.rowsRev.length) := by
  unfold added
  rw [next.tablesHold.1.2.1, state.tablesHold.1.2.1, next.tablesHold.2.2.1, state.tablesHold.2.2.1]
  simp only [List.length_reverse]

private theorem clean_next (plan : CheckedMixedComputationPlan model compilePattern) (world : World)
    (patterns : PreparedFlatStringPatterns model compilePattern) (input : CheckedDocument model)
    (state next : MixedComputationState) (step : MixedComputationStep model compilePattern)
    (ran : plan.executeStep world patterns input state (.direct _) step = .ok next)
    (clean : ∀ placement ∈ state.fixedRev ++ state.rowsRev, plan.targetSet.contains placement.address.field = true)
    (fresh : (added state next).all (fun placement => plan.targetSet.contains placement.address.field) = true) :
    ∀ placement ∈ next.fixedRev ++ next.rowsRev, plan.targetSet.contains placement.address.field = true := by
  obtain ⟨fixed, rows, fixedEq, rowsEq⟩ := executeStep_extends plan world patterns input state next step ran
  rw [List.all_eq_true] at fresh
  intro placement member
  have newly : ∀ placement, (placement ∈ fixed ∨ placement ∈ rows) →
      plan.targetSet.contains placement.address.field = true := by
    intro placement source
    exact fresh placement (by
      rw [added_eq, fixedEq, rowsEq]
      simp only [List.length_append, Nat.add_sub_cancel, List.take_left', List.mem_append]
      exact source)
  rw [fixedEq, rowsEq] at member
  simp only [List.mem_append] at member
  rcases member with (inFixed | old) | (inRows | old)
  · exact newly _ (.inl inFixed)
  · exact clean _ (List.mem_append_left _ old)
  · exact newly _ (.inr inRows)
  · exact clean _ (List.mem_append_right _ old)

/-- `executeSteps` with each step's keyed reads answered from the input's selected preliminaries `held`
while every completed step has placed only targets, and derived per step after one has not. The state's
placement counts arrive as arguments, so that nothing reads the state after its step: kept alive to count
what the step added, it shared its placement tables with the step, and each placement then copied a table's
slots (`PlacementTable.push`), which grew a document's computations with the model's size squared (the
scaling guard's computations ran in 1.24 to 7.06G instructions at 256 to 1024 blocks, then 1.25 to 5.32G, 2026-11-28). -/
private def runShared (plan : CheckedMixedComputationPlan model compilePattern) (world : World)
    (patterns : PreparedFlatStringPatterns model compilePattern) (input : CheckedDocument model)
    (sharing : plan.sharesIndexColumns = true)
    (held : SelectedIndexPreliminaries (plan.filterInput input)) :
    (steps : List (MixedComputationStep model compilePattern)) → (state : MixedComputationState) →
      (fixedCount rowsCount : Nat) → fixedCount = state.fixedTable.count → rowsCount = state.rowsTable.count →
      (∀ placement ∈ state.fixedRev ++ state.rowsRev, plan.targetSet.contains placement.address.field = true) →
      Except MixedComputationPlanFault MixedComputationState
  | [], state, _, _, _, _, _ => pure state
  | step :: remaining, state, fixedCount, rowsCount, fixedAt, rowsAt, clean =>
      let selected := SelectedIndexPreliminaries.sharing (plan.documentFor state input) (plan.filterInput input)
        (agreeOn_documentFor plan input state sharing clean)
        plan.shareable (nominationsAgree_documentFor plan input state sharing clean) plan.indexFields held
        (fun field => !plan.targetSet.contains field) (agreeOn_untargeted plan input state clean)
      match ran : plan.executeStep world patterns input state selected step with
      | .error fault => .error fault
      | .ok next =>
          if fresh : (next.fixedRev.take (next.fixedTable.count - fixedCount) ++
              next.rowsRev.take (next.rowsTable.count - rowsCount)).all
              (fun placement => plan.targetSet.contains placement.address.field) then
            runShared plan world patterns input sharing held remaining next next.fixedTable.count
              next.rowsTable.count rfl rfl
              (clean_next plan world patterns input state next step
                (by rw [← executeStep_selected plan world patterns input state selected step]; exact ran) clean
                (by subst fixedAt rowsAt; exact fresh))
          else plan.executeSteps world patterns input remaining next

private theorem runShared_eq (plan : CheckedMixedComputationPlan model compilePattern) (world : World)
    (patterns : PreparedFlatStringPatterns model compilePattern) (input : CheckedDocument model)
    (sharing : plan.sharesIndexColumns = true)
    (held : SelectedIndexPreliminaries (plan.filterInput input)) :
    ∀ steps state fixedCount rowsCount fixedAt rowsAt clean,
      runShared plan world patterns input sharing held steps state fixedCount rowsCount fixedAt rowsAt clean =
        plan.executeSteps world patterns input steps state
  | [], _, _, _, _, _, _ => rfl
  | step :: remaining, state, fixedCount, rowsCount, fixedAt, rowsAt, clean => by
      unfold runShared
      simp only [executeSteps]
      split
      · rename_i fault ran
        rw [executeStep_selected] at ran
        simp [ran, bind, Except.bind]
      · rename_i next ran
        rw [executeStep_selected] at ran
        simp only [ran, bind, Except.bind]
        split
        · exact runShared_eq plan world patterns input sharing held remaining next _ _ _ _ _
        · rfl

/-- `executeSteps` through `runShared` where the plan allows it. -/
def executeStepsFast (plan : CheckedMixedComputationPlan model compilePattern) (world : World)
    (patterns : PreparedFlatStringPatterns model compilePattern) (input : CheckedDocument model)
    (steps : List (MixedComputationStep model compilePattern)) (state : MixedComputationState) :
    Except MixedComputationPlanFault MixedComputationState :=
  if sharing : plan.sharesIndexColumns = true then
    if clean : (state.fixedRev ++ state.rowsRev).all
        (fun placement => plan.targetSet.contains placement.address.field) then
      runShared plan world patterns input sharing (.of (plan.filterInput input)) steps state
        state.fixedTable.count state.rowsTable.count rfl rfl
        (fun placement member => List.all_eq_true.mp clean placement member)
    else plan.executeSteps world patterns input steps state
  else plan.executeSteps world patterns input steps state

@[csimp] theorem executeSteps_eq_fast : @executeSteps = @executeStepsFast := by
  funext model compilePattern plan world patterns input steps state
  unfold executeStepsFast
  split
  · split
    · exact (runShared_eq plan world patterns input _ _ steps state _ _ _ _ _).symm
    · rfl
  · rfl

/-- Run the certified order and return execution-stage outcomes before diagnostic assembly, by row within a step.

The filter rows are fixed once here, so each step's `documentFor` keeps them rather than rescanning every
instantiated row against every field and step: left per step, that scan dominated a run, about 5 s per row of
a 90-step model against 0.2 s for the whole run without rows (`QTable2`, measured 2026-11-14). Every step
reads the same document either way, since `withComputationFilterRows` keeps rows already fixed. -/
def execute (plan : CheckedMixedComputationPlan model compilePattern) (world : World)
    (patterns : PreparedFlatStringPatterns model compilePattern) (input : CheckedDocument model) :
    Except MixedComputationPlanFault (List MixedComputationOutcome) :=
  (·.outcomes) <$> plan.executeSteps world patterns (plan.filterInput input) plan.execution
    (.initial plan.authored.length)

/-- Select the expanded authored operand union, excluding every computed target from eager input reports. -/
def formalInputPlan (plan : CheckedMixedComputationPlan model compilePattern) :
    Except ComputationFormalInputPlanError (CheckedComputationFormalInputPlan model) :=
  checkComputationFormalInputPlan model
    ((model.fields.filter fun field => plan.authored.any (·.operandField field.id)).map (·.id))
    plan.targetFields

/-- Prepare selected input findings once, execute through those exact cells and spellings, then reject colliding report pointers before exposing the call result. -/
def executeResultWithFormalInputs (plan : CheckedMixedComputationPlan model compilePattern)
    (world : World) (patterns : PreparedFlatStringPatterns model compilePattern)
    (input : CheckedDocument model) :
    Except (ComputationFormalInputRunFault MixedComputationPlanFault) MixedComputationCheckedResult := do
  let inputPlan ← plan.formalInputPlan |>.mapError .formalInput
  let prepared ← inputPlan.prepare input |>.mapError .preliminary
  let outcomes ← (plan.execute world patterns prepared.preliminary.computationInput)
    |>.mapError (.execution prepared.formalErrorsInOperands)
  let result ← ComputationFormalInputFinding.assembleResult prepared.formalErrorsInOperands {
    outcomes
    formalErrorsInOperands := prepared.formalErrorsInOperands }
    |>.mapError (.assembly prepared.formalErrorsInOperands)
  -- A target that draws two diagnostics collides with itself, as two operand findings at one pointer do.
  let collided := outcomes.findSome? fun
    | .document target outcome =>
        if outcome.drawsSecondDiagnostic model target.field then some target else none
    | _ => none
  match collided with
  | some target =>
      throw (.assembly prepared.formalErrorsInOperands (.duplicatePointer (MessagePointer.ofCellAddr target)))
  | none => pure result

end CheckedMixedComputationPlan

/-- A certified plan with its document-independent selections made once: the formal-input plan and the
repeatable levels whose rows a filter may scan. Both scan every field against every step's operands, which
cost fields × steps × fields per document when made per document: over a minute per document of the
407-field capture model `QStarOps` ([performance programme](../../docs/PLAN.md#performance-and-scalability)).
A caller running many documents prepares the plan once; `executeResult_eq` keeps its results those of
`executeResultWithFormalInputs`. -/
structure PreparedMixedComputationPlan (model : FlatModel) (compilePattern : StringPatternCompiler) where
  plan : CheckedMixedComputationPlan model compilePattern
  inputPlan : CheckedComputationFormalInputPlan model
  inputPlanEq : plan.formalInputPlan = .ok inputPlan
  levels : List RepeatableLevel
  levelsEq : levels = CheckedDocument.computationFilterLevels model plan.filterRelevant

namespace CheckedMixedComputationPlan

/-- Each step's target, authored references and implicit operands, the implicit operands listed once per
step rather than rescanned per field. -/
private def readers (plan : CheckedMixedComputationPlan model compilePattern) :
    List (FieldId × (FieldId → Bool) × List FieldId) :=
  plan.authored.map fun step => (step.targetField, step.referencesField,
    computationOperandImplicits model step.targetField step.protectionConditions id)

/-- The operand fields `formalInputPlan` selects, through the steps' readers. -/
def operandFieldIds (plan : CheckedMixedComputationPlan model compilePattern) : List FieldId :=
  let readers := plan.readers
  (model.fields.filter fun field => readers.any fun (_, references, implicits) =>
    references field.id || implicits.contains field.id).map (·.id)

theorem operandFieldIds_eq (plan : CheckedMixedComputationPlan model compilePattern) :
    plan.operandFieldIds =
      (model.fields.filter fun field => plan.authored.any (·.operandField field.id)).map (·.id) := by
  unfold operandFieldIds readers
  simp only
  congr 1
  apply List.filter_congr
  intro field _
  simp [List.any_map, Function.comp_def, MixedComputationStep.operandField,
    computationOperandField_eq_implicits]

/-- The fields every step reads, from the steps that list theirs, with every step's implicit operands
and, for `filterLevels`, its target. -/
private def listedReads (plan : CheckedMixedComputationPlan model compilePattern) (targets : Bool) : KeySet :=
  KeySet.of ((if targets then plan.authored.map (·.targetField) else []) ++
    (plan.authored.filterMap (·.fieldIds?)).flatten ++ plan.readers.flatMap (·.2.2))

/-- The steps that do not list their reads, by their reference tests. -/
private def unlistedReaders (plan : CheckedMixedComputationPlan model compilePattern) : List (FieldId → Bool) :=
  (plan.authored.filter (·.fieldIds? |>.isNone)).map (·.referencesField)

private theorem any_or (xs : List α) (p q : α → Bool) :
    xs.any (fun x => p x || q x) = (xs.any p || xs.any q) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [List.any_cons, ih]; cases p x <;> cases q x <;> simp

private theorem contains_flatMap (xs : List α) (f : α → List FieldId) (field : FieldId) :
    (xs.flatMap f).contains field = xs.any fun x => (f x).contains field := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [List.flatMap_cons, List.contains_append, List.any_cons, ih]

private theorem readers_any_eq (plan : CheckedMixedComputationPlan model compilePattern) (targets : Bool)
    (field : FieldId) :
    (plan.readers.any fun (target, references, implicits) =>
        (targets && target == field) || references field || implicits.contains field) =
      ((plan.listedReads targets).contains field || plan.unlistedReaders.any (· field)) := by
  unfold listedReads unlistedReaders readers
  rw [KeySet.contains_of, List.any_map]
  simp only [Function.comp_def]
  rw [any_or, any_or, any_eq_listed_or_unlisted MixedComputationStep.fieldIds?_agree field plan.authored]
  simp only [List.contains_append, List.flatMap_map, contains_flatMap, List.any_map, Function.comp_def]
  have targeted : (plan.authored.any fun step => targets && step.targetField == field) =
      (if targets then plan.authored.map (·.targetField) else []).contains field := by
    cases targets
    · simp
    · simp only [Bool.true_and, ↓reduceIte]
      rw [Bool.eq_iff_iff, List.any_eq_true, List.contains_iff_mem, List.mem_map]
      simp only [beq_iff_eq]
  rw [targeted]
  simp only [Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]

/-- The levels `computationFilterLevels` keeps for `filterRelevant`, through the steps' readers. -/
def filterLevels (plan : CheckedMixedComputationPlan model compilePattern) : List RepeatableLevel :=
  let readers := plan.readers
  CheckedDocument.computationFilterLevels model fun field => readers.any fun (target, references, implicits) =>
    target == field || references field || implicits.contains field

theorem filterLevels_eq (plan : CheckedMixedComputationPlan model compilePattern) :
    plan.filterLevels = CheckedDocument.computationFilterLevels model plan.filterRelevant := by
  unfold filterLevels readers filterRelevant
  simp only
  congr 1
  funext field
  simp [List.any_map, Function.comp_def, MixedComputationStep.operandField,
    computationOperandField_eq_implicits, Bool.or_assoc]

/-- `operandFieldIds` through the listed reads: testing every field against every step grew planning with
the model's size squared (scaling guard, 2026-11-16). -/
def operandFieldIdsFast (plan : CheckedMixedComputationPlan model compilePattern) : List FieldId :=
  let listed := plan.listedReads false
  let unlisted := plan.unlistedReaders
  (model.fields.filter fun field => listed.contains field.id || unlisted.any (· field.id)).map (·.id)

@[csimp] theorem operandFieldIds_eq_fast : @operandFieldIds = @operandFieldIdsFast := by
  funext model compilePattern plan
  unfold operandFieldIds operandFieldIdsFast
  dsimp only
  congr 1
  apply List.filter_congr
  intro field _
  rw [← readers_any_eq plan false field.id]
  simp only [Bool.false_and, Bool.false_or]

/-- `filterLevels` through the listed reads. -/
def filterLevelsFast (plan : CheckedMixedComputationPlan model compilePattern) : List RepeatableLevel :=
  let listed := plan.listedReads true
  let unlisted := plan.unlistedReaders
  CheckedDocument.computationFilterLevels model fun field => listed.contains field || unlisted.any (· field)

@[csimp] theorem filterLevels_eq_fast : @filterLevels = @filterLevelsFast := by
  funext model compilePattern plan
  unfold filterLevels filterLevelsFast
  dsimp only
  congr 1
  funext field
  rw [← readers_any_eq plan true field]
  simp only [Bool.true_and]

/-- Make the plan's document-independent selections, or report the formal-input plan's refusal. -/
def prepare (plan : CheckedMixedComputationPlan model compilePattern) :
    Except ComputationFormalInputPlanError (PreparedMixedComputationPlan model compilePattern) :=
  match h : checkComputationFormalInputPlan model plan.operandFieldIds plan.targetFields with
  | .error error => .error error
  | .ok inputPlan => .ok {
      plan := plan
      inputPlan := inputPlan
      inputPlanEq := by unfold formalInputPlan; rw [← operandFieldIds_eq]; exact h
      levels := plan.filterLevels
      levelsEq := plan.filterLevels_eq }

end CheckedMixedComputationPlan

namespace PreparedMixedComputationPlan

/-- `executeResultWithFormalInputs` over the prepared selections. -/
def executeResult (prepared : PreparedMixedComputationPlan model compilePattern)
    (world : World) (patterns : PreparedFlatStringPatterns model compilePattern)
    (input : CheckedDocument model) :
    Except (ComputationFormalInputRunFault MixedComputationPlanFault) MixedComputationCheckedResult := do
  let inputPrepared ← prepared.inputPlan.prepare input |>.mapError .preliminary
  let outcomes ← ((·.outcomes) <$> prepared.plan.executeSteps world patterns
      (inputPrepared.preliminary.computationInput.withComputationFilterLevels prepared.levels)
      prepared.plan.execution (.initial prepared.plan.authored.length))
    |>.mapError (.execution inputPrepared.formalErrorsInOperands)
  let result ← ComputationFormalInputFinding.assembleResult inputPrepared.formalErrorsInOperands {
    outcomes
    formalErrorsInOperands := inputPrepared.formalErrorsInOperands }
    |>.mapError (.assembly inputPrepared.formalErrorsInOperands)
  let collided := outcomes.findSome? fun
    | .document target outcome =>
        if outcome.drawsSecondDiagnostic model target.field then some target else none
    | _ => none
  match collided with
  | some target =>
      throw (.assembly inputPrepared.formalErrorsInOperands
        (.duplicatePointer (MessagePointer.ofCellAddr target)))
  | none => pure result

theorem executeResult_eq (prepared : PreparedMixedComputationPlan model compilePattern)
    (world : World) (patterns : PreparedFlatStringPatterns model compilePattern)
    (input : CheckedDocument model) :
    prepared.executeResult world patterns input =
      prepared.plan.executeResultWithFormalInputs world patterns input := by
  unfold executeResult CheckedMixedComputationPlan.executeResultWithFormalInputs
    CheckedMixedComputationPlan.execute CheckedMixedComputationPlan.filterInput
  rw [prepared.inputPlanEq]
  simp only [CheckedDocument.withComputationFilterRows_eq_levels, ← prepared.levelsEq]
  rfl

end PreparedMixedComputationPlan

end A12Kernel
