module

public import A12Kernel.Elaboration.CheckedDocument
public import A12Kernel.Elaboration.NumericComputation.RunPlan
public import A12Kernel.Semantics.NumericDependency

@[expose] public section

/-! # Checked nonrepeatable Number computation runs

This capsule executes a finite scalar Number plan in its certified supplied order under one caller-supplied evaluation `World`. Every completed state entry exposes its typed dependency cell, including a seed produced by an earlier checked phase; a target owned by this run reads empty only while it remains pending, and every other input delegates to the immutable checked document. The run retains rich target outcomes only; result projection, application, messages, validation, repeatable activation, and heterogeneous scheduling remain separate.
-/

namespace A12Kernel

/-- One completed Number target. The dependency cell remains a deterministic projection of the retained rich outcome. -/
structure NumericComputationRunCompletion where
  targetField : FieldId
  outcome : NumericTargetOutcome
  deriving Repr, DecidableEq

structure NumericComputationRunState where
  completed : List NumericComputationRunCompletion := []
  deriving Repr, DecidableEq

namespace NumericComputationRunState

def find? (state : NumericComputationRunState) (field : FieldId) :
    Option NumericComputationRunCompletion :=
  state.completed.find? fun completion => completion.targetField == field

def outcomes (state : NumericComputationRunState) :
    List (FieldId × NumericTargetOutcome) :=
  state.completed.map fun completion =>
    (completion.targetField, completion.outcome)

end NumericComputationRunState

/-- Structural failures from an already-checked scalar Number run. An unsupported target result remains outside semantic no-value and poison. -/
inductive NumericComputationRunFault where
  | evaluation (target : FieldId) (fault : NumericComputationFault)
  | targetCheck (target : FieldId) (fault : NumericTargetCheckFault)
  deriving Repr, DecidableEq

namespace NumericComputationRunFault

/-- The computation a structural fault is attributed to: the target of the table that failed, not the run's first target. A consumer explaining a failed run reads the failing computation off this label alone. -/
def target : NumericComputationRunFault → FieldId
  | .evaluation target _ | .targetCheck target _ => target

end NumericComputationRunFault

namespace CheckedNumericComputationTable

/-- Evaluate one checked scalar Number table against an explicit context and retain its complete target outcome. Homogeneous and heterogeneous runs share this atomic boundary. -/
def evaluateCompletion (table : CheckedNumericComputationTable model)
    (context : ScalarComputationContext) :
    Except NumericComputationRunFault NumericComputationRunCompletion :=
  match table.evaluate context with
  | .error fault => .error (.evaluation table.targetField fault)
  | .ok (.unsupported fault) =>
      .error (.targetCheck table.targetField fault)
  | .ok (.supported outcome) =>
      .ok { targetField := table.targetField, outcome }

end CheckedNumericComputationTable

namespace CheckedNumericComputationRun

def targetFields (run : CheckedNumericComputationRun model) :
    List FieldId :=
  run.tables.map (·.targetField)

/-- Expose every completed Number outcome, hide pending targets owned by this run, and delegate every other read to the checked document. A completed seed from an earlier checked phase therefore remains visible to this supplied-order suffix. -/
def readPolicy (run : CheckedNumericComputationRun model)
    (state : NumericComputationRunState) (input : CheckedDocument model) :
    ScalarComputationContext :=
  let current := input.withComputationFilterRows fun field =>
    run.tables.any fun table => table.targetField == field || table.operandField field
  current.computationContext.withFixedOverlay fun field =>
    match state.find? field with
    | some completion =>
        some (NumericDependencyCell.ofOutcome completion.outcome).checked
    | none =>
        if run.targetFields.contains field then
          some (NumericDependencyCell.ofObservation .empty).checked
        else none

/-- Evaluate one checked table through the current overlay and retain its complete target outcome. -/
def evaluateTable (run : CheckedNumericComputationRun model)
    (world : World) (input : CheckedDocument model)
    (state : NumericComputationRunState)
    (table : CheckedNumericComputationTable model) :
    Except NumericComputationRunFault NumericComputationRunCompletion :=
  table.evaluateCompletion ((run.readPolicy state input).withWorld world)

/-- Execute one supplied-order table suffix through the same immutable input and transient overlay. -/
def executeTables (run : CheckedNumericComputationRun model)
    (world : World) (input : CheckedDocument model) :
    List (CheckedNumericComputationTable model) →
      NumericComputationRunState →
      Except NumericComputationRunFault NumericComputationRunState
  | [], state => pure state
  | table :: remaining, state =>
      match run.evaluateTable world input state table with
      | .error fault => .error fault
      | .ok completion =>
          executeTables run world input remaining {
            completed := state.completed ++ [completion]
          }

/-- Execute the certified fixed order under one unchanged world and return rich target outcomes in that same order. -/
def execute (run : CheckedNumericComputationRun model)
    (world : World) (input : CheckedDocument model) :
    Except NumericComputationRunFault
      (List (FieldId × NumericTargetOutcome)) :=
  match run.executeTables world input run.tables {} with
  | .error fault => .error fault
  | .ok state => .ok state.outcomes

end CheckedNumericComputationRun

end A12Kernel
