module

public import A12Kernel.Elaboration.CheckedIndexPreliminary
public import A12Kernel.Elaboration.ComputationGroupDependency
public import A12Kernel.Semantics.ComputationMessage

public section

/-! # Checked direct-field computation formal-input inventory

This boundary checks one finite union of direct operand and computed-target fields, projects every cached finding at selected non-computed operand placements, and composes the selected generated index-preliminary findings after full-call default staging. Collection is eager over the immutable checked document and remains separate from runtime reads, scheduling, message rendering, and group expansion.
-/

namespace A12Kernel

/-- Static failure while binding a direct-field formal-input selection to one checked model. -/
inductive ComputationFormalInputPlanError where
  | operandField (field : FieldId) (cause : ResolveError)
  | computedField (field : FieldId) (cause : ResolveError)
  deriving Repr, DecidableEq

/-- One exact checked operand finding before message rendering. -/
structure ComputationFormalInputFinding where
  address : CellAddr
  cause : FormalCause
  deriving Repr, DecidableEq

/-- Validate report construction over every collected operand finding. -/
def ComputationFormalInputFinding.checkAssembly (findings : List ComputationFormalInputFinding) :
    Except ComputationReportAssemblyFault Unit :=
  checkComputationReportPointers (findings.map fun finding => MessagePointer.ofCellAddr finding.address)

/-- Return an execution-stage result only when its eager operand reports allow result assembly. -/
def ComputationFormalInputFinding.assembleResult (findings : List ComputationFormalInputFinding)
    (result : Result) : Except ComputationReportAssemblyFault Result := do
  ComputationFormalInputFinding.checkAssembly findings
  pure result

/-- One model-checked direct-field inventory. Fields are extensional sets represented as duplicate-free lists. -/
structure CheckedComputationFormalInputPlan (model : FlatModel) where
  private mk ::
  operandFields : List FieldId
  computedFields : List FieldId
  /-- The operand fields as a key set, built once per plan for the per-document index prepass. -/
  operandSet : KeySet := KeySet.of operandFields
  operandSet_eq : operandSet = KeySet.of operandFields := by rfl
  /-- The computed fields as a key set, built once per plan: excluding them by a scan of the list cost
  operands × computed fields per document (scaling guard, 2026-11-16). -/
  computedSet : KeySet := KeySet.of computedFields
  computedSet_eq : computedSet = KeySet.of computedFields := by rfl

/-- One computation-call input preparation. The preliminary view supplies transient index defaults to execution while the finding inventory remains a separate eager public channel. -/
structure ComputationFormalInputPreparation (model : FlatModel) where
  private mk ::
  preliminary : CheckedIndexPreliminary model
  formalErrorsInOperands : List ComputationFormalInputFinding

/-- Resolve both field sets against one model and discard duplicate authored references before collection. -/
def checkComputationFormalInputPlan (model : FlatModel)
    (operandFields computedFields : List FieldId) :
    Except ComputationFormalInputPlanError
      (CheckedComputationFormalInputPlan model) := do
  let operands := operandFields.eraseDups
  let computed := computedFields.eraseDups
  let _ ← operands.mapM fun field =>
    model.lookupUniqueId field |>.mapError (.operandField field)
  let _ ← computed.mapM fun field =>
    model.lookupUniqueId field |>.mapError (.computedField field)
  pure {
    operandFields := operands
    computedFields := computed
  }

def checkComputationFormalInputPlanFast (model : FlatModel)
    (operandFields computedFields : List FieldId) :
    Except ComputationFormalInputPlanError
      (CheckedComputationFormalInputPlan model) := do
  let operands := eraseDupsFast operandFields
  let computed := eraseDupsFast computedFields
  let _ ← operands.mapM fun field =>
    model.lookupUniqueId field |>.mapError (.operandField field)
  let _ ← computed.mapM fun field =>
    model.lookupUniqueId field |>.mapError (.computedField field)
  pure {
    operandFields := operands
    computedFields := computed
  }

@[csimp] theorem checkComputationFormalInputPlan_eq_fast :
    @checkComputationFormalInputPlan = @checkComputationFormalInputPlanFast := by
  funext model operandFields computedFields
  simp only [checkComputationFormalInputPlan, checkComputationFormalInputPlanFast, eraseDupsFast_eq]

/-- Build the direct-field union and computed-target exclusion set from ordered `(target, dependencies)` operation analyses. -/
def checkComputationFormalInputOperations (model : FlatModel)
    (operations : List (FieldId × List FieldId)) :
    Except ComputationFormalInputPlanError
      (CheckedComputationFormalInputPlan model) :=
  checkComputationFormalInputPlan model
    (operations.flatMap Prod.snd) (operations.map Prod.fst)

/-- Bind a call whose computations have no explicit group profile suppressing their implicit row
guards. Specialized operation carriers use this boundary; guarded tables supply their expanded
inventory to `checkComputationFormalInputPlan` instead (`spec/09` formal-input scope). -/
def checkImplicitGuardFormalInputPlan (model : FlatModel)
    (operandFields computedFields : List FieldId) :
    Except ComputationFormalInputPlanError (CheckedComputationFormalInputPlan model) :=
  let implicitFields := model.fields.filter fun field => computedFields.any fun target =>
    model.computationImplicitOperand target (fun (_ : Unit) => none) [] field.id
  checkComputationFormalInputPlan model
    (operandFields ++ implicitFields.map (·.id)) computedFields

/-- Union specialized operations with unsuppressed implicit row guards before excluding targets. -/
def checkImplicitGuardFormalInputOperations (model : FlatModel)
    (operations : List (FieldId × List FieldId)) :
    Except ComputationFormalInputPlanError (CheckedComputationFormalInputPlan model) :=
  checkImplicitGuardFormalInputPlan model (operations.flatMap Prod.snd) (operations.map Prod.fst)

namespace CheckedComputationFormalInputPlan

/-- Whether one declaration belongs to the checked operand union after computed-target exclusion. -/
def includesField (plan : CheckedComputationFormalInputPlan model)
    (field : FieldId) : Bool :=
  plan.operandFields.contains field && !plan.computedFields.contains field

/-- The duplicate-free operand fields that survive computed-target exclusion. -/
def selectedFields (plan : CheckedComputationFormalInputPlan model) :
    List FieldId :=
  plan.operandFields.filter fun field => !plan.computedFields.contains field

/-- `selectedFields` excluding the computed fields through the plan's key set. -/
def selectedFieldsFast (plan : CheckedComputationFormalInputPlan model) : List FieldId :=
  plan.operandFields.filter fun field => !plan.computedSet.contains field

@[csimp] theorem selectedFields_eq_fast : @selectedFields = @selectedFieldsFast := by
  funext model plan
  simp only [selectedFields, selectedFieldsFast, plan.computedSet_eq, KeySet.contains_of]

/-- Collect every cached finding at an included exact placement. Physical placement order is retained internally, but consumers compare this inventory extensionally. -/
def findings (plan : CheckedComputationFormalInputPlan model)
    (input : CheckedDocument model) : List ComputationFormalInputFinding :=
  input.checkedCells.flatMap fun placement =>
    if plan.includesField placement.address.field then
      placement.cell.findings.map fun cause => {
        address := placement.address
        cause
      }
    else
      []

/-- `findings` testing each placement's field against the plan's key sets of its two field lists: testing it
against the lists cost cells × fields per call (scaling guard, 2026-11-16). -/
def findingsFast (plan : CheckedComputationFormalInputPlan model)
    (input : CheckedDocument model) : List ComputationFormalInputFinding :=
  input.checkedCells.flatMap fun placement =>
    if plan.operandSet.contains placement.address.field && !plan.computedSet.contains placement.address.field then
      placement.cell.findings.map fun cause => { address := placement.address, cause }
    else
      []

@[csimp] theorem findings_eq_fast : @findings = @findingsFast := by
  funext model plan input
  simp only [findings, findingsFast, includesField, plan.operandSet_eq, plan.computedSet_eq, KeySet.contains_of]
  rfl

/-- Whether the placement's cached cell already carries a formal finding. -/
def _root_.A12Kernel.CheckedDocument.carriesFindingAt (input : CheckedDocument model) (address : CellAddr) : Bool :=
  match input.read address with
  | .ok cell => !cell.findings.isEmpty
  | .error _ => false

/-- Project generated mandatory and uniqueness findings only at selected noncomputed operand indexes. A placement that already carries a cached finding keeps it as its one diagnostic, so a duplicate key its validator rejected reports the rejection alone and the call assembles (a12-dmkits `ComputationDiagnosticAssemblyLawsTest` at `1124b523f`, KF669). -/
def preliminaryFindings (plan : CheckedComputationFormalInputPlan model)
    (preliminary : CheckedIndexPreliminary model) :
    List ComputationFormalInputFinding :=
  preliminary.findings.filterMap fun finding =>
    if plan.includesField finding.address.field &&
        !preliminary.base.carriesFindingAt finding.address then
      some {
        address := finding.address
        cause := finding.kind.cause
      }
    else
      none

/-- Combine eager cached input findings with selected generated preliminary findings. The inventory remains independent of subsequent runtime reachability. -/
def findingsIncludingPreliminary
    (plan : CheckedComputationFormalInputPlan model)
    (preliminary : CheckedIndexPreliminary model) :
    List ComputationFormalInputFinding :=
  plan.findings preliminary.base ++ plan.preliminaryFindings preliminary

/-- Prepare one computation call by collecting cached findings first, staging full-call index defaults, and running preliminary rules only for selected index operands, a non-repeatable nomination's content judged over the plan's operand fields alone. -/
def prepare (plan : CheckedComputationFormalInputPlan model)
    (input : CheckedDocument model) :
    Except CheckedIndexPreliminaryError
      (ComputationFormalInputPreparation model) := do
  let cached := plan.findings input
  let preliminary ←
    -- The row and cell filters test every row's fields and every cell against the operand fields; a scan
    -- of the list per test made the prepass cubic in the model's size (scaling guard, 2026-11-16).
    input.applyComputationIndexPreliminary plan.selectedFields plan.operandSet.contains
  pure {
    preliminary
    formalErrorsInOperands := cached ++ plan.preliminaryFindings preliminary
  }

end CheckedComputationFormalInputPlan

/-- Failure of a computation run composed with its selected formal-input preparation: the plan, the
preparation, or the run, the last beside the eager findings it was handed. -/
inductive ComputationFormalInputRunFault (Cause : Type) where
  | formalInput (cause : ComputationFormalInputPlanError)
  | preliminary (cause : CheckedIndexPreliminaryError)
  | execution (formalErrorsInOperands : List ComputationFormalInputFinding) (cause : Cause)
  | assembly (formalErrorsInOperands : List ComputationFormalInputFinding) (cause : ComputationReportAssemblyFault)
  deriving Repr, DecidableEq

/-- Prepare a plan's selected sources once, retain every eager finding, and run lazily through the
prepared read. Only after execution succeeds may report assembly reject duplicate pointers; no result is returned on that arm. A run fault keeps the findings it was handed. -/
def runWithFormalInputs {Cause Result : Type}
    (planned : Except ComputationFormalInputPlanError (CheckedComputationFormalInputPlan model))
    (input : CheckedDocument model)
    (run : (CellAddr → Except CheckedDocumentError CheckedCell) →
      List ComputationFormalInputFinding → Except Cause Result) :
    Except (ComputationFormalInputRunFault Cause) Result := do
  let plan ← planned |>.mapError .formalInput
  let prepared ← plan.prepare input |>.mapError .preliminary
  match run prepared.preliminary.readComputation prepared.formalErrorsInOperands with
  | .error cause => .error (.execution prepared.formalErrorsInOperands cause)
  | .ok result => do
      ComputationFormalInputFinding.checkAssembly prepared.formalErrorsInOperands
        |>.mapError (.assembly prepared.formalErrorsInOperands)
      pure result

end A12Kernel
