module

public import A12Kernel.Elaboration.SemanticIndex
public import A12Kernel.Elaboration.SelectedIndexPreliminaries
public import A12Kernel.Elaboration.RuleIterationDomain
public import A12Kernel.Elaboration.ConstructedDateEvaluation
public import A12Kernel.Semantics.CustomCondition
public import A12Kernel.Elaboration.CheckedGroupPresence
public import A12Kernel.Elaboration.StarPath
public import A12Kernel.Semantics.Correlation
public import A12Kernel.Semantics.NumericAggregate

public section

/-! # Checked addressing failures and index-column readers

The failure channel every checked-document read reports through, the filtered field read, and the column
reader a keyed read selects through, below the star-document projection that uses them.
-/

namespace A12Kernel

/-- Missing filter coordinates read empty; concrete coordinates retain the caller's phase and
completed-target overlay. No row is added to the source document (KF528). -/
def FlatModel.filterRead (model : FlatModel) (document : Document)
    (read : Env → FieldId → CheckedCell) (environment : Env) (field : FieldId) : CheckedCell :=
  match (model.lookupUniqueId field).toOption with
  | none => malformedCheckedCell
  | some declaration => match (environment.pathForScope declaration.repeatableScope).toOption with
      | none => malformedCheckedCell
      | some path =>
          if (repeatableAncestorRowsFor declaration.repeatableScope path).all document.instantiatedRows.contains
          then read environment field else checkAdmittedRawCell .empty

/-- `filterRead` testing each ancestor row through the document's row table: a filtered star read every
candidate's ancestors against every row of the document (scaling guard, 2026-11-16). -/
def FlatModel.filterReadFast (model : FlatModel) (document : Document)
    (read : Env → FieldId → CheckedCell) (environment : Env) (field : FieldId) : CheckedCell :=
  match (model.lookupUniqueId field).toOption with
  | none => malformedCheckedCell
  | some declaration => match (environment.pathForScope declaration.repeatableScope).toOption with
      | none => malformedCheckedCell
      | some path =>
          if (repeatableAncestorRowsFor declaration.repeatableScope path).all document.hasRow
          then read environment field else checkAdmittedRawCell .empty

@[csimp] theorem FlatModel.filterRead_eq_fast : @filterRead = @filterReadFast := by
  funext model document read environment field
  simp only [filterRead, filterReadFast]
  rfl


/-- Raw-document consumers retain filter failures in their existing addressing channel. Missing
capabilities refuse at the reached leaf rather than turning a failed filter into UNKNOWN. -/
def CorrelationContext.asStarResolving (context : CorrelationContext) :
    ResolvingCorrelationContext StarAddressingError :=
  let failure : CorrelationRuntimeFault → StarAddressingError
    | .calendarUnavailable => .unsupportedDateCalendar
    | .valueFailure => .temporalValueFailure
    | .worldUnavailable => .worldUnavailable
    | .typeValidityValueFailure => .typeValidityValueFailure
    | .stringExpressionUnavailable => .stringExpressionUnavailable
    | .storedTextUnavailable field => .storedTextUnavailable field
    | .groupUnavailable path => .unsupportedGroupOperand path
  { read := fun env field => pure (context.read env field)
    storedText := context.storedText
    numberText := context.numberText
    world := context.world
    bindingError := EnvBindingError.toStarAddressingError
    stringExpressionUnavailable := .stringExpressionUnavailable
    unsupportedDateCalendar := .unsupportedDateCalendar
    temporalValueFailure := .temporalValueFailure
    worldUnavailable := .worldUnavailable
    typeValidityValueFailure := .typeValidityValueFailure
    groupUnavailable := .unsupportedGroupOperand
    storedTextUnavailable := .storedTextUnavailable
    groups := context.groups.map fun groups => {
      validation := fun env reference => (groups.validation env reference).mapError failure
      computation := fun env source => (groups.computation env source).mapError failure
      fieldExtent := fun path env depth field => (groups.fieldExtent path env depth field).mapError failure
      groupExtent? := groups.groupExtent?.map fun extent path env selection =>
        (extent path env selection).mapError failure } }

inductive CheckedAddressingError where
  | temporalValueFailure
  | worldUnavailable
  | typeValidityValueFailure
  | customCondition (cause : CustomConditionLookupError)
  | unsupportedIndexedFillQuantifier
  | semanticIndex (cause : SemanticIndexContextError)
  | indexPreliminary (cause : CheckedIndexPreliminaryError)
  | stringExpression (cause : StringComputationFault)
  | temporalUnavailable
  | constructedDate (cause : ConstructedDateEvaluationFault)
  | addressing (cause : StarAddressingError)
  | group (cause : CheckedGroupPresenceError)
  | field (field : FieldId) (cause : ResolveError)
  | environment (cause : EnvBindingError)
  | document (cause : CheckedDocumentError)
  | rowEnvironment (cause : ActualRowEnvironmentError)
  | checkedDocumentRequired (path : GroupPath)
  | repetitionNotUniqueResult (row : Env)
  | partialUnavailable (row : Env) (field : FieldId)
  | filteredFieldFillComputation
  /-- A certified operand's stored payload contradicted the declaration that certified it. No
  checked certificate can produce one, so this class exists to be *reported* rather than skipped:
  a family whose standalone evaluation names such a payload and whose condition-leaf evaluation
  silently dropped it would be two accounts of one certificate. -/
  | operandPayload (address : CellAddr)
  deriving Repr, DecidableEq

def CheckedAddressingError.isFilterValueFailure : CheckedAddressingError → Bool
  | .temporalValueFailure | .typeValidityValueFailure
  | .stringExpression .emptyPattern => true
  | .addressing error => error.isFilterValueFailure
  | _ => false

/-- A model-independent computation context asks its checked document to resolve a column;
the document retains index preparation and exact selected addresses. A keyed read asks only for `lookup`,
which a reader may answer without building the column per read (`CheckedDocument.heldColumnReader`). -/
structure SemanticIndexColumnReader where
  column : SemanticIndexGroup → FieldId → Env → Except CheckedAddressingError ResolvedSemanticIndexColumn
  lookup : SemanticIndexGroup → FieldId → Env → Except CheckedAddressingError SemanticIndexEntryLookup :=
    fun group target outer => (column group target outer).map (·.entryLookup)
  lookup_eq : ∀ group target outer, lookup group target outer = (column group target outer).map (·.entryLookup) := by
    intros; rfl

/-- Two readers resolving the same columns are one reader, since `SemanticIndexColumnReader.lookup_eq` fixes each one's lookup: a caller
may hand over a reader with cheaper lookups wherever a proof names the plain one. -/
theorem SemanticIndexColumnReader.ext_column {a b : SemanticIndexColumnReader} (same : a.column = b.column) :
    a = b := by
  cases a with | mk column lookup lookup_eq =>
  cases b with | mk column' lookup' lookup_eq' =>
  cases same
  have : lookup = lookup' := by funext group target outer; rw [lookup_eq, lookup_eq']
  subst this; rfl

/-- Read a certified key and target through one phase-aware selection path. The column reader
retains current computed payloads; `spec/08` §4.2 owns per-lookup versus per-column failure. -/
def CheckedSemanticIndexSource.observeColumnWith (source : CheckedSemanticIndexSource model)
    (phase : Phase) (readColumn : SemanticIndexColumnReader) (outer : Env)
    (read : FieldId → CheckedCell) (stored : FieldId → Option String) :
    Except CheckedAddressingError CellObservation := do
  let column ← readColumn.lookup source.group source.targetDeclaration.id outer
  let key ← source.observeCurrentKey phase read stored |>.mapError .semanticIndex
  pure (column.observe phase source.numericIndex key)

/-- Select a concrete row through the phase-aware index column without reading its target.
A scalar-only column cannot supply a row and is a structural failure, not an absent key. The column
is resolved for the target, so a selected row lacking the target's lower row selects as empty. -/
def CheckedSemanticIndexSource.selectEnvironmentWith (source : CheckedSemanticIndexSource model)
    (phase : Phase) (readColumn : SemanticIndexColumnReader) (outer : Env)
    (read : FieldId → CheckedCell) (stored : FieldId → Option String) :
    Except CheckedAddressingError (CellObservation Env) := do
  let column ← readColumn.lookup source.group source.targetDeclaration.id outer
  let key ← source.observeCurrentKey phase read stored |>.mapError .semanticIndex
  match column.lookupEnvironment phase source.numericIndex key with
  | .value (some environment) => pure (.value environment)
  | .value none => throw (.checkedDocumentRequired source.group.path)
  | .empty => pure .empty
  | .unknown cause => pure (.unknown cause)
  | .poison cause => pure (.poison cause)

/-- Compatibility name for the original one-star projection API. -/
abbrev CheckedStarDocumentError := CheckedAddressingError

end A12Kernel
