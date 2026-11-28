module

public import A12Kernel.Elaboration.CheckedCellPlacement
public import A12Kernel.Elaboration.GroupOccurrence
public import A12Kernel.Elaboration.CheckedCellIndex
public import A12Kernel.Elaboration.Flat.Capacity
public import A12Kernel.Elaboration.Flat.RepeatedKeys
public import A12Kernel.Elaboration.StringContext
public import A12Kernel.Elaboration.DateRangeRuntimeInput
public import A12Kernel.Elaboration.PartialDateInput
public import A12Kernel.Elaboration.OmittingDateInput
public import A12Kernel.Elaboration.DateTimeInput
public import A12Kernel.Elaboration.TimeInput
public import A12Kernel.Semantics.NumericInput
public import A12Kernel.Semantics.ScalarText
public import A12Kernel.Semantics.StarAddressing
public import A12Kernel.Semantics.StringComputation

public section

/-! # Admitting a document's source data

A document's source data, the classified cells and instantiated rows a reader produced, and the checks
`checkDocument` runs once over them: row topology, group occurrences, cell addresses and each placed
cell's formal check. They read the model and the source data only, so they live apart from the checked
document they let through, whose module keeps its construction, its overlays and its reads. -/

namespace A12Kernel

/-- The original object can remain text even after formal parsing succeeds (spec/09 §3.3, V1 ingress). Classified input otherwise retains each kind's existing identity, including Number's explicit decimal representation. -/
inductive SourceRepresentation where
  | classified
  | unconvertedText
  deriving Repr, DecidableEq

/-- One physically placed field plus its parser-boundary classification. `stored` retains application text. `raw` remains caller-classified for non-Number kinds and must match the canonical Boolean/Confirm classifier plus the bounded DateRange classifier whenever its declaration and zone are supported. A filled Number may carry an explicit decimal representation in `numericDecimal`; `none` selects the exact String-valued regime already carried by `stored`. Document checking derives and verifies the selected formal-read classification. An absent cell has no entry. -/
structure ClassifiedCellInput where
  address : CellAddr
  stored : String
  raw : RawCell
  /-- Explicit decimal-valued Number input. On a filled Number, `none` means the exact String-valued `stored` input; non-Number and present-empty inputs also require `none`. -/
  numericDecimal : Option NumericInputDecimal := none
  sourceRepresentation : SourceRepresentation := .classified
  deriving Repr, DecidableEq

/-- Finite immutable document data. Rows and nonrepeatable group instances remain independent of placed cells. -/
structure DocumentData where
  instantiatedRows : List RowAddr
  cells : List ClassifiedCellInput
  /-- Written nonrepeatable group instances. Only structural findings read them; presence semantics derive from rows and admitted content. -/
  groupOccurrences : List GroupOccurrence := []
  /-- The model's repeatable levels, each with its nearest repeatable ancestor's, which the row table tests
  once each for star addressing; empty, star addressing tests a level's every candidate parent. -/
  levelParents : List (RepeatableLevel × RepeatableLevel) := []
  /-- The rows filed by level and by address, built when first read and shared by every document read from
  this data (`Document.rowTable`). -/
  rowTable : Cache (Thunk RowTable) := .of (Thunk.mk fun _ => .of instantiatedRows levelParents)
  deriving Repr, DecidableEq

namespace DocumentData

/-- The rows instantiated at `level`, in document order. -/
@[expose] def rowsAtLevel (data : DocumentData) (level : RepeatableLevel) : List RowAddr :=
  data.instantiatedRows.filter (·.group == level)

/-- Compile finite transport data to the established pure lookup view used by addressing semantics. -/
@[expose] def toDocument (data : DocumentData) : Document where
  instantiatedRows := data.instantiatedRows
  rawCells := fun address =>
    (data.cells.find? fun cell => cell.address == address).map (·.stored)
  rowTable := data.rowTable

/-- `rowsAtLevel` read from the row table the data carries. -/
def rowsAtLevelFast (data : DocumentData) (level : RepeatableLevel) : List RowAddr :=
  data.toDocument.rowsAtLevel level

@[csimp] theorem rowsAtLevel_eq_fast : @rowsAtLevel = @rowsAtLevelFast := by
  funext data level
  simp only [rowsAtLevel, rowsAtLevelFast, toDocument, Document.rowsAtLevel]

/-- The rows instantiated at `level` whose parent path is `parent`, in document order. -/
@[expose] def rowsUnder (data : DocumentData) (level : RepeatableLevel) (parent : List Nat) : List RowAddr :=
  data.instantiatedRows.filter fun row => row.group == level && row.path.dropLast == parent

/-- `rowsUnder` read from the row table the data carries. -/
def rowsUnderFast (data : DocumentData) (level : RepeatableLevel) (parent : List Nat) : List RowAddr :=
  data.toDocument.rowsUnder level parent

@[csimp] theorem rowsUnder_eq_fast : @rowsUnder = @rowsUnderFast := by
  funext data level parent
  simp only [rowsUnder, rowsUnderFast, toDocument, Document.rowsUnder]

end DocumentData

inductive CheckedDocumentError where
  | duplicateRow (row : RowAddr)
  | duplicateCell (address : CellAddr)
  | incoherentCell (address : CellAddr)
  | unknownRowGroup (row : RowAddr)
  | invalidRowDepth (row : RowAddr) (expected : Nat)
  | zeroRowIndex (row : RowAddr)
  | missingParentRow (row parent : RowAddr)
  | nonprefixRow (row predecessor : RowAddr)
  | fieldAddress (address : CellAddr) (cause : ResolveError)
  | invalidCellDepth (address : CellAddr) (expected : Nat)
  | zeroCellIndex (address : CellAddr)
  | missingRow (row : RowAddr)
  | incoherentRepeatableScope (scope : List RepeatableLevel)
  | nonNumericField (address : CellAddr)
  /-- The stored-text read was asked for a declaration whose stored text is not its whole input. -/
  | nonPartialDateField (address : CellAddr)
  /-- A nonrepeatable group instance whose path declares no field beneath it, names a repeatable group, repeats, or whose coordinates do not address instantiated enclosing rows. -/
  | incoherentGroupOccurrence (occurrence : GroupOccurrence)
  deriving Repr, DecidableEq

/-- The cell finding a pre-check refusal stores: the two blank refusals share one cause. -/
def UniversalFormalRefusal.formalCause : UniversalFormalRefusal → FormalCause
  | .valueTooLong => .valueTooLong
  | .characterNotInCharset => .unsupportedCharacter
  | .leadingBlank | .trailingBlank => .leadingOrTrailingSpace

def firstDuplicateRow? : List RowAddr → Option RowAddr
  | [] => none
  | row :: rest =>
      if rest.contains row then some row else firstDuplicateRow? rest

theorem firstDuplicateRow_none_iff_nodup (rows : List RowAddr) :
    firstDuplicateRow? rows = none ↔ rows.Nodup := by
  induction rows with
  | nil => simp [firstDuplicateRow?]
  | cons row remaining inductionHypothesis =>
      by_cases member : row ∈ remaining <;>
        simp [firstDuplicateRow?, member, inductionHypothesis]

def firstDuplicateCell? : List ClassifiedCellInput → Option CellAddr
  | [] => none
  | cell :: rest =>
      if rest.any fun candidate => candidate.address == cell.address then
        some cell.address
      else
        firstDuplicateCell? rest

/-- `firstDuplicateRow?`, each row's later occurrences counted in a slot table rather than by scanning the
rows after it, which cost rows squared per document (scaling guard, 2026-11-16). -/
def firstDuplicateRowFast? (rows : List RowAddr) : Option RowAddr := firstRepeatedFast? RowAddr.slotKey id rows

@[csimp] theorem firstDuplicateRow?_eq_fast : @firstDuplicateRow? = @firstDuplicateRowFast? := by
  funext rows
  rw [firstDuplicateRowFast?,
    firstRepeatedFast?_eq RowAddr.slotKey id (fun _ _ same => congrArg RowAddr.slotKey same)]
  refine firstRepeated_eq id firstDuplicateRow? rfl (fun row rest => ?_) rows
  by_cases member : row ∈ rest <;> simp [firstDuplicateRow?, member]

/-- `firstDuplicateCell?`, each address's later occurrences counted in a slot table. -/
def firstDuplicateCellFast? (cells : List ClassifiedCellInput) : Option CellAddr :=
  firstRepeatedFast? (·.address.slotKey) (·.address) cells

@[csimp] theorem firstDuplicateCell?_eq_fast : @firstDuplicateCell? = @firstDuplicateCellFast? := by
  funext cells
  rw [firstDuplicateCellFast?, firstRepeatedFast?_eq _ _ (fun _ _ same => by rw [same])]
  exact firstRepeated_eq (·.address) firstDuplicateCell? rfl (fun _ _ => rfl) cells

def parentRow? (scope : List RepeatableLevel) (row : RowAddr) :
    Option RowAddr :=
  match scope.reverse, row.path.reverse with
  | _ :: parentLevel :: _, _ :: _ =>
      some { group := parentLevel, path := row.path.dropLast }
  | _, _ => none

def predecessorRow? (row : RowAddr) : Option RowAddr :=
  match row.path.reverse with
  | [] => none
  | coordinate :: _ =>
      if coordinate ≤ 1 then none
      else some {
        group := row.group
        path := row.path.dropLast ++ [coordinate - 1]
      }

structure CheckedRows (rows : List RowAddr) : Type where
  nodup : rows.Nodup

def validateRows (model : FlatModel) (rows : List RowAddr) (hasRow : RowAddr → Bool) :
    Except CheckedDocumentError (CheckedRows rows) := do
  let checkedRows ← match duplicate : firstDuplicateRow? rows with
  | some row => throw (.duplicateRow row)
  | none =>
      pure {
        nodup := firstDuplicateRow_none_iff_nodup rows |>.mp duplicate
      }
  for row in rows do
    let group ← match model.repeatableGroupAtLevel? row.group with
      | some group => pure group
      | none => throw (.unknownRowGroup row)
    let scope := model.repeatableScopeForGroupPath group.path
    if row.path.length != scope.length then
      throw (.invalidRowDepth row scope.length)
    if row.path.any (· == 0) then
      throw (.zeroRowIndex row)
    match parentRow? scope row with
    | some parent =>
        if !hasRow parent then throw (.missingParentRow row parent)
    | none => pure ()
    match predecessorRow? row with
    | some predecessor =>
        if !hasRow predecessor then throw (.nonprefixRow row predecessor)
    | none => pure ()
  pure checkedRows

def validateGroupOccurrences (model : FlatModel) (hasRow : RowAddr → Bool)
    (occurrences : List GroupOccurrence) : Except CheckedDocumentError Unit :=
  match firstIncoherentGroupOccurrence? model hasRow occurrences with
  | some occurrence => throw (.incoherentGroupOccurrence occurrence)
  | none => pure ()

def validateCellAddressShape (model : FlatModel)
    (address : CellAddr) : Except CheckedDocumentError FlatFieldDecl := do
  let declaration ←
    (model.lookupUniqueId address.field).mapError (.fieldAddress address)
  if address.path.length != declaration.repeatableScope.length then
    throw (.invalidCellDepth address declaration.repeatableScope.length)
  if address.path.any (· == 0) then
    throw (.zeroCellIndex address)
  pure declaration

def validateCellAddress (model : FlatModel) (hasRow : RowAddr → Bool)
    (address : CellAddr) : Except CheckedDocumentError FlatFieldDecl := do
  let declaration ← validateCellAddressShape model address
  for row in repeatableAncestorRowsFor
      declaration.repeatableScope address.path do
    if !hasRow row then throw (.missingRow row)
  pure declaration

def ClassifiedCellInput.ordinaryCoherent
    (input : ClassifiedCellInput) : Bool :=
  input.numericDecimal.isNone && if input.stored.isEmpty then
    input.raw == .presentEmpty
  else
    match input.raw with
    | .parsed _ | .rejected _ => true
    | .empty | .presentEmpty => false

/-- Whether a declaration may hold a value whose stored text is its **whole** input. That is a Date
declaring a partial precision: such a declaration holds ordinary fully known values and partially known
ones, the latter as `Value.partialDate` carrying the stored spelling, so its text is the one channel
that reads both. -/
def FlatFieldDecl.mayStorePartialDateText
    (declaration : FlatFieldDecl) : Bool :=
  match declaration.policy.kind, declaration.toTemporalTargetPolicy? with
  | .temporal .date _, some policy => policy.partialMode != .full
  | _, _ => false

def ClassifiedCellInput.numberCoherent
    (input : ClassifiedCellInput) (constraints : NumericTargetConstraints)
    (info : NumField) : Bool :=
  if input.stored.isEmpty then
    input.numericDecimal.isNone && input.raw == .presentEmpty
  else
    let numeric := input.numericDecimal.map NumericStoredInput.decimal
      |>.getD (.text input.stored)
    (input.sourceRepresentation != .unconvertedText || input.numericDecimal.isNone) &&
      numeric.storedText == input.stored &&
      constraints.classifyFormalRead info numeric == input.raw

def ClassifiedCellInput.canonicalScalarCoherent
    (input : ClassifiedCellInput) (model : FlatModel)
    (declaration : FlatFieldDecl) : Bool :=
  match declaration.policy.kind with
  | .boolean => input.raw == classifyStoredBooleanText input.stored
  | .confirm => input.raw == classifyStoredConfirmText input.stored
  | .temporal _ _ =>
      -- The partially known arm is admitted only on a precision-partial declaration whose own
      -- classifier admits exactly the stored text as partially known, and a text value there is
      -- refused, one of the two encodings the arm replaced; the other, a stored text beside no value,
      -- is refused by `ordinaryCoherent` before this check. Whether a temporal value or a rejection
      -- agrees with its text stays the `temporallyCoherent` property's question, as on every other
      -- temporal declaration.
      match certifyPartialDateInputField declaration with
      | .error _ =>
          match input.raw with
          | .parsed (.partialDate _) => false
          | _ => true
      | .ok checked =>
          match input.raw with
          | .parsed (.temporal _) => true
          | .parsed (.partialDate text) =>
              text == input.stored && (ModelZone.ConcreteProfile.ofId? model.timeZoneId).any fun profile =>
                checked.admitsPartiallyKnownText profile text
          | .parsed _ => false
          | .empty | .presentEmpty | .rejected _ => true
  | .dateRange =>
      match declaration.toDateRangeDeclarationPolicy? with
      | none => true
      | some policy =>
          match model.classifyRuntimeDateRange policy input.stored with
          | .ok canonical => input.raw == canonical
          | .error (.unsupportedPolicy _ _) => true
          | .error (.unsupportedZone _) | .error (.unresolvableEndpoint _) => false
  | _ => true

def checkPlacedCell
    (prepared : PreparedFlatStringContext model compilePattern)
    (locale : String) (hasRow : RowAddr → Bool)
    (input : ClassifiedCellInput) :
    Except CheckedDocumentError CheckedCellPlacement := do
  let declaration ← validateCellAddress model hasRow input.address
  let coherent := match declaration.policy.kind with
    | .number info =>
        input.numberCoherent declaration.numericTargetConstraints info
    | .boolean | .confirm | .string | .enumeration | .temporal _ _ | .dateRange =>
        input.ordinaryCoherent
  if !coherent then throw (.incoherentCell input.address)
  if !input.canonicalScalarCoherent model declaration then
    throw (.incoherentCell input.address)
  let overLimit ← match model.addressOverLimit?
      declaration.repeatableScope input.address.path with
    | some overLimit => pure overLimit
    | none => throw (.incoherentRepeatableScope declaration.repeatableScope)
  let raw : RawFlatContext := {
    read := fun field => if field == input.address.field then input.raw else .empty
  }
  let base :=
    if overLimit then
      checkAdmittedRawCell input.raw
    else if declaration.stringValueMode == .raw then
      (prepared.checkContext locale raw).read input.address.field
    else match universalFormalRefusal? model.legalCharset.accepts input.stored with
      | some refusal => { rawPresent := true, parsed := none, findings := [refusal.formalCause] }
      | none => (prepared.checkContext locale raw).read input.address.field
  let numericInput := match declaration.policy.kind with
    | .number _ =>
        if input.stored.isEmpty then none
        else some (input.numericDecimal.map NumericStoredInput.decimal
          |>.getD (.text input.stored))
    | _ => none
  pure {
    address := input.address
    cell := base.withOverRepetitionIf overLimit
    storedText := some input.stored
    numericInput
    numericFormalReadText := match declaration.policy.kind, numericInput with
      | .number _, some numeric =>
          some (numeric.formalReadText
            declaration.numericTargetConstraints.minFractionalDigits)
      | _, _ => none
  }

end A12Kernel
