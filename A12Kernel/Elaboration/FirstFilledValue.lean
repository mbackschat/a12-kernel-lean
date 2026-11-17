module

public import A12Kernel.Elaboration.NumberEntityList
public import A12Kernel.Elaboration.NumericStar
public import A12Kernel.Elaboration.DeclaredPartialFields
public import A12Kernel.Semantics.FirstFilledValue

@[expose] public section

/-! # Checked Number entity-list `FirstFilledValue` -/

namespace A12Kernel

/-- Compatibility names preserve the established `FirstFilledValue` checked API while the common entity-list authoring mechanism now lives in `NumberEntityList`. -/
abbrev SurfaceFirstFilledNumberOperand := SurfaceNumberEntityOperand
abbrev SurfaceFirstFilledNumberSource := SurfaceNumberEntitySource
abbrev CheckedFirstFilledNumberField := CheckedNumberEntityField
abbrev CheckedFirstFilledNumberOperand := CheckedNumberEntityOperand
abbrev CheckedFirstFilledNumberSource := CheckedNumberEntitySource
abbrev FirstFilledNumberElabError := NumberEntityElabError

def firstDuplicateDirectFirstFilledNumberField? :=
  @firstDuplicateDirectNumberEntityField?

def elaborateFirstFilledNumberSource := elaborateNumberEntitySource

/-- Partial validation keeps a reached nonrelevant cell distinct from both formal unavailability and an evaluated first-filled result. -/
inductive PartialValidationFirstFilledNumberResult where
  | nonRelevant
  | evaluated (result : FirstFilledNumberResult)
  deriving Repr, DecidableEq

namespace CheckedNumericStarSource

/-- Evaluate the checked ordered star through the existing prefix-terminating Number consumer. -/
def evaluateFirstFilled (checked : CheckedNumericStarSource model)
    (raw : RawSingleGroupContext) : Except NumericStarContextError FirstFilledNumberResult := do
  checked.validateContext raw
  pure (evalFirstFilledNumber (checked.resolvedValueSide raw))

end CheckedNumericStarSource

namespace CheckedStarNumberSource

/-- Shared continuation-capable worker for one reached star slot. The caller supplies the already phase-correct Number classifier, so raw checked validation and a prepared addressed consumer share the same relevance and prefix scan. -/
def scanPartialValidationFirstFilledStateWith
    (checked : CheckedStarNumberSource model)
    (scope : ValidationRelevanceScope) (classify : Env → ValueListCell .number)
    : List Env → FirstFilledNumberScanState →
      FirstFilledNumberScanState ⊕ PartialValidationFirstFilledNumberResult
  | [], state => .inl state
  | environment :: environments, state =>
      if checked.source.cellRelevant scope environment then
        match state.step (classify environment) with
        | .continue next =>
            scanPartialValidationFirstFilledStateWith checked scope classify
              environments next
        | .done result => .inr (.evaluated result.asNumber)
      else
        .inr .nonRelevant

/-- Effectful checked-document lift of the same relevance-before-cell prefix scan. -/
def scanPartialValidationFirstFilledStateResolvingWith
    (checked : CheckedStarNumberSource model)
    (scope : ValidationRelevanceScope)
    (classify : Env → Except Error (ValueListCell .number)) :
    List Env → FirstFilledNumberScanState →
      Except Error
        (FirstFilledNumberScanState ⊕ PartialValidationFirstFilledNumberResult)
  | [], state => pure (.inl state)
  | environment :: environments, state =>
      if checked.source.cellRelevant scope environment then do
        match state.step (← classify environment) with
        | .continue next =>
            checked.scanPartialValidationFirstFilledStateResolvingWith scope
              classify environments next
        | .done result => pure (.inr (.evaluated result.asNumber))
      else
        pure (.inr .nonRelevant)

/-- Raw-cell compatibility wrapper for established partial-validation consumers. -/
def scanPartialValidationFirstFilledState (checked : CheckedStarNumberSource model)
    (scope : ValidationRelevanceScope) (read : Env → FieldId → RawCell) :=
  checked.scanPartialValidationFirstFilledStateWith scope
    (checked.valueListCell read)

/-- Finish one resolved star as a standalone partial-validation `FirstFilledValue` operand. -/
def scanPartialValidationFirstFilled (checked : CheckedStarNumberSource model)
    (scope : ValidationRelevanceScope) (read : Env → FieldId → RawCell)
    (environments : List Env) (state : FirstFilledNumberScanState) :
    PartialValidationFirstFilledNumberResult :=
  match checked.scanPartialValidationFirstFilledState scope read environments state with
  | .inl next => .evaluated next.finish
  | .inr result => result

/-- Scan one already-resolved nested Number star in encounter order, checking each concrete cell's relevance immediately before its declaration-owned classification. A terminal value or formal unavailability hides every later relevance and target read. -/
def selectedPartialValidationFirstFilled (checked : CheckedStarNumberSource model)
    (resolved : ResolvedStarTopology) (scope : ValidationRelevanceScope)
    (read : Env → FieldId → RawCell) : PartialValidationFirstFilledNumberResult :=
  scanPartialValidationFirstFilled checked scope read resolved.environments
    (({} : FirstFilledNumberScanState).enterSelection
      resolved.environments.isEmpty resolved.domain.hasOpenTail false)

/-- Resolve the canonical nested topology once, then run the order-aware partial-validation first-filled scan. -/
def resolvedPartialValidationFirstFilled (checked : CheckedStarNumberSource model)
    (document : Document) (outer : Env) (scope : ValidationRelevanceScope)
    (read : Env → FieldId → RawCell) :
    Except StarAddressingError PartialValidationFirstFilledNumberResult := do
  let resolved ← checked.source.path.resolveInCapacity document outer
  pure (checked.selectedPartialValidationFirstFilled resolved scope read)

end CheckedStarNumberSource

private def scanCheckedFirstFilledNumberOperandWith
    (document : Document) (outer : Env) (scope : ValidationRelevanceScope)
    (direct : FlatContext) (filterRead : Env → FieldId → CheckedCell)
    (classifyStar : CheckedStarNumberSource model → Env → ValueListCell .number)
    (state : FirstFilledNumberScanState) :
    CheckedFirstFilledNumberOperand model →
      Except StarAddressingError
        (FirstFilledNumberScanState ⊕ PartialValidationFirstFilledNumberResult)
  | .selected source => .error (.unsupportedGroupOperand source.groupPath)
  | .field source =>
      let relevant := scope.coversCell model source.declaration.path []
      if relevant then
        match state.step (source.field.valueListCell direct) with
        | .continue next => pure (.inl next)
        | .done result => pure (.inr (.evaluated result.asNumber))
      else
        pure (.inr .nonRelevant)
  | .star source => do
      let resolved ← source.source.path.resolveInCapacity document outer
      pure (source.scanPartialValidationFirstFilledStateWith scope
        (classifyStar source)
        resolved.environments (state.enterSelection resolved.environments.isEmpty
          resolved.domain.hasOpenTail false))
  | .starHaving source => do
      let resolved ← source.source.source.path.resolveInCapacity document outer
      let candidates ← model.filterEnvironmentsIn source.source.source.path
        document outer
      let selected ← source.having.selectEnvironmentsResolving
        ({ read := model.filterRead document filterRead, world := direct.world } : CorrelationContext).asStarResolving
        outer candidates
      let inCapacity := SlotSet.of resolved.environments
      pure (source.source.scanPartialValidationFirstFilledStateWith scope
        (fun row => if inCapacity.contains row then classifyStar source.source row else .empty) selected
        (state.enterSelection selected.isEmpty resolved.domain.hasOpenTail true))
  | .group slot => .error (.unsupportedGroupOperand slot.groupPath)

private def scanCheckedFirstFilledNumberOperandsWith
    (document : Document) (outer : Env) (scope : ValidationRelevanceScope)
    (direct : FlatContext) (filterRead : Env → FieldId → CheckedCell)
    (classifyStar : CheckedStarNumberSource model → Env → ValueListCell .number) :
    List (CheckedFirstFilledNumberOperand model) → FirstFilledNumberScanState →
      Except StarAddressingError PartialValidationFirstFilledNumberResult
  | [], state => pure (.evaluated state.finish)
  | operand :: remaining, state => do
      match ← scanCheckedFirstFilledNumberOperandWith document outer scope direct
          filterRead classifyStar state operand with
      | .inl next =>
          scanCheckedFirstFilledNumberOperandsWith document outer scope direct
            filterRead classifyStar remaining next
      | .inr result => pure result

namespace CheckedNumberEntitySource

/-- Evaluate checked direct and independently resolved star slots in authored order. Relevance and filters are sampled only after every earlier slot has fallen through; no later topology or reader is touched after a terminal result. -/
@[no_expose] def evaluatePartialValidation (checked : CheckedNumberEntitySource model)
    (document : Document) (outer : Env) (scope : ValidationRelevanceScope)
    (directRead : RawFlatContext) (filterRead : Env → FieldId → CheckedCell)
    (starRead : Env → FieldId → RawCell) :
    Except StarAddressingError PartialValidationFirstFilledNumberResult :=
  scanCheckedFirstFilledNumberOperandsWith document outer scope
    (model.checkContext directRead) filterRead
    (fun source => source.valueListCell starRead) checked.operands {}

/-- Evaluate the same addressed validation prefix over one caller-prepared checked context. Direct and repeated cells therefore come from a coherent checked-document view, and structural addressing failure remains outside the semantic UNKNOWN channel. -/
@[no_expose] def evaluateValidationIn (checked : CheckedNumberEntitySource model)
    (document : Document) (outer : Env) (scope : ValidationRelevanceScope)
    (direct : FlatContext) (read : Env → FieldId → CheckedCell) :
    Except StarAddressingError PartialValidationFirstFilledNumberResult :=
  scanCheckedFirstFilledNumberOperandsWith document outer scope direct read
    (fun source => source.checkedValueListCellAt .validation read)
    checked.operands {}

/-- Evaluate the scalar computation fragment exactly when every checked operand is direct. The original source order and the shared stop-at-first scan are retained; no empty synthetic document is constructed for a repeated source. -/
def evaluateDirectComputationFirstFilled?
    (checked : CheckedNumberEntitySource model)
    (directRead : FieldId → CheckedCell) : Option FirstFilledNumberResult := do
  let (first, rest) ← checked.directFields?
  pure (match scanFirstFilledItems
      (fun field => field.valueListCellAt .computation { read := directRead })
      (first :: rest) {} with
    | .inl state => state.finish
    | .inr result => result.asNumber)

end CheckedNumberEntitySource

/-- Resolve one reached Number operand at the scan's environment. -/
private def CheckedNumberEntityOperand.computationSelection
    (document : Document) (outer : Env) (direct : FlatContext)
    (filterRead starRead : Env → FieldId → CheckedCell)
    (selectedRead : CheckedSelectedNumberEntity model → Except StarAddressingError (ResolvedValueListSide .number))
    (filterStoredText : Env → FieldId → Option String := fun _ _ => none)
    (filterNumberText : Env → FieldId → Option String := fun _ _ => none) :
    CheckedFirstFilledNumberOperand model →
      Except StarAddressingError (FirstFilledComputationSelection .number)
  | .selected source => (.side ·) <$> selectedRead source
  | .field source => pure (.cell (source.field.valueListCellAt .computation direct))
  | .star source => do
      let resolved ← source.source.path.resolveInCapacity document outer
      pure (.rows resolved.environments resolved.domain.hasOpenTail
        (source.checkedValueListCellAt .computation starRead))
  | .starHaving source => do
      let resolved ← source.source.source.path.resolveInCapacity document outer
      let candidates ← model.filterEnvironmentsIn source.source.source.path
        document outer
      pure (.filtered source.having (({ read := model.filterRead document filterRead, storedText := filterStoredText, numberText := filterNumberText, world := direct.world } : CorrelationContext).withModelComputationGroups model document) candidates
        resolved.domain.hasOpenTail (source.source.checkedValueListCellAt .computation (model.filterRead document starRead)))
  -- The group's cells in the shared walk's declaration-major index order: every row of one
  -- declaration before the next, measured over a repeatable descendant
  -- ([checkpoint](../../docs/sources/computation-scheduling-probes.md#src-fixed-group-descendants)).
  | .group slot => (.side ·) <$> slot.resolvedSideIn .computation document outer starRead

namespace CheckedNumberEntitySource

/-- Evaluate the complete checked Number entity list at computation phase. Direct, plain-star, and filtered-star slots remain authored-order lazy; filtered stars delegate to the shared one-kept-successor traversal and the first selected value or formal poison hides every later slot. -/
@[no_expose] def evaluateComputationFirstFilled
    (checked : CheckedNumberEntitySource model)
    (document : Document) (outer : Env)
    (directRead : FieldId → CheckedCell)
    (filterRead starRead : Env → FieldId → CheckedCell)
    (world : Option World := none)
    (selectedRead : CheckedSelectedNumberEntity model → Except StarAddressingError (ResolvedValueListSide .number) := fun source => .error (.unsupportedGroupOperand source.groupPath))
    (filterStoredText : Env → FieldId → Option String := fun _ _ => none)
    (filterNumberText : Env → FieldId → Option String := fun _ _ => none) :
    Except StarAddressingError FirstFilledNumberResult := do
  match ← scanComputationFirstFilledSelections outer
    (fun
      | .calendarUnavailable => .unsupportedDateCalendar
      | .valueFailure => .temporalValueFailure
      | .worldUnavailable => .worldUnavailable
      | .typeValidityValueFailure => .typeValidityValueFailure
      | .stringExpressionUnavailable => .stringExpressionUnavailable
      | .storedTextUnavailable fieldId => .storedTextUnavailable fieldId
      | .groupUnavailable path => .unsupportedGroupOperand path)
      (·.computationSelection document outer { read := directRead, world } filterRead starRead selectedRead filterStoredText filterNumberText)
      checked.operands {} with
  | .inl state => pure state.finish
  | .inr result => pure result.asNumber

private def scanDeclaredValidationFirstFilled
    {model : FlatModel} (scope : ValidationRelevanceScope)
    (read : Env → FieldId → Except CheckedAddressingError CheckedCell)
    (fields : DeclaredPartialFields) :
    List (FlatFieldDecl × Env) → FirstFilledScanState →
      Except CheckedAddressingError
        (FirstFilledScanState ⊕ PartialValidationFirstFilledNumberResult)
  | [], state => pure (.inl state)
  | (declaration, environment) :: rest, state => do
      let some cell ← fields.readCell? model scope (fun row field => some <$> read row field) declaration environment
        | return .inr .nonRelevant
      match state.step (observeCell .validation cell).asNumberValueListCell with
      | .continue next => scanDeclaredValidationFirstFilled (model := model) scope read fields rest next
      | .done result => pure (.inr (.evaluated result.asNumber))

private def scanCheckedDocumentValidationOperand
    (document : CheckedDocument model) (outer : Env)
    (selected : SelectedIndexPreliminaries document)
    (scope : ValidationRelevanceScope) (fullDomain : Bool)
    (read : Env → FieldId → Except CheckedAddressingError CheckedCell) (state : FirstFilledScanState)
    (world : Option World := none) :
    CheckedFirstFilledNumberOperand model →
      Except CheckedAddressingError
        (FirstFilledScanState ⊕ PartialValidationFirstFilledNumberResult)
  | .selected source => do
      if fullDomain then
        let side ← source.sideIn .validation document outer (selected := selected)
        return (match scanFirstFilledItems id side.cells (state.enterOperand side) with
          | .inl next => .inl next
          | .inr result => .inr (.evaluated result.asNumber))
      match ← resolveDeclaredPartialSelected source.source document scope outer (fun row field => some <$> read row field) with
      | none => pure (.inr .nonRelevant)
      | some (.unknown cause) | some (.poison cause) => pure (.inr (.evaluated (.unavailable cause)))
      | some .empty => pure (.inl (state.enterSelection true false false))
      | some (.value fields) =>
          scanDeclaredValidationFirstFilled (model := model) scope read fields fields.addresses
            (state.enterSelection fields.addresses.isEmpty false false)
  | .field source =>
      if scope.coversCell model source.declaration.path outer then do
        match state.step
            (observeCell .validation (← read outer source.field.id)).asNumberValueListCell with
        | .continue next => pure (.inl next)
        | .done result => pure (.inr (.evaluated result.asNumber))
      else
        pure (.inr .nonRelevant)
  | .star source => do
      if !fullDomain then
        let some fields ← declaredPartialFields? model [source.source.declaration]
            source.source.path.firstStar outer | return .inr .nonRelevant
        return ← scanDeclaredValidationFirstFilled (model := model) scope read fields fields.addresses
          (state.enterSelection fields.addresses.isEmpty false false)
      let resolved ←
        (source.source.path.resolveInCapacity document.source.toDocument outer)
          |>.mapError .addressing
      source.scanPartialValidationFirstFilledStateResolvingWith scope
        (fun environment =>
          (fun cell => (observeCell .validation cell).asNumberValueListCell) <$> read environment source.field.id)
        resolved.environments
        (state.enterSelection (resolved.environments.isEmpty || resolved.domain.hasEmptyPrefix)
          resolved.domain.hasOpenTail false)
  | .starHaving source => do
      let resolved ←
        (source.source.source.path.resolveInCapacity document.source.toDocument outer)
          |>.mapError .addressing
      if fullDomain then
        let result ← source.source.source.scanValidationCells source.having document outer
          (fun state cell => match state.step (observeCell .validation cell.cell).asNumberValueListCell with
            | .continue next => .inl next
            | .done result => .inr (.evaluated result.asNumber))
          (state.enter resolved.domain.hasOpenTail true) .dense world
        return result
      let candidates := resolved.environments
      let filterContext := document.resolvingCorrelationContext world
      let selected ← source.having.selectEnvironmentsResolving filterContext outer candidates
      source.source.scanPartialValidationFirstFilledStateResolvingWith scope
        (fun environment =>
          (fun cell => (observeCell .validation cell).asNumberValueListCell) <$> read environment source.source.field.id)
        selected (state.enterSelection selected.isEmpty
          resolved.domain.hasOpenTail true)
  | .group slot =>
      do
        if !fullDomain then
          let some fields ← declaredPartialFields? model (model.groupSubtreeFields slot.groupPath)
              slot.source.boundLevelCount outer | return .inr .nonRelevant
          return ← scanDeclaredValidationFirstFilled (model := model) scope read fields fields.addresses
            (state.enterSelection fields.addresses.isEmpty false false)
        let (reads, hasTail) ← model.groupOperandReads document.source.toDocument outer
          slot.source.boundLevelCount (model.groupSubtreeFields slot.groupPath) (·.repeatableScope)
          |>.mapError .addressing
        let emptyPrefix ← model.groupOperandEmptyPrefix document.source.toDocument outer
          slot.source.boundLevelCount ((model.groupSubtreeFields slot.groupPath).map (·.repeatableScope))
          |>.mapError .addressing
        scanDeclaredValidationFirstFilled (model := model) scope read { addresses := reads } reads
          (state.enterSelection (reads.isEmpty || emptyPrefix) hasTail false)

private def scanCheckedDocumentValidationOperands
    (document : CheckedDocument model) (outer : Env)
    (selected : SelectedIndexPreliminaries document)
    (scope : ValidationRelevanceScope) (fullDomain : Bool)
    (read : Env → FieldId → Except CheckedAddressingError CheckedCell)
    (world : Option World := none) :
    List (CheckedFirstFilledNumberOperand model) → FirstFilledScanState →
      Except CheckedAddressingError PartialValidationFirstFilledNumberResult
  | [], state => pure (.evaluated state.finish)
  | operand :: remaining, state => do
      match ← scanCheckedDocumentValidationOperand (world := world) document outer selected scope fullDomain read
          state operand with
      | .inl next =>
          scanCheckedDocumentValidationOperands (world := world) document outer selected scope fullDomain read
            remaining next
      | .inr result => pure result

/-- Evaluate validation-phase `FirstFilledValue` against one immutable model-certified checked document. Full-validation filters and payloads share dense successor lookahead and stop at the deciding prefix. Ordinary full rules select `fullDomain` for their implicit coordinates; partial callers supply their call-local availability-aware read. Without an override partial calls read declared coordinates, while full calls retain their validation row view. -/
@[no_expose] def evaluateCheckedDocumentValidation
    (checked : CheckedNumberEntitySource model)
    (document : CheckedDocument model) (outer : Env)
    (scope : ValidationRelevanceScope) (fullDomain : Bool := false)
    (read? : Option (Env → FieldId → Except CheckedAddressingError CheckedCell) := none)
    (world : Option World := none)
    (selected : SelectedIndexPreliminaries document := .direct document) :
    Except CheckedAddressingError PartialValidationFirstFilledNumberResult :=
  let read := read?.getD fun row field => do
    let addressed ← if fullDomain then document.fullValidationAddressedCell row field
      else document.addressedCellWithRead document.readDeclared row field
    pure addressed.cell
  scanCheckedDocumentValidationOperands (world := world) document outer selected scope fullDomain read
    checked.operands {}

/-- Scan one unfiltered checked Number star over its in-capacity extent through a caller-supplied exact-address view while retaining immutable topology and the shared cross-operand prefix state. -/
def scanCheckedStarDocumentComputationWithRead
    (source : CheckedStarNumberSource model)
    (document : CheckedDocument model)
    (read : CellAddr → Except CheckedDocumentError CheckedCell)
    (outer : Env) (state : FirstFilledScanState) :
    Except CheckedAddressingError
      (FirstFilledScanState ⊕ FirstFilledNumberResult) := do
  let resolved ←
    (source.source.path.resolveInCapacity document.source.toDocument outer)
      |>.mapError .addressing
  match ← scanFirstFilledItemsResolving
      (fun environment => do
        let cell ← document.checkedCellWithRead read environment source.field.id
        pure (observeCell .computation cell).asNumberValueListCell)
      resolved.environments
      (state.enterSelection resolved.environments.isEmpty
        resolved.domain.hasOpenTail false) with
  | .inl next => pure (.inl next)
  | .inr result => pure (.inr result.asNumber)

private def scanCheckedDocumentComputationOperand
    (document : CheckedDocument model) (outer : Env)
    (state : FirstFilledScanState)
    (world : Option World := none) :
    CheckedFirstFilledNumberOperand model →
      Except CheckedAddressingError
        (FirstFilledScanState ⊕ FirstFilledNumberResult)
  | .selected source => do
      let side ← source.sideIn .computation document outer
      pure (match scanFirstFilledItems id side.cells (state.enterOperand side) with
        | .inl next => .inl next
        | .inr result => .inr result.asNumber)
  | .field source => do
      match state.step
          (← document.numberValueListCellAt .computation [] source.field) with
      | .continue next => pure (.inl next)
      | .done result => pure (.inr result.asNumber)
  | .star source =>
      scanCheckedStarDocumentComputationWithRead source document document.read
        outer state
  | .starHaving source => do
      let resolved ←
        (source.source.source.path.resolveInCapacity document.source.toDocument outer)
          |>.mapError .addressing
      match ← scanFilteredComputationFirstFilledResolving source.having
          (document.resolvingCorrelationContextWithRead document.readDeclared world) outer
          (fun environment => do
            let cell ← document.checkedCellWithRead document.readDeclared environment source.source.field.id
            pure (observeCell .computation cell).asNumberValueListCell)
          (← source.source.source.filterEnvironments document outer false) resolved.domain.hasOpenTail state with
      | .inl next => pure (.inl next)
      | .inr result => pure (.inr result.asNumber)
  | .group slot =>
      .error (.addressing (.unsupportedGroupOperand slot.groupPath))

private def scanCheckedDocumentComputationOperands
    (document : CheckedDocument model) (outer : Env)
    (world : Option World := none) :
    List (CheckedFirstFilledNumberOperand model) → FirstFilledScanState →
      Except CheckedAddressingError FirstFilledNumberResult
  | [], state => pure state.finish
  | operand :: remaining, state => do
      match ← scanCheckedDocumentComputationOperand (world := world) document outer state operand with
      | .inl next =>
          scanCheckedDocumentComputationOperands (world := world) document outer remaining next
      | .inr result => pure result

/-- Evaluate computation-phase `FirstFilledValue` against the same checked document. The shared successor scan preserves filter poison and structural-failure timing. -/
@[no_expose] def evaluateCheckedDocumentComputation
    (checked : CheckedNumberEntitySource model)
    (document : CheckedDocument model) (outer : Env)
    (world : Option World := none) :
    Except CheckedAddressingError FirstFilledNumberResult :=
  scanCheckedDocumentComputationOperands (world := world) document outer checked.operands {}

end CheckedNumberEntitySource

end A12Kernel
