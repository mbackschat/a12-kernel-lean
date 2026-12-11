module

public import A12Kernel.Elaboration.NumericAggregate.Fields
public import A12Kernel.Elaboration.PartialSemanticIndex

public section

namespace A12Kernel

/-- A Number field below one selected parent, reopening only its lowest repeatable level. -/
structure CheckedKeyedNumberProductOperand (model : FlatModel) where
  private mk ::
  source : CheckedKeyedEntityExtent model
  star : CheckedStarFieldPath model
  targetOwned : source.target = .star star
  field : FlatNumberField
  fieldOwned : star.declaration.toNumberField? = some field
  lowestStar : star.path.firstStar + 1 = star.path.axes.length

namespace CheckedKeyedNumberProductOperand

def sideWith (source : CheckedKeyedNumberProductOperand model) (phase : Phase)
    (document : Document) (outer : Env) (direct : FieldId → CheckedCell)
    (stored : FieldId → Option String) (read : Env → FieldId → CheckedCell)
    (column : SemanticIndexColumnReader) :
    Except CheckedAddressingError (ResolvedValueListSide .number) :=
  selectedValueListSideWith (.inr source.source) phase document outer direct stored read column
    (fun _ value => pure value.asNumberValueListCell) (missingStarIsOmitted := true)

def sideIn (source : CheckedKeyedNumberProductOperand model) (phase : Phase)
    (document : CheckedDocument model) (outer : Env)
    (selected : SelectedIndexPreliminaries document := .direct document) :
    Except CheckedAddressingError (ResolvedValueListSide .number) :=
  source.sideWith phase document.source.toDocument outer (document.computationContextAt outer).read
    (document.computationContextAt outer).storedText document.computationFillContext.read
    (document.heldColumnReader selected)

end CheckedKeyedNumberProductOperand

/-- Each independently keyed operand retains its own selection; the shared owning group is a
static admission constraint, not a runtime row identity (spec/07 §3.8). -/
structure CheckedSelectedNumericProductAggregate (model : FlatModel) where
  left : CheckedKeyedNumberProductOperand model
  right : CheckedKeyedNumberProductOperand model
  sameGroup : left.star.declaration.groupPath = right.star.declaration.groupPath

/-- A key on one side below a nested group's index: the keyed operand reads its selected row's list
and the unkeyed one the caller's own rows, the two lists paired by position as two keyed lists are,
measured on kernel 31.3.1 with even and ragged lists and a missed key
([checkpoint](../../../docs/sources/static-admission-and-class-probes.md#src-product-nested-mixed-key)).
`keyedLeft` keeps the authored side, which fixes the scan order. -/
structure CheckedMixedNumericProductAggregate (model : FlatModel) where
  keyed : CheckedKeyedNumberProductOperand model
  current : CheckedStarNumberSource model
  keyedLeft : Bool
  sameGroup : keyed.star.declaration.groupPath = current.source.declaration.groupPath

inductive CheckedNumericProductAggregate (model : FlatModel) where
  | row (source : CheckedRowNumericProductAggregate model)
  | selected (source : CheckedSelectedNumericProductAggregate model)
  | mixed (source : CheckedMixedNumericProductAggregate model)

private def requireKeyedProductLowestStar (source : CheckedKeyedEntityExtent model) :
    Except NumericProductAggregateElabError Unit :=
  match source.target with
  | .star star =>
      if star.path.firstStar + 1 = star.path.axes.length then pure ()
      else throw (.wildcardOnlyAtLowestLevel star.declaration.path)
  | _ => throw .incompatibleTopology

private def certifyKeyedProductOperand (source : CheckedKeyedEntityExtent model) :
    Except NumericProductAggregateElabError (CheckedKeyedNumberProductOperand model) := do
  match hTarget : source.target with
  | .star star =>
      if hLowest : star.path.firstStar + 1 = star.path.axes.length then
        match hField : star.declaration.toNumberField? with
        | none => throw (.source (.fieldNotNumber star.declaration.path))
        | some field => pure {
            source, star, targetOwned := hTarget, field, fieldOwned := hField
            lowestStar := hLowest }
      else throw (.wildcardOnlyAtLowestLevel star.declaration.path)
  | _ => throw .incompatibleTopology

/-- A Number star keyed on its own, gated as one operand of a keyed pair. -/
private def elaborateKeyedProductOperand (model : FlatModel) [FlatModel.Validity model]
    (declaringGroup writtenGroup : GroupPath) (star : SurfaceStarFieldPath) (key : SurfaceSemanticIndexKey)
    (having : Option SurfaceCorrelatedHaving) :
    Except NumericProductAggregateElabError (CheckedKeyedNumberProductOperand model) := do
  let source ← elaborateKeyedEntityExtent model declaringGroup { target := .star star, key }
    (some (model.repeatableScopeForGroupPath writtenGroup)) |>.mapError .keyed
  if having.isSome then throw .wildcardAtLowestRepeatableLevelRequired
  requireKeyedProductLowestStar source
  certifyKeyedProductOperand source

/-- A pair with one operand keyed passes both operands' own gates, from the left, and the owning-group
gate before the key decides. A key on a root group's semantic index then refuses the pair, measured
with either side keyed beside a fixed and a repeatable root, on a rule and a computation; a key on a
nested group's index is admitted when the declaring group binds the unkeyed operand's rows
([checkpoint](../../../docs/sources/static-admission-and-class-probes.md#src-product-root-index-key)). -/
private def elaborateMixedKeyProduct (keyed : CheckedKeyedNumberProductOperand model)
    (keyedLeft : Bool) (unkeyed : FlatFieldDecl ⊕ CheckedStarNumberSource model) :
    Except NumericProductAggregateElabError (CheckedMixedNumericProductAggregate model) := do
  let keyedGroup := keyed.star.declaration.groupPath
  let unkeyedGroup := match unkeyed with
    | .inl declaration => declaration.groupPath
    | .inr current => current.source.declaration.groupPath
  if keyedGroup != unkeyedGroup then
    if keyedLeft then throw (.differentGroups keyedGroup unkeyedGroup)
    else throw (.differentGroups unkeyedGroup keyedGroup)
  if keyed.source.selection.group.path.length == 1 then throw .rootIndexKeyBesideUnkeyed
  match unkeyed with
  -- A field on no repeatable level cannot share the keyed star's repeatable group; kept total.
  | .inl _ => throw .incompatibleTopology
  | .inr current =>
      if hGroup : keyed.star.declaration.groupPath = current.source.declaration.groupPath then
        pure { keyed, current, keyedLeft, sameGroup := hGroup }
      else throw .incompatibleTopology

def elaborateNumericProductAggregate (model : FlatModel) [FlatModel.Validity model] (declaringGroup : GroupPath)
    (authored : SurfaceNumericProductAggregate) (writtenGroup : GroupPath := declaringGroup) :
    Except NumericProductAggregateElabError (CheckedNumericProductAggregate model) := do
  match authored.leftKey, authored.rightKey with
  | none, none => .row <$> elaborateRowNumericProductAggregate model declaringGroup authored writtenGroup
  | some leftKey, some rightKey =>
      let left ← elaborateKeyedEntityExtent model declaringGroup { target := .star authored.left, key := leftKey }
        (some (model.repeatableScopeForGroupPath writtenGroup)) |>.mapError .keyed
      let right ← elaborateKeyedEntityExtent model declaringGroup { target := .star authored.right, key := rightKey }
        (some (model.repeatableScopeForGroupPath writtenGroup)) |>.mapError .keyed
      if left.groupPath != right.groupPath then throw (.differentGroups left.groupPath right.groupPath)
      -- Operand by operand from the left, as measured for an unkeyed pair (spec/07 §3.8, inbound
      -- 2026-10-18); that a key leaves the order unchanged is assumed, not measured.
      if authored.leftHaving.isSome then throw .wildcardAtLowestRepeatableLevelRequired
      requireKeyedProductLowestStar left
      if authored.rightHaving.isSome then throw .wildcardAtLowestRepeatableLevelRequired
      requireKeyedProductLowestStar right
      let left ← certifyKeyedProductOperand left
      let right ← certifyKeyedProductOperand right
      if hGroup : left.star.declaration.groupPath = right.star.declaration.groupPath then
        pure (.selected { left, right, sameGroup := hGroup })
      else throw (.differentGroups left.star.declaration.groupPath right.star.declaration.groupPath)
  | some leftKey, none => do
      let left ← elaborateKeyedProductOperand model declaringGroup writtenGroup authored.left leftKey
        authored.leftHaving
      let right ← checkUnkeyedNumericProductOperand model declaringGroup writtenGroup
        authored.right authored.rightHaving
      .mixed <$> elaborateMixedKeyProduct left true right
  | none, some rightKey => do
      let left ← checkUnkeyedNumericProductOperand model declaringGroup writtenGroup
        authored.left authored.leftHaving
      let right ← elaborateKeyedProductOperand model declaringGroup writtenGroup authored.right rightKey
        authored.rightHaving
      .mixed <$> elaborateMixedKeyProduct right false left

namespace CheckedMixedNumericProductAggregate

/-- The two sides in authored order. -/
def ordered (source : CheckedMixedNumericProductAggregate model) (keyed current : α) : α × α :=
  if source.keyedLeft then (keyed, current) else (current, keyed)

/-- Pair the two read sides in authored order, each keeping its own declaration's signedness. -/
def evaluateSides (source : CheckedMixedNumericProductAggregate model)
    (keyed current : ResolvedValueListSide .number) : NumericOperand :=
  let (left, right) := source.ordered keyed current
  let (leftSigned, rightSigned) := source.ordered source.keyed.field.info.signed source.current.field.info.signed
  evalIndependentNumericProductAggregate left right leftSigned rightSigned

/-- The unkeyed side: the caller's own in-capacity rows of the star, an open declared tail kept. -/
def currentSideAt (source : CheckedMixedNumericProductAggregate model) (phase : Phase)
    (document : Document) (outer : Env) (read : Env → FieldId → CheckedCell) :
    Except StarAddressingError (ResolvedValueListSide .number) := do
  let resolved ← source.current.source.path.resolveInCapacity document outer
  pure { cells := resolved.environments.map (source.current.checkedValueListCellAt phase read)
         hasUninstantiatedTail := resolved.domain.hasOpenTail, hasHaving := false }

def currentSideIn (source : CheckedMixedNumericProductAggregate model) (phase : Phase)
    (document : CheckedDocument model) (outer : Env) :
    Except CheckedAddressingError (ResolvedValueListSide .number) := do
  let resolved ← source.current.source.path.resolveInCapacity document.source.toDocument outer
    |>.mapError .addressing
  let cells ← resolved.environments.mapM
    (CheckedRowNumericProductAggregate.checkedDocumentValueListCellAt source.current phase document)
  pure { cells, hasUninstantiatedTail := resolved.domain.hasOpenTail, hasHaving := false }

end CheckedMixedNumericProductAggregate

namespace CheckedNumericProductAggregate

def bindingScopes : CheckedNumericProductAggregate model → List (List RepeatableLevel)
  | .row source => [source.left.source.bindingScope, source.right.source.bindingScope]
  | .selected source => source.left.source.bindingScopes ++ source.right.source.bindingScopes
  | .mixed source =>
      let (left, right) := source.ordered source.keyed.source.bindingScopes [source.current.source.bindingScope]
      left ++ right

def scaleSummary : CheckedNumericProductAggregate model → NumericScaleSummary
  | .row source => source.scaleSummary
  | .selected source => NumericScaleSummary.binary .multiply
      source.left.field.info.staticSummary
      source.right.field.info.staticSummary
  | .mixed source =>
      let (left, right) := source.ordered source.keyed.field.info.staticSummary
        source.current.field.info.staticSummary
      NumericScaleSummary.binary .multiply left right

def referencesField (source : CheckedNumericProductAggregate model) (field : FieldId) : Bool :=
  match source with
  | .row source => source.left.field.id == field || source.right.field.id == field
  | .selected source => source.left.source.referencesField field || source.right.source.referencesField field
  | .mixed source => source.keyed.source.referencesField field || source.current.field.id == field

def evaluateAt (source : CheckedNumericProductAggregate model) (phase : Phase)
    (document : Document) (outer : Env) (read : Env → FieldId → CheckedCell)
    (selectedRead : CheckedKeyedNumberProductOperand model → Except StarAddressingError (ResolvedValueListSide .number) :=
      fun source => .error (.unsupportedGroupOperand source.source.groupPath)) :
    Except StarAddressingError NumericOperand := do
  match source with
  | .row source => source.evaluateAt phase document outer read
  | .selected source =>
      let left ← selectedRead source.left
      let right ← selectedRead source.right
      pure (evalIndependentNumericProductAggregate left right source.left.field.info.signed source.right.field.info.signed)
  | .mixed source =>
      if source.keyedLeft then
        let keyed ← selectedRead source.keyed
        pure (source.evaluateSides keyed (← source.currentSideAt phase document outer read))
      else
        let current ← source.currentSideAt phase document outer read
        pure (source.evaluateSides (← selectedRead source.keyed) current)

def evaluateCheckedDocumentAt (source : CheckedNumericProductAggregate model) (phase : Phase)
    (document : CheckedDocument model) (outer : Env)
    (selected : SelectedIndexPreliminaries document := .direct document) :
    Except CheckedAddressingError NumericOperand := do
  match source with
  | .row source => source.evaluateCheckedDocumentAt phase document outer
  | .selected source =>
      let left ← source.left.sideIn phase document outer selected
      let right ← source.right.sideIn phase document outer selected
      pure (evalIndependentNumericProductAggregate left right source.left.field.info.signed source.right.field.info.signed)
  | .mixed source =>
      if source.keyedLeft then
        let keyed ← source.keyed.sideIn phase document outer selected
        pure (source.evaluateSides keyed (← source.currentSideIn phase document outer))
      else
        let current ← source.currentSideIn phase document outer
        pure (source.evaluateSides (← source.keyed.sideIn phase document outer selected) current)

def evaluateValidation (source : CheckedNumericProductAggregate model)
    (document : Document) (outer : Env) (read : Env → FieldId → RawCell) :
    Except StarAddressingError NumericOperand :=
  match source with
  | .row source => source.evaluateValidation document outer read
  | .selected source => .error (.unsupportedGroupOperand source.left.source.groupPath)
  | .mixed source => .error (.unsupportedGroupOperand source.keyed.source.groupPath)

def evaluatePartial (source : CheckedNumericProductAggregate model)
    (document : Document) (outer : Env) (scope : ValidationRelevanceScope)
    (read : Env → FieldId → RawCell) : Except StarAddressingError PartialValidationNumberAggregateResult :=
  match source with
  | .row source => source.evaluatePartial document outer scope read
  | .selected source => .error (.unsupportedGroupOperand source.left.source.groupPath)
  | .mixed source => .error (.unsupportedGroupOperand source.keyed.source.groupPath)

private def partialProductCell (read : Env → FieldId → Except CheckedAddressingError (Option CheckedCell))
    (environment : Env) (field : FieldId) : Except CheckedAddressingError (ValueListCell .number) := do
  let some cell ← read environment field | throw (.partialUnavailable environment field)
  pure (observeCell .validation cell).asNumberValueListCell

private def partialProductCells (read : Env → FieldId → Except CheckedAddressingError (Option CheckedCell))
    (field : FieldId) : List Env → Except CheckedAddressingError (List (ValueListCell .number))
  | [] => pure []
  | environment :: rest => do
      let cell ← partialProductCell read environment field
      match cell with
      | .unknown _ => pure [cell]
      | _ => pure (cell :: (← partialProductCells read field rest))

private def partialSelectedProductSide (source : CheckedKeyedNumberProductOperand model)
    (document : CheckedDocument model) (view : CheckedPartialPreliminary model)
    (scope : ValidationRelevanceScope) (outer : Env)
    (read : Env → FieldId → Except CheckedAddressingError (Option CheckedCell)) :
    Except CheckedAddressingError (Option (ResolvedValueListSide .number)) := do
  let selection := source.source.selection.indexSource
  match ← source.source.selectPartial view outer read with
  | none => pure none
  | some (.unknown cause) | some (.poison cause) => pure (some { cells := [.unknown cause], hasUninstantiatedTail := false, hasHaving := false })
  | some .empty =>
      if !(← source.star.productExtentRelevant scope outer selection.group.level? |>.mapError .addressing) then
        return none
      pure (some { cells := [], hasUninstantiatedTail := true, hasHaving := false })
  | some (.value environment) =>
      if !(← source.star.productExtentRelevant scope environment |>.mapError .addressing) then return none
      let resolved ← source.star.path.resolveInCapacity document.source.toDocument environment |>.mapError .addressing
      let cells ← partialProductCells read source.field.id resolved.environments
      pure (some { cells, hasUninstantiatedTail := resolved.domain.hasOpenTail, hasHaving := false })

private def partialProductRows (left right : CheckedStarNumberSource model)
    (read : Env → FieldId → Except CheckedAddressingError (Option CheckedCell)) :
    List Env → Except CheckedAddressingError (List ResolvedNumericProductRow)
  | [] => pure []
  | environment :: rest => do
      let leftCell ← partialProductCell read environment left.field.id
      match leftCell with
      | .unknown _ => pure [{ left := leftCell, right := .empty }]
      | _ =>
          let rightCell ← partialProductCell read environment right.field.id
          match rightCell with
          | .unknown _ => pure [{ left := leftCell, right := rightCell }]
          | _ => pure ({ left := leftCell, right := rightCell } :: (← partialProductRows left right read rest))

/-- Both product forms use declared extent for relevance and physical extent for values.
Selection and reached cell reads retain call-local unavailability (spec/07 §3.8, spec/10 §5). -/
def evaluatePartialDocument (source : CheckedNumericProductAggregate model)
    (document : CheckedDocument model) (outer : Env) (scope : ValidationRelevanceScope)
    (read : Env → FieldId → Except CheckedAddressingError (Option CheckedCell)) :
    Except CheckedAddressingError PartialValidationNumberAggregateResult := do
  match source with
  | .row source =>
      if !(← source.left.source.productExtentRelevant scope outer |>.mapError .addressing) ||
          !(← source.right.source.productExtentRelevant scope outer |>.mapError .addressing) then return .nonRelevant
      let resolved ← source.left.source.path.resolveInCapacity document.source.toDocument outer |>.mapError .addressing
      let rows ← partialProductRows source.left source.right read resolved.environments
      pure (.evaluated (evalNumericProductAggregate {
        rows, leftSigned := source.left.field.info.signed, rightSigned := source.right.field.info.signed
        hasUninstantiatedTail := resolved.domain.hasOpenTail }))
  | .selected source =>
      let view ← document.applyPartialGeneratedPreliminaryForScope scope |>.mapError .indexPreliminary
      let some left ← partialSelectedProductSide source.left document view scope outer read | return .nonRelevant
      if let .error cause := left.available then return .evaluated (.unknown cause)
      let some right ← partialSelectedProductSide source.right document view scope outer read | return .nonRelevant
      pure (.evaluated (evalIndependentNumericProductAggregate left right
        source.left.field.info.signed source.right.field.info.signed))
  | .mixed source =>
      -- Each side as its own product form reads it: the keyed side through its selection, the
      -- unkeyed side over its declared extent at the caller's row; the left side first.
      let keyedSide : Except CheckedAddressingError (Option (ResolvedValueListSide .number)) := do
        let view ← document.applyPartialGeneratedPreliminaryForScope scope |>.mapError .indexPreliminary
        partialSelectedProductSide source.keyed document view scope outer read
      let currentSide : Except CheckedAddressingError (Option (ResolvedValueListSide .number)) := do
        if !(← source.current.source.productExtentRelevant scope outer |>.mapError .addressing) then
          return none
        let resolved ← source.current.source.path.resolveInCapacity document.source.toDocument outer
          |>.mapError .addressing
        let cells ← partialProductCells read source.current.field.id resolved.environments
        pure (some { cells, hasUninstantiatedTail := resolved.domain.hasOpenTail, hasHaving := false })
      let (first, second) := source.ordered keyedSide currentSide
      let some firstSide ← first | return .nonRelevant
      if let .error cause := firstSide.available then return .evaluated (.unknown cause)
      let some secondSide ← second | return .nonRelevant
      let (keyed, current) := if source.keyedLeft then (firstSide, secondSide) else (secondSide, firstSide)
      pure (.evaluated (source.evaluateSides keyed current))

end CheckedNumericProductAggregate
end A12Kernel
