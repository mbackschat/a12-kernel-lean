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

inductive CheckedNumericProductAggregate (model : FlatModel) where
  | row (source : CheckedRowNumericProductAggregate model)
  | selected (source : CheckedSelectedNumericProductAggregate model)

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
nested group's index is admitted by the Kernel when the declaring group binds the unkeyed operand's
rows, but how that pair evaluates is unmeasured, so it keeps the unmapped topology refusal
([checkpoint](../../../docs/sources/static-admission-and-class-probes.md#src-product-root-index-key)). -/
private def refuseMixedKeyProduct (keyed : CheckedKeyedNumberProductOperand model)
    (keyedLeft : Bool) (unkeyedGroup : GroupPath) : Except NumericProductAggregateElabError α := do
  let keyedGroup := keyed.star.declaration.groupPath
  if keyedGroup != unkeyedGroup then
    if keyedLeft then throw (.differentGroups keyedGroup unkeyedGroup)
    else throw (.differentGroups unkeyedGroup keyedGroup)
  if keyed.source.selection.group.path.length == 1 then throw .rootIndexKeyBesideUnkeyed
  throw .incompatibleTopology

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
      let rightGroup ← checkUnkeyedNumericProductOperand model declaringGroup writtenGroup
        authored.right authored.rightHaving
      refuseMixedKeyProduct left true rightGroup
  | none, some rightKey => do
      let leftGroup ← checkUnkeyedNumericProductOperand model declaringGroup writtenGroup
        authored.left authored.leftHaving
      let right ← elaborateKeyedProductOperand model declaringGroup writtenGroup authored.right rightKey
        authored.rightHaving
      refuseMixedKeyProduct right false leftGroup

namespace CheckedNumericProductAggregate

def bindingScopes : CheckedNumericProductAggregate model → List (List RepeatableLevel)
  | .row source => [source.left.source.bindingScope, source.right.source.bindingScope]
  | .selected source => source.left.source.bindingScopes ++ source.right.source.bindingScopes

def scaleSummary : CheckedNumericProductAggregate model → NumericScaleSummary
  | .row source => source.scaleSummary
  | .selected source => NumericScaleSummary.binary .multiply
      source.left.field.info.staticSummary
      source.right.field.info.staticSummary

def referencesField (source : CheckedNumericProductAggregate model) (field : FieldId) : Bool :=
  match source with
  | .row source => source.left.field.id == field || source.right.field.id == field
  | .selected source => source.left.source.referencesField field || source.right.source.referencesField field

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

def evaluateValidation (source : CheckedNumericProductAggregate model)
    (document : Document) (outer : Env) (read : Env → FieldId → RawCell) :
    Except StarAddressingError NumericOperand :=
  match source with
  | .row source => source.evaluateValidation document outer read
  | .selected source => .error (.unsupportedGroupOperand source.left.source.groupPath)

def evaluatePartial (source : CheckedNumericProductAggregate model)
    (document : Document) (outer : Env) (scope : ValidationRelevanceScope)
    (read : Env → FieldId → RawCell) : Except StarAddressingError PartialValidationNumberAggregateResult :=
  match source with
  | .row source => source.evaluatePartial document outer scope read
  | .selected source => .error (.unsupportedGroupOperand source.left.source.groupPath)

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

end CheckedNumericProductAggregate
end A12Kernel
