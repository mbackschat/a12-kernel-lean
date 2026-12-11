module

public import A12Kernel.Elaboration.ValidationCondition.Evaluation
public import A12Kernel.Semantics.MessageIndex
public import A12Kernel.Elaboration.CheckedMessageCache
public import A12Kernel.Elaboration.ValidationCondition.ReferenceCoordinates

@[expose] public section

/-! # A12Kernel.Elaboration.ValidationCondition.Reference — structural message references

A fired validation message carries the field instances its rule *refers to*, and that collection is a **structural projection of the checked condition**, never a trace of which cells were read. Selected operands additionally need admitted index-cache insertions and normalized query keys; this projection has no payload reader or verdict argument. The [selected-reference checkpoint](../../../docs/sources/message-and-pointer-probes.md#src-selected-message-reference-resolution) separates cache lookup from duplicate-excluding value evaluation.

The coordinate rule for ordinary and starred operands, and the projection of filter reads, live in [`ReferenceCoordinates`](ReferenceCoordinates.lean).

Two boundaries are deliberate. Membership is total over the fragment it classifies and **fails closed everywhere else**, so an unsupported operand can never be silently read as "no reference". And this projection is not attached to `FlatRuleMessage`: the emitted record still has no reference channel, because a caller that holds a fired outcome also holds the rule and its environment. [`SG10`](../../../docs/SEMANTICS-GAPS.md#sg10--message-construction-and-formal-output-integration) owns the remaining channel work and pointer-shape exclusion.
-/

namespace A12Kernel

/-- Inputs owned by cache admission, independently of payload validity or evaluation phase. Associations are supplied explicitly or derived by the shared population producer; physical row order alone does not determine them. -/
structure MessageReferenceInputs where
  cache : MessageIndexContext
  keyAt : CellAddr → Option SemanticIndexKey
  /-- The rule's `RepetitionNotUnique` result at a row, from the same evaluation that fired the
  message. Its references are the firing's duplicate cluster, so without it they are refused. -/
  repetitionAt : Option (Env → Option RepetitionNotUniqueResult) := none
  /-- The cache prepared once for every lookup the inputs answer; `PreparedMessageIndexContext.lookup_of`
  proves its lookups the cache's. -/
  prepared : Thunk PreparedMessageIndexContext := Thunk.mk fun _ => .of cache
  prepared_eq : prepared.get = .of cache := by rfl

/-- Build structural-reference inputs from one full-validation preliminary view. Unsettled host ordering fails at the affected lookup instead of refusing unrelated pointers. -/
def CheckedIndexPreliminary.messageReferenceInputs (preliminary : CheckedIndexPreliminary model) :
    Except CheckedMessageCacheError MessageReferenceInputs := do
  return { cache := ← preliminary.messageCacheContext, keyAt := preliminary.messageQueryKeyAt? }

/-- Build structural-reference inputs from the same partial view used by rule evaluation. -/
def CheckedPartialPreliminary.messageReferenceInputs (view : CheckedPartialPreliminary model) :
    Except CheckedMessageCacheError MessageReferenceInputs := do
  return { cache := ← view.messageCacheContext, keyAt := view.messageQueryKeyAt? }

/-- Full validation's inputs for one document: the staged preliminary, the document its authored reads
see (`computationInput`) carrying its full-validation occupancy, and the inputs its messages' structural
references read. All depend on the document alone, so a caller running many rules builds them once
(`ofPreliminary`): built per rule, and the document per row, they made full validation grow with the
model's size cubed, and so did the reference inputs a key-selected error placement derived per fired row
([performance programme](../../../docs/PLAN.md#performance-and-scalability)). -/
structure FullValidationInput (model : FlatModel) where
  preliminary : CheckedIndexPreliminary model
  document : CheckedDocument model
  /-- The reference inputs, derived on first use and shared by every rule of the document. -/
  references : Thunk (Except CheckedMessageCacheError MessageReferenceInputs)
  references_eq : references.get = preliminary.messageReferenceInputs
  /-- The selected index preliminaries `document`'s keyed reads use. -/
  selected : SelectedIndexPreliminaries document
  /-- The full-relevance partial view parallel rules read key-only rows through. -/
  fullView : FullScopePartialView preliminary.base := .of preliminary.base
  /-- The selected index preliminaries of the base document a parallel rule's ordinary leaves read keys
  through: derived per read, a keyed leaf cost a parallel rule its joined rows times the document. -/
  baseSelected : SelectedIndexPreliminaries preliminary.base := .of preliminary.base

/-- Full validation's inputs over a staged full preliminary. -/
def FullValidationInput.ofPreliminary (preliminary : CheckedIndexPreliminary model) :
    FullValidationInput model :=
  let document := preliminary.computationInput.withFullValidationOccupancy
  { preliminary, document
    references := Thunk.mk fun _ => preliminary.messageReferenceInputs
    references_eq := rfl
    selected := .of document }

/-- The query key a reference resolves, with the dynamic key field's own pointer. -/
private def MessageReferenceInputs.queryKey (inputs : MessageReferenceInputs)
    (key : CheckedSemanticIndexKey) (environment : Env) :
    Except ReferenceProjectionError (Option SemanticIndexKey × List MessagePointer) :=
  match key with
  | .literal token _ => pure (some token, [])
  | .field declaration => do
      let path ← (environment.pathForScope declaration.repeatableScope).mapError .binding
      let address : CellAddr := { field := declaration.id, path }
      pure (inputs.keyAt address, [MessagePointer.ofCellAddr address])

/-- Resolve the shared message-cache coordinate together with its parent and dynamic-key pointer.
Structural references and keyed row parameters use the same admitted association and host boundary. -/
@[no_expose] def MessageReferenceInputs.resolveIndex (inputs : MessageReferenceInputs)
    (group : RepeatableGroupDecl) (indexDeclaration : FlatFieldDecl)
    (key : CheckedSemanticIndexKey) (environment : Env) :
    Except ReferenceProjectionError (List Nat × MessageRepetitionCoordinate × List MessagePointer) := do
  let parent ← (environment.pathForScope indexDeclaration.repeatableScope.dropLast).mapError .binding
  let (key, keyPointers) ← inputs.queryKey key environment
  let coordinate ← inputs.prepared.get.lookup group.level parent key |>.mapError .hostOrder
  pure (parent, coordinate, keyPointers)

/-- A single instance is named when its stored index equals the query key and is otherwise
unresolved, the empty key included ([runtime open cells](../../../docs/sources/model-structure-and-declaration-probes.md#src-runtime-open-cells),
`ixroot-match`, `ixroot-other`). -/
@[no_expose] def MessageReferenceInputs.resolveSingleIndex (inputs : MessageReferenceInputs)
    (indexDeclaration : FlatFieldDecl) (key : CheckedSemanticIndexKey) (environment : Env) :
    Except ReferenceProjectionError (List Nat × Bool × List MessagePointer) := do
  let path ← (environment.pathForScope indexDeclaration.repeatableScope).mapError .binding
  let (key, keyPointers) ← inputs.queryKey key environment
  let stored := inputs.keyAt { field := indexDeclaration.id, path }
  pure (path, key.isSome && key != some (.text "") && key == stored, keyPointers)

/-- Index selection owns one coordinate. Below it, the first `boundCount` levels of a payload's
scope keep the firing row, as the rule's iteration binds them, and every deeper level is the
wildcard its star reopens: the selected bin at the firing slot's row, `Bins[2]/Slots[1]/Qty`, and
`Bins[2]/Slots[1]/Cells[0]/Q` below a star (spec/08 §4.3,
[below-key selection](../../../docs/sources/model-structure-and-declaration-probes.md#src-below-key-selection)). Dynamic
key scopes must be fully bound, even when cache lookup has no association. -/
private def selectedReferencePointers (group : SemanticIndexGroup)
    (indexDeclaration : FlatFieldDecl) (key : CheckedSemanticIndexKey)
    (payloads : List FlatFieldDecl) (boundCount : Nat) (environment : Env)
    (inputs : Option MessageReferenceInputs := none) :
    Except ReferenceProjectionError (List MessagePointer) := do
  let some inputs := inputs | throw .missingIndexContext
  let (selectedPrefix, unresolvedInstance, keyPointers) ← match group with
    | .repeatable repeatable => do
        let (parent, coordinate, keyPointers) ← inputs.resolveIndex repeatable indexDeclaration key environment
        pure (parent.map MessageRepetitionCoordinate.concrete ++ [coordinate], none, keyPointers)
    | .single path _ => do
        let (parent, named, keyPointers) ← inputs.resolveSingleIndex indexDeclaration key environment
        pure (parent.map MessageRepetitionCoordinate.concrete, if named then none else some path, keyPointers)
  let depth := indexDeclaration.repeatableScope.length
  let index := { field := indexDeclaration.id, coordinates := selectedPrefix, unresolvedInstance }
  let payloadPointers ← payloads.mapM fun declaration => do
    let lower := declaration.repeatableScope.drop depth
    let bound := lower.take (boundCount - depth)
    let rows ← (environment.pathForScope bound).mapError .binding
    pure { field := declaration.id, unresolvedInstance
           coordinates := selectedPrefix ++ rows.map .concrete ++
             List.replicate (lower.length - bound.length) .wildcard }
  pure (keyPointers ++ index :: payloadPointers)

@[no_expose] def CheckedSemanticIndexSource.referencePointers (source : CheckedSemanticIndexSource model)
    (environment : Env) (inputs : Option MessageReferenceInputs := none) :
    Except ReferenceProjectionError (List MessagePointer) :=
  selectedReferencePointers source.group source.indexDeclaration source.key
    [source.targetDeclaration] source.targetDeclaration.repeatableScope.length environment inputs

@[no_expose] def CheckedKeyedEntityExtent.referencePointers (source : CheckedKeyedEntityExtent model)
    (environment : Env) (inputs : Option MessageReferenceInputs := none)
    (payloads : List FlatFieldDecl := source.declarations) :
    Except ReferenceProjectionError (List MessagePointer) :=
  selectedReferencePointers source.selection.group source.selection.indexDeclaration
    source.selection.key payloads source.boundLevelCount environment inputs

private def selectedEntityPointers
    (source : Sum (CheckedSemanticIndexSource model) (CheckedKeyedEntityExtent model))
    (environment : Env) (inputs : Option MessageReferenceInputs) :
    Except ReferenceProjectionError (List MessagePointer) :=
  match source with
  | .inl source => source.referencePointers environment inputs
  | .inr source => source.referencePointers environment inputs

/-- A Number slot retains both its selected field and every authored filter dependency. -/
@[no_expose] def CheckedNumberEntityOperand.referencePointers (environment : Env)
    (operand : CheckedNumberEntityOperand model) (inputs : Option MessageReferenceInputs := none) :
    Except ReferenceProjectionError (List MessagePointer) := match operand with
  | .field source => (concreteFieldPointer source.declaration environment).map ([·])
  | .star source => (starFieldPointer source.source environment).map ([·])
  | .selected source => selectedEntityPointers source.source environment inputs
  | .starHaving source => do
      let selected ← starFieldPointer source.source.source environment
      pure (selected :: (← source.source.source.filterReferencePointers environment source.having))
  | .group slot => slot.source.referencePointers environment

/-- Every authored slot contributes, in authored order, whether or not a runtime scan would reach it. A slot contributes its field or group expansion, plus any selected index and dynamic key; flattening preserves every dependency. -/
def CheckedNumberEntitySource.referencePointers
    (source : CheckedNumberEntitySource model) (environment : Env)
    (inputs : Option MessageReferenceInputs := none) :
    Except ReferenceProjectionError (List MessagePointer) :=
  (·.flatten) <$>
    source.operands.mapM (fun operand => operand.referencePointers environment inputs)

/- The token source retains its exact checked filter and star, as the shared coordinate projection
   requires. -/
private def tokenFilterReferencePointers
    (source : CheckedTokenStarSource model) (environment : Env) :
    Except ReferenceProjectionError (List MessagePointer) :=
  match source.filter with
  | none => pure []
  | some having =>
      source.source.filterReferencePointers environment having.condition

/-- A token star retains its selected source whether or not a filter adds dependencies. -/
@[no_expose] def CheckedTokenStarSource.referencePointers (source : CheckedTokenStarSource model)
    (environment : Env) : Except ReferenceProjectionError (List MessagePointer) := do
  let selected ← starFieldPointer source.source environment
  pure (selected :: (← tokenFilterReferencePointers source environment))

/-- A projection-bearing token operand references its **declaring** field. The stored-versus-category choice is not part of a reference: `MessagePointer` has no projection slot, and the channel reports field instances.

    A filtered star adds the filter's field operands. Unmarked references at or below the reopened level keep the candidate wildcard, while `$` references use the captured firing environment and stay concrete. Repetition-only leaves contribute no field pointer.

    A group slot contributes its whole recursive expansion through the shared projection, which is why this is list-valued where a field-denoting slot contributes exactly one pointer. -/
@[no_expose] def CheckedTokenEntityOperand.referencePointers (environment : Env)
    (operand : CheckedTokenEntityOperand model) (inputs : Option MessageReferenceInputs := none) :
    Except ReferenceProjectionError (List MessagePointer) := match operand with
  | .selected source => selectedEntityPointers source.source environment inputs
  | .field source =>
      (concreteFieldPointer source.declaration environment).map ([·])
  | .star source => source.referencePointers environment
  | .group slot => slot.source.referencePointers environment

def CheckedTokenValueCountSource.referencePointers
    (checked : CheckedTokenValueCountSource model) (environment : Env)
    (inputs : Option MessageReferenceInputs := none) :
    Except ReferenceProjectionError (List MessagePointer) :=
  (·.flatten) <$> checked.source.operands.mapM
    (fun operand => operand.referencePointers environment inputs)

/-- A firing `RepetitionNotUnique` leaf refers to every key at every row of its duplicate cluster;
a leaf that did not fire refers to nothing, even when a sibling branch fires the message
([spec/07](../../../spec/07-repetition-and-iteration.md); `missing-child` row of the
validation-iteration-domain capture). `counts` selects the firings whose keys count. -/
def CheckedRepetitionNotUniqueSource.firingPointers (source : CheckedRepetitionNotUniqueSource model)
    (environment : Env) (inputs : Option MessageReferenceInputs) (counts : Polarity → Bool) :
    Except ReferenceProjectionError (List MessagePointer) :=
  match inputs.bind (·.repetitionAt) with
  | none => .error .unclassifiedLeaf
  | some resultAt => match resultAt environment with
    | some { verdict := .fired polarity, cluster, .. } =>
        if counts polarity then
          (·.flatten) <$> cluster.mapM fun row =>
            (source.firstKey :: source.restKeys).mapM (concreteFieldPointer ·.source.declaration row)
        else pure []
    | _ => pure []

/-- Temporal predicates and counts share the certified slot's references. A filtered star adds its
filter reads as every other carrier does (`filtered-star-references-2026-10-13`, rows `UQD` and
`DVDLT`). -/
@[no_expose] def CheckedTemporalUniquenessOperand.referencePointers (environment : Env)
    (operand : CheckedTemporalUniquenessOperand model) (inputs : Option MessageReferenceInputs := none) :
    Except ReferenceProjectionError (List MessagePointer) := match operand with
  | .selected source _ => selectedEntityPointers source.source environment inputs
  | .field source => (concreteFieldPointer source.declaration environment).map ([·])
  | .star path _ none => (starFieldPointer path environment).map ([·])
  | .star path _ (some filter) => do
      pure ((← starFieldPointer path environment) :: (← path.filterReferencePointers environment filter))
  | .group source => source.source.referencePointers environment

@[no_expose] def CheckedTemporalDistinctCountOperand.referencePointers (environment : Env)
    (operand : CheckedTemporalDistinctCountOperand model) (inputs : Option MessageReferenceInputs := none) :
    Except ReferenceProjectionError (List MessagePointer) := match operand with
  | .selected source _ => selectedEntityPointers source.source environment inputs
  | .slot source => source.referencePointers environment inputs
  | .group source => source.source.referencePointers environment

/-- The Boolean/Confirm companion retains its source and filter through the same coordinate
projection. Its fixed canonical-token projection is invisible here for the same reason the token projection is. -/
@[no_expose] def CheckedBooleanValueCountOperand.referencePointers (environment : Env)
    (operand : CheckedBooleanValueCountOperand model expected) (inputs : Option MessageReferenceInputs := none) :
    Except ReferenceProjectionError (List MessagePointer) := match operand with
  | .selected source => selectedEntityPointers source.source environment inputs
  | .field source =>
      (concreteFieldPointer source.declaration environment).map ([·])
  | .star source => do
      let selected ← starFieldPointer source.source environment
      let filters ← source.filter.toList.mapM fun having =>
        source.source.filterReferencePointers environment having.condition
      pure (selected :: filters.flatten)
  | .group source => source.source.referencePointers environment

def CheckedBooleanValueCountSource.referencePointers
    (checked : CheckedBooleanValueCountSource model) (environment : Env)
    (inputs : Option MessageReferenceInputs := none) :
    Except ReferenceProjectionError (List MessagePointer) :=
  (·.flatten) <$> checked.operands.mapM
    (fun operand => operand.referencePointers environment inputs)

/-- Each selected product operand keeps its own key and cache coordinate; an unkeyed product retains both shared-path stars. -/
def CheckedNumericProductAggregate.referencePointers
    (checked : CheckedNumericProductAggregate model) (environment : Env)
    (inputs : Option MessageReferenceInputs := none) :
    Except ReferenceProjectionError (List MessagePointer) := do
  match checked with
  | .selected source => pure ((← source.left.source.referencePointers environment inputs) ++
      (← source.right.source.referencePointers environment inputs))
  | .mixed source =>
      let (left, right) := source.ordered (source.keyed.source.referencePointers environment inputs)
        ((starFieldPointer source.current.source environment).map ([·]))
      pure ((← left) ++ (← right))
  | .row checked => pure [← starFieldPointer checked.left.source environment,
      ← starFieldPointer checked.right.source environment]

/-- Field-fill lists retain operand shape: expanded descendants and starred fields need the
existing wildcard projection, not the direct-field sieve. Filters retain their own dependencies. -/
def CheckedFieldFillList.referencePointers (source : CheckedFieldFillList model)
    (environment : Env) (inputs : Option MessageReferenceInputs := none) :
    Except ReferenceProjectionError (List MessagePointer) :=
  (·.flatten) <$> source.operands.mapM fun
    | .indexed source => source.referencePointers environment inputs
    | .keyed source => source.referencePointers environment inputs
    | .field declaration => (concreteFieldPointer declaration environment).map ([·])
    | .star star => do
        let selected ← starFieldPointer star.source environment
        let filters ← star.filter.toList.mapM fun having =>
          star.source.filterReferencePointers environment having.condition
        pure (selected :: filters.flatten)
    | .group group => group.source.referencePointers environment

private def resolvedFieldPointers {model : FlatModel} (field : FieldId) (environment : Env) :
    Except ReferenceProjectionError (List MessagePointer) := do
  let declaration ← (model.lookupUniqueId field).mapError (fun _ => .unclassifiedOperand)
  pure [← concreteFieldPointer declaration environment]

private def entityOperandPointers (environment : Env) (inputs : Option MessageReferenceInputs) :
    ResolvedFieldEntityOperand model → Except ReferenceProjectionError (List MessagePointer)
    | .field declaration _ => (concreteFieldPointer declaration environment).map ([·])
    | .indexed source _ => source.referencePointers environment inputs
    | .keyed source _ => source.referencePointers environment inputs
    | .star source _ => (starFieldPointer source environment).map ([·])
    | .starHaving .. => throw .filteredStarOperand
    | .group reference => fixedGroupPointers model reference environment
    | .starredGroup source => starredGroupPointers model source.group.path source.path.firstStar environment
    | .starredGroupPresence source => starredGroupPointers model source.groupPath source.path.firstStar environment

private def entityShapePointers (shape : CheckedFieldEntityShape model)
    (environment : Env) (inputs : Option MessageReferenceInputs) :
    Except ReferenceProjectionError (List MessagePointer) :=
  (·.flatten) <$> shape.operands.mapM (entityOperandPointers environment inputs)

/-- Overlap retains the checked filter beside its exact star; rebuilding it from the authored shape
would lose the caller binding settled by the Having caller capture. -/
private def overlapOperandPointers (operand : CheckedSingularDateRangesOverlapOperand model)
    (environment : Env) (inputs : Option MessageReferenceInputs) :
    Except ReferenceProjectionError (List MessagePointer) :=
  match operand with
  | .canonical (.field source) => (concreteFieldPointer source.declaration environment).map ([·])
  | .fragmentField source => (concreteFieldPointer source.declaration environment).map ([·])
  | .canonical (.indexed selection _) | .indexedFragment selection _ => selection.referencePointers environment inputs
  | .canonical (.keyed selection _) => selection.referencePointers environment inputs
  | .canonical (.star path _ filter) => do
      let selected ← starFieldPointer path environment
      let filters ← filter.toList.mapM (path.filterReferencePointers environment)
      pure (selected :: filters.flatten)

/-- A certified filtered star projects its selected pointer and every filter read, as the Number and
token carriers do. A filtered star admitted without a certified filter has no checked reads to
project and stays refused. -/
private def temporalEntityPointers (source : CheckedTemporalExtremumOperands model)
    (environment : Env) (inputs : Option MessageReferenceInputs) :
    Except ReferenceProjectionError (List MessagePointer) :=
  (·.flatten) <$> (source.shape.operands.zip source.filters).mapM fun
    | (.starHaving star _ _, some filter) => do
        pure ((← starFieldPointer star environment) :: (← star.filterReferencePointers environment filter))
    | (.starHaving .., none) => .error .filteredStarOperand
    | (operand, _) => entityOperandPointers environment inputs operand

/-- A filtered amount projects as its ordered atom does (`filteredAmountPointers_ofFiltered`); the
temporal traversal reaches it before that projection is defined. -/
def CheckedFilteredShiftAmount.referencePointers (source : CheckedFilteredShiftAmount model)
    (environment : Env) (inputs : Option MessageReferenceInputs) :
    Except ReferenceProjectionError (List MessagePointer) :=
  match source with
  | .firstFilled source | .valueCount _ source | .aggregate _ source => source.referencePointers environment inputs
  | .tokenValueCount source => source.referencePointers environment inputs
  | .tokenDistinctCount source =>
      (·.flatten) <$> source.operands.mapM (fun operand => operand.referencePointers environment inputs)
  | .temporalDistinctCount run =>
      (·.flatten) <$> run.source.operands.mapM (fun operand => operand.referencePointers environment inputs)
  | .booleanValueCount source => source.referencePointers environment inputs
  | .filledFieldCount source => source.referencePointers environment inputs
  | .sumOfTerms source => do
      pure ((← source.termReferencePointers environment) ++ (← source.filterReferencePointers environment))

/-- A shift amount walking an extent reopens its members below the extent's bound levels, as the
retained Kernel references of starred and group amounts report them
(`docs/sources/temporal-runtime-fold-probes.md#src-expanded-shift-amounts`); a bound amount projects
its fields exactly. -/
private def shiftAmountPointers (environment : Env) (atom : HavingNumericAtomOf (ScalarTemporalExpression model)) :
    List (Except ReferenceProjectionError (List MessagePointer)) :=
  if numericAtomExpands atom then
    (atom.presenceSlotsWith (fun _ _ => [])).map fun slot => slot.references.mapM fun ref => do
      let declaration ← (model.lookupUniqueId ref.field).mapError fun _ => .unclassifiedOperand
      match slot with
      | .direct _ => concreteFieldPointer declaration environment
      | .extent extent _ => extentMemberPointer declaration extent.boundCount environment
  else (atom.fieldOriginsWith (fun _ => [])).map fun (_, field) => resolvedFieldPointers (model := model) field environment

private def temporalExpressionPointers (source : ScalarTemporalExpression model)
    (environment : Env) (inputs : Option MessageReferenceInputs) :
    Except ReferenceProjectionError (List MessagePointer) :=
  (·.flatten) <$> (source.dependenciesWith
    (fun field => [resolvedFieldPointers (model := model) field environment])
    (fun source => [temporalEntityPointers source environment inputs])
    (fun source => [source.referencePointers environment inputs])
    (shiftAmountPointers environment)
    (fun source => [source.referencePointers environment inputs])).mapM id

private def firstFilledComparisonPointers (operand : CheckedFirstFilledComparisonOperand model)
    (environment : Env) (inputs : Option MessageReferenceInputs) :
    Except ReferenceProjectionError (List MessagePointer) :=
  match operand with
  | .firstFilled source => source.source.referencePointers environment inputs
  | .field declaration _ => (concreteFieldPointer declaration environment).map ([·])
  | .indexed source _ => source.referencePointers environment inputs
  | .boolean _ => pure []
  | .temporal source => temporalExpressionPointers source.core environment inputs
  | .extremum _ members _ => (·.flatten) <$> members.mapM (·.elim (·.source.referencePointers environment inputs)
      (temporalExpressionPointers ·.core environment inputs))

private def tokenComparisonPointers (operand : CheckedTokenComparisonOperand model)
    (environment : Env) (inputs : Option MessageReferenceInputs) :
    Except ReferenceProjectionError (List MessagePointer) :=
  match operand with
  | .literal _ => pure []
  | .field source => (concreteFieldPointer source.declaration environment).map ([·])
  | .firstFilled source _ | .indexed source => (·.flatten) <$> source.operands.mapM
      (fun operand => operand.referencePointers environment inputs)

/-- The complete ordered atom family. Every constructor is classified, so the only refusals reaching a caller from here are an unsupported sieve shape and a filtered star; there is no catch-all, and a new atom must state its own projection.

    Number entity lists share one operand projection; each token-family source keeps its own, because their operand types are distinct and their filter is an optional field rather than a constructor. The fixed group count traverses each retained group explicitly, preserving a concrete bound ancestor and wildcarding deeper reopened levels. Other ordinary scalar atoms are sieved on the same terms as the scalar leaf. Under addressed admission a delegated declaration may be repeatable but is bound by the rule's own iteration scope, so it projects concretely; nothing else in the delegated arm reopens a level. -/
@[no_expose] def OrderedNumericValidationAtom.referencePointers (environment : Env)
    (atom : OrderedNumericValidationAtom model) (inputs : Option MessageReferenceInputs := none) :
    Except ReferenceProjectionError (List MessagePointer) := match atom with
  | .indexed source => source.toCheckedSemanticIndexSource.referencePointers environment inputs
  | .indexedString source => source.selection.referencePointers environment inputs
  | .temporalExpression source => do
      match source.core with
      | .temporal operation =>
          let pointers ← operation.sources.mapM fun expression => temporalExpressionPointers expression.core environment inputs
          pure pointers.flatten
      | .storedProjection atom =>
          (·.flatten) <$> (atom.dependenciesWith
            (fun field => [resolvedFieldPointers (model := model) field environment])
            (fun source => [temporalEntityPointers source environment inputs])
            (fun source => [source.referencePointers environment inputs])
            (shiftAmountPointers environment)
            (fun source => [source.referencePointers environment inputs])).mapM id
  | .ordinary (.filledGroupCount groups) =>
      (·.flatten) <$> groups.mapM fun reference =>
        fixedGroupPointers model reference environment
  | .ordinary source =>
      sievedFieldPointers model
        (fun declaration => source.referencesField model declaration.id)
        environment
  | .firstFilled source | .valueCount _ source | .aggregate _ source =>
      source.referencePointers environment inputs
  | .tokenValueCount source => source.referencePointers environment inputs
  -- Filtered token stars are measured for the distinct count too (`filtered-star-references-2026-10-13`).
  | .tokenDistinctCount source =>
      (·.flatten) <$> source.operands.mapM (fun operand => operand.referencePointers environment inputs)
  | .temporalDistinctCount run =>
      (·.flatten) <$> run.source.operands.mapM (fun operand => operand.referencePointers environment inputs)
  | .booleanValueCount source => source.referencePointers environment inputs
  | .sumOfProducts source => source.referencePointers environment inputs
  | .sumOfTerms source => do
      pure ((← source.termReferencePointers environment) ++ (← source.filterReferencePointers environment))
  | .filledFieldCount source => source.referencePointers environment inputs
  | .filledGroupCountMixed operands =>
      (·.flatten) <$> operands.mapM fun operand =>
        let source : CheckedEntityGroupSource model := match operand with
          | .fixed reference => .fixed reference
          | .starred source => .starred source
          | .starredPresence source => .starredPresence source
        source.referencePointers environment

theorem filteredAmountPointers_ofFiltered (source : CheckedFilteredShiftAmount model) (environment : Env)
    (inputs : Option MessageReferenceInputs) :
    (OrderedNumericValidationAtom.ofFiltered source).referencePointers environment inputs =
      source.referencePointers environment inputs := by
  cases source <;> rfl

/-- Traverse one authored operand expression left to right. Literals reference nothing; a failing atom fails the whole projection. -/
private def expressionPointers (environment : Env) (inputs : Option MessageReferenceInputs) :
    AuthoredNumericExpr (OrderedNumericValidationAtom model) →
      Except ReferenceProjectionError (List MessagePointer)
  | .atom atom => atom.referencePointers environment inputs
  | .literal _ => pure []
  | .group body | .abs body | .extremumCall _ body | .round _ _ body =>
      expressionPointers environment inputs body
  | .binary _ left right | .power left right | .extremum _ left right => do
      pure ((← expressionPointers environment inputs left) ++
        (← expressionPointers environment inputs right))

/-- Both group operand forms expand to descendant fields and neither yields a group pointer; they differ only in coordinates, which is exactly the starred-versus-unstarred split. -/
def ResolvedGroupListOperand.referencePointers (environment : Env)
    (operand : ResolvedGroupListOperand model) (inputs : Option MessageReferenceInputs := none) :
    Except ReferenceProjectionError (List MessagePointer) := match operand with
  | .indexed source => source.referencePointers environment inputs
  | .keyed source => source.referencePointers environment inputs
  | .field declaration =>
      (concreteFieldPointer declaration environment).map ([·])
  | .starredGroup source =>
      starredGroupPointers model source.group.path source.path.firstStar environment
  | .starredGroupPresence source =>
      starredGroupPointers model source.groupPath source.path.firstStar environment
  | .group reference => fixedGroupPointers model reference environment

/-- Two membership strategies, chosen by whether a family can carry a starred operand.

    A family that can must be traversed explicitly, so that each operand reaches the coordinate rule that fits it. A family that cannot is sieved instead, on the terms [`sievedFieldPointers`](A12Kernel.sievedFieldPointers) states. Both sieved families qualify structurally: the flat fragment's leaves and the scalar numeric fragment's atoms each hold resolved single-field declarations, fixed Number field lists, or scalar fixed group references, and each family's `referencesField` covers every constructor with no catch-all. The addressed ordered fixed-group count above traverses its operands explicitly because its bound ancestor is concrete while a deeper repeatable descendant remains wildcarded.

    The scalar numeric predicate reports the whole counted subtree for a fixed group count. A missing binding refuses the whole projection rather than returning a partial reference set.

    A consequence is that the two strategies retain different orders — authored for traversal, declaration for sieving. That is admissible only because the result carries no ordering claim at all. -/
@[no_expose] def ValidationConditionLeaf.referencePointers (environment : Env)
    (leaf : ValidationConditionLeaf model) (inputs : Option MessageReferenceInputs := none) :
    Except ReferenceProjectionError (List MessagePointer) := match leaf with
  | .orderedNumeric _ comparison => do
      pure ((← expressionPointers environment inputs comparison.left) ++
        (← expressionPointers environment inputs comparison.right))
  | .groupList operator operands =>
      (·.flatten) <$>
        operands.mapM (fun operand => match operator, operand with
          | .allGroupsFilled, .group reference | .atLeastOneGroupFilled, .group reference =>
              if reference.path.length == 1 then pure []
              else operand.referencePointers environment inputs
          | _, _ => operand.referencePointers environment inputs)
  | .keyedGroupPresence operator source =>
      -- A filled root group contributes none of its fields, keyed as unkeyed, while the selection's key
      -- and index pointers remain (single-instance key `LG2`).
      let rootFilled := operator == .filled && match source.target with
        | .group path => path.length == 1
        | _ => false
      source.referencePointers environment inputs (if rootFilled then [] else source.declarations)
  | .indexedFieldPresence _ source => source.referencePointers environment inputs
  | .repeatableFieldPresence _ declaration =>
      (concreteFieldPointer declaration environment).map ([·])
  | .stringExpression comparison => do
      let pointers ← (comparison.left.core.fields ++ comparison.right.core.fields).mapM fun
        | .inl field => resolvedFieldPointers (model := model) field environment
        | .inr source => source.referencePointers environment inputs
      pure pointers.flatten
  | .scalarTemporal comparison => do
      pure ((← temporalExpressionPointers comparison.left.core environment inputs) ++
        (← temporalExpressionPointers comparison.right.core environment inputs))
  | .firstFilledComparison comparison => do
      pure ((← firstFilledComparisonPointers comparison.left environment inputs) ++
        (← firstFilledComparisonPointers comparison.right environment inputs))
  | .tokenComparison comparison => do
      pure ((← tokenComparisonPointers comparison.left environment inputs) ++
        (← tokenComparisonPointers comparison.right environment inputs))
  | .flat condition =>
      sievedFieldPointers model
        (fun declaration => condition.referencesField declaration.id) environment
  | .numeric _ comparison =>
      sievedFieldPointers model
        (fun declaration => comparison.referencesField model declaration.id)
        environment
  | .groupPresence _ reference =>
      -- A root group names none of its fields under either polarity (peer KF522; the negation on a
      -- root and a field target in the [root-target checkpoint](../../../docs/sources/key-join-and-parallel-probes.md#src-root-error-target)).
      if reference.path.length == 1 then pure []
      else fixedGroupPointers model reference environment
  | .guardedRootCurrentRepetition guard _ _ =>
      (concreteFieldPointer guard environment).map ([·])
  | .guardedRepeatableCurrentRepetition guard _ _ =>
      (concreteFieldPointer guard environment).map ([·])
  | .iteratedDateRange (.overlap source) =>
      (·.flatten) <$> source.operands.mapM (overlapOperandPointers · environment inputs)
  | .iteratedDateRange (.pluralOverlap source) => do
      let scalar ← match source.scalarSelection? with
        | some selection => selection.referencePointers environment inputs
        | none => (concreteFieldPointer source.scalar.declaration environment).map ([·])
      let operands ← source.operands.mapM fun
        | .field source => overlapOperandPointers source environment inputs
        | .group source => source.source.referencePointers environment
        | .keyed source _ _ => source.referencePointers environment inputs
      pure (scalar ++ operands.flatten)
  | .iteratedDateRange condition =>
      match condition.overlapShape? with
      | some shape => do
          -- The yearless overlaps keep each certified filter on their own operand, not the shape.
          let filtered : List (CheckedStarFieldPath model × CorrelatedHaving) :=
            (match condition with
              | .yearlessOverlap source => source.operands
              | .yearlessPluralOverlap source => source.operands
              | _ => []).filterMap fun (operand : CheckedYearlessDateRangeOverlapOperand model) =>
                match operand with
                | .star path _ (some filter) => some (path, filter)
                | _ => none
          if filtered.length != condition.filters.length then throw .filteredStarOperand
          let selected ← shape.operands.mapM fun
            | .starHaving star _ _ => (starFieldPointer star environment).map ([·])
            | operand => entityOperandPointers environment inputs operand
          let filters ← filtered.mapM fun (star, filter) => star.filterReferencePointers environment filter
          pure (selected.flatten ++ filters.flatten)
      | none => do
          let direct ← condition.operandDeclarations.mapM fun declaration => concreteFieldPointer declaration environment
          let selected ← condition.constructionEndpoints.filterMap (fun endpoint => endpoint.selection?.map (·.val)) |>.mapM fun selection =>
            selection.referencePointers environment inputs
          pure (direct ++ selected.flatten)
  | .constructedDateValidity _ source =>
      temporalExpressionPointers source.scalarCore environment inputs
  | .indexedCustomFieldValidity source => source.source.selection.referencePointers environment inputs
  | .indexedStringPattern source => source.selection.referencePointers environment inputs
  | .customCondition _ => pure []
  | .customFieldValidity leaf =>
      (concreteFieldPointer leaf.operand.declaration environment).map ([·])
  | .stringPattern leaf =>
      match model.lookupUniqueId leaf.condition.field.id with
      | .ok declaration => (concreteFieldPointer declaration environment).map ([·])
      | .error _ => .error .unclassifiedLeaf
  | .valuesNotUnique source =>
      match source with
      | .number source => source.referencePointers environment inputs
      | .token source => (·.flatten) <$> source.source.operands.mapM
          (fun operand => operand.referencePointers environment inputs)
      | .temporal source => (·.flatten) <$> source.operands.mapM
          (fun operand => operand.referencePointers environment inputs)
  | .valueList source =>
      match source with
      | .number source => do
          pure ((← source.fields.referencePointers environment inputs) ++
            (← source.values.referencePointers environment inputs))
      | .token source =>
          (·.flatten) <$> (source.fields.operands ++ source.values.operands).mapM
            (fun operand => operand.referencePointers environment inputs)
      | .literals source =>
          (·.flatten) <$> source.fields.operands.mapM
            (fun operand => operand.referencePointers environment inputs)
  | .fieldFill _ source => source.referencePointers environment inputs
  | .repetitionNotUnique source => source.firingPointers environment inputs (fun _ => true)

private def treePointers (environment : Env) (inputs : Option MessageReferenceInputs) :
    ValidationCondition model →
      Except ReferenceProjectionError (List MessagePointer)
  | .leaf value => value.referencePointers environment inputs
  | .and left right | .or left right => do
      pure ((← treePointers environment inputs left) ++
        (← treePointers environment inputs right))

/-- The rule's structural reference set at one firing environment. Both connectives contribute every branch, because a reference exists by being authored rather than by being decisive.

    Duplicates are removed once. The retained order is authored traversal order and is **not** a kernel claim: the engine's own collection is a hash set whose iteration order is incidental, so a consumer may compare membership but never position. -/
@[no_expose] def ValidationCondition.referencePointers (condition : ValidationCondition model)
    (environment : Env) (inputs : Option MessageReferenceInputs := none) :
    Except ReferenceProjectionError (List MessagePointer) :=
  (treePointers environment inputs condition).map List.eraseDups

end A12Kernel
