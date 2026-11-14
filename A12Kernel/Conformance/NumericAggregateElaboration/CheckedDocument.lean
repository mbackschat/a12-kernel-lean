module

public import A12Kernel.Conformance.NumericAggregateElaboration.Support
public meta import A12Kernel.Conformance.NumericAggregateElaboration.Support

@[expose] public section

/-! # Checked-document numeric entity aggregate locks and shared checked fixtures -/

namespace A12Kernel.Conformance.NumericAggregateElaboration.CheckedDocument

open A12Kernel
open A12Kernel.Conformance.NumericAggregateElaboration.Support

def aggregateHaving : SurfaceCorrelatedHaving :=
  .compareNumbers .equal
    { origin := .inner, field := absolute ["Form", "Rows"] "Amount" }
    { origin := .inner, field := absolute ["Form", "Rows"] "Amount" }

def computationAggregateHaving : SurfaceCorrelatedHaving :=
  .compareNumbers .equal
    { origin := .inner, field := absolute ["Form", "Rows"] "FilterLeft" }
    { origin := .inner, field := absolute ["Form", "Rows"] "FilterRight" }

def aggregateSource (first : SurfaceNumberEntityOperand)
    (rest : List SurfaceNumberEntityOperand) : SurfaceNumberEntitySource :=
  { first, rest }

def aggregateDocument (rows : List RowIndex) : Document :=
  { instantiatedRows := rows.map fun row => { group := 10, path := [row] }
    rawCells := fun _ => none }

def aggregateStarRead (a b c : RawCell)
    (environment : Env) (field : FieldId) : RawCell :=
  if field != repeated.id then .empty
  else match environment with
    | [(10, 1)] => a
    | [(10, 2)] => b
    | [(10, 3)] => c
    | _ => .empty

def aggregateFilterRead (a b c : RawCell)
    (environment : Env) (field : FieldId) : CheckedCell :=
  repeated.checkRaw (aggregateStarRead a b c environment field)

def aggregateComputationFilterRead
    (left right : RowIndex → RawCell)
    (environment : Env) (field : FieldId) : CheckedCell :=
  let row := match environment with
    | [(10, current)] => current
    | _ => 0
  if field == filterLeft.id then filterLeft.checkRaw (left row)
  else if field == filterRight.id then filterRight.checkRaw (right row)
  else malformedCheckedCell

def aggregateComputationTargetRead (a b c : RawCell)
    (environment : Env) (field : FieldId) : CheckedCell :=
  repeated.checkRaw (aggregateStarRead a b c environment field)

def checkedAggregateErrorOf (authored : SurfaceNumberEntitySource) :
    Option NumberEntityElabError :=
  match elaborateNumberEntitySource model ["Form"] authored with
  | .ok _ => none
  | .error error => some error

def checkedAggregateOf (op : NumericAggregateOp)
    (authored : SurfaceNumberEntitySource) (rows : List RowIndex)
    (a b c : RawCell) (direct : RawFlatContext) : Option NumericOperand :=
  match elaborateNumberEntitySource model ["Form"] authored with
  | .error _ => none
  | .ok checked =>
      match checked.evaluateAggregate op (aggregateDocument rows) [] direct
          (aggregateFilterRead a b c) (aggregateStarRead a b c) with
      | .ok result => some result
      | .error _ => none

def checkedValueCountOf (expected : Rat)
    (authored : SurfaceNumberEntitySource) (rows : List RowIndex)
    (a b c : RawCell) (direct : RawFlatContext) : Option NumericOperand :=
  match elaborateNumberEntitySource model ["Form"] authored with
  | .error _ => none
  | .ok checked =>
      match checked.evaluateValueCountValidationIn expected
          (aggregateDocument rows) [] (model.checkContext direct)
          (aggregateFilterRead a b c) with
      | .ok result => some result
      | .error _ => none

def aggregateWorld : World :=
  { now := { epochMillis := 0 } }

def checkedAggregateData : DocumentData :=
  { instantiatedRows := [1, 2, 3].map fun row =>
      { group := 10, path := [row] }
    cells := [
      { address := { field := unsignedA.id, path := [] }
        stored := "1", raw := .parsed (.num 1) },
      { address := { field := repeated.id, path := [1] }
        stored := "2", raw := .parsed (.num 2) },
      { address := { field := repeated.id, path := [2] }
        stored := "3", raw := .parsed (.num 3) },
      { address := { field := repeated.id, path := [3] }
        stored := "4", raw := .parsed (.num 4) }] }

inductive CheckedDocumentAggregateSnapshot where
  | result (operand : NumericOperand)
  | error (cause : CheckedAddressingError)
  deriving Repr, DecidableEq

def checkedDocumentAggregateSnapshot (computation : Bool) :
    Option CheckedDocumentAggregateSnapshot := do
  let prepared ←
    (prepareFlatStringContext aggregateWorld builtinStringPatternCompiler
      model).toOption
  let document ← (checkDocument prepared "en_US" checkedAggregateData).toOption
  let source ← (elaborateNumberEntitySource model ["Form"]
    (aggregateSource (.field (bare "UnsignedA")) [.star aggregateStar])).toOption
  pure (match if computation then
      source.evaluateCheckedDocumentComputationAggregate .sum document []
    else
      source.evaluateCheckedDocumentValidationAggregate .sum document [] with
    | .ok operand => .result operand
    | .error cause => .error cause)

def checkedDocumentAggregateStructuralSnapshot
    (computation directFailure : Bool) :
    Option CheckedDocumentAggregateSnapshot := do
  let prepared ←
    (prepareFlatStringContext aggregateWorld builtinStringPatternCompiler
      productModel).toOption
  let data : DocumentData := {
    instantiatedRows := []
    cells := if directFailure then [{
      address := { field := unsignedA.id, path := [] }
      stored := "-1", raw := .rejected .declaredConstraint
    }] else []
  }
  let document ← (checkDocument prepared "en_US" data).toOption
  let source ← (elaborateNumberEntitySource productModel ["Form"]
    (aggregateSource (.field (bare "UnsignedA"))
      [.star (nestedProductStar false)])).toOption
  pure (match if computation then
      source.evaluateCheckedDocumentComputationAggregate .sum document []
    else
      source.evaluateCheckedDocumentValidationAggregate .sum document [] with
    | .ok operand => .result operand
    | .error cause => .error cause)

inductive CheckedDocumentPartialSnapshot where
  | result (result : PartialValidationNumberAggregateResult)
  | error (cause : CheckedAddressingError)
  deriving Repr, DecidableEq

def checkedDocumentPartialStructuralSnapshot
    (directFailure : Bool) :
    Option CheckedDocumentPartialSnapshot := do
  let prepared ←
    (prepareFlatStringContext aggregateWorld builtinStringPatternCompiler
      productModel).toOption
  let data : DocumentData := {
    instantiatedRows := []
    cells := if directFailure then [{
      address := { field := unsignedA.id, path := [] }
      stored := "-1", raw := .rejected .declaredConstraint
    }] else []
  }
  let document ← (checkDocument prepared "en_US" data).toOption
  let source ← (elaborateNumberEntitySource productModel ["Form"]
    (aggregateSource (.field (bare "UnsignedA"))
      [.star (nestedProductStar false)])).toOption
  pure (match source.evaluateCheckedDocumentPartialAggregate
      .sum document [] .full with
    | .ok result => .result result
    | .error cause => .error cause)

def partialViewSilentAggregateSnapshot :
    Option PartialValidationNumberAggregateViewResult := do
  let prepared ←
    (prepareFlatStringContext aggregateWorld builtinStringPatternCompiler
      model).toOption
  let document ←
    (checkDocument prepared "en_US" checkedAggregateData).toOption
  let source ← (elaborateNumberEntitySource model ["Form"]
    (aggregateSource (.field (bare "UnsignedA"))
      [.star aggregateStar])).toOption
  (source.evaluatePartialViewAggregate
    .sum document [] .full (fun _ _ => pure none)).toOption

def partialViewFilledAggregateSnapshot :
    Option PartialValidationNumberAggregateViewResult := do
  let prepared ←
    (prepareFlatStringContext aggregateWorld builtinStringPatternCompiler
      model).toOption
  let document ←
    (checkDocument prepared "en_US" checkedAggregateData).toOption
  let source ← (elaborateNumberEntitySource model ["Form"]
    (aggregateSource (.field (bare "UnsignedA"))
      [.star aggregateStar])).toOption
  (source.evaluatePartialViewAggregate .sum document [] .full
    (fun environment field =>
      (document.validationAddressedCell environment field).map fun addressed =>
        some addressed.cell)).toOption

def partialViewStarNonRelevantSnapshot :
    Option PartialValidationNumberAggregateViewResult := do
  let prepared ←
    (prepareFlatStringContext aggregateWorld builtinStringPatternCompiler
      model).toOption
  let document ←
    (checkDocument prepared "en_US" checkedAggregateData).toOption
  let source ← (elaborateNumberEntitySource model ["Form"]
    (aggregateSource (.star aggregateStar) [])).toOption
  (source.evaluatePartialViewAggregate .sum document [] (.partialSet [])
    (fun environment field =>
      .error (.partialUnavailable environment field))).toOption

def checkedDocumentFilteredAggregateSnapshot
    (computation : Bool) : Option CheckedDocumentAggregateSnapshot := do
  let prepared ←
    (prepareFlatStringContext aggregateWorld builtinStringPatternCompiler
      model).toOption
  let document ← (checkDocument prepared "en_US" checkedAggregateData).toOption
  let source ← (elaborateNumberEntitySource model ["Form"]
    (aggregateSource
      (.starHaving aggregateStar computationAggregateHaving) [])).toOption
  pure (match if computation then
      source.evaluateCheckedDocumentComputationAggregate .sum document []
    else
      source.evaluateCheckedDocumentValidationAggregate .sum document [] with
    | .ok operand => .result operand
    | .error cause => .error cause)

def checkedDocumentValueCountSnapshot
    (computation filtered : Bool) :
    Option CheckedDocumentAggregateSnapshot := do
  let prepared ←
    (prepareFlatStringContext aggregateWorld builtinStringPatternCompiler
      model).toOption
  let document ← (checkDocument prepared "en_US" checkedAggregateData).toOption
  let authored :=
    if filtered then
      aggregateSource
        (.starHaving aggregateStar computationAggregateHaving) []
    else
      aggregateSource (.field (bare "UnsignedA")) [.star aggregateStar]
  let source ← (elaborateNumberEntitySource model ["Form"] authored).toOption
  pure (match if computation then
      source.evaluateCheckedDocumentValueCountComputation 2 document []
    else
      source.evaluateCheckedDocumentValueCountValidation 2 document [] with
    | .ok operand => .result operand
    | .error cause => .error cause)

def aggregateCapacityHaving : SurfaceCorrelatedHaving :=
  let group : SurfaceGroupReference := .path {
    base := .absolute
    groups := ["Form", "Rows"] }
  .compareRepetitions .equal
    { origin := .inner, group }
    { origin := .inner, group }

def checkedFilteredCapacityFixture (values : List Nat) :
    Option (CheckedNumberEntitySource model × CheckedDocument model) := do
  let prepared ←
    (prepareFlatStringContext aggregateWorld builtinStringPatternCompiler
      model).toOption
  let source ← (elaborateNumberEntitySource model ["Form"]
    (aggregateSource
      (.starHaving aggregateStar aggregateCapacityHaving) [])).toOption
  let rows := values.mapIdx fun index _ =>
    { group := 10, path := [index + 1] }
  let cells := values.mapIdx fun index value => {
    address := { field := repeated.id, path := [index + 1] }
    stored := toString value
    raw := .parsed (.num value) }
  let document ←
    (checkDocument prepared "en_US" { instantiatedRows := rows, cells }).toOption
  pure (source, document)

def checkedFilteredCapacityAggregateSnapshot
    (op : NumericAggregateOp) (values : List Nat) : Option NumericOperand := do
  let (source, document) ← checkedFilteredCapacityFixture values
  (source.evaluateCheckedDocumentValidationAggregate op document []).toOption

def checkedFilteredCapacityCompleteAvailability
    (values : List Nat) : Option Bool := do
  let (source, document) ← checkedFilteredCapacityFixture values
  let resolved ←
    (source.first.resolveCheckedValidationOperand document []).toOption
  pure (match (resolved.valueListSideAt .validation).available with
    | .error _ => false
    | .ok () => true)

def checkedFilteredCapacityValueCountSnapshot
    (values : List Nat) : Option NumericOperand := do
  let (source, document) ← checkedFilteredCapacityFixture values
  (source.evaluateCheckedDocumentValueCountValidation 7 document []).toOption

/-- One plain Number star over rows holding `values`, where `none` is a malformed cell. -/
def plainCapacityFixture (values : List (Option Nat)) :
    Option (CheckedNumberEntitySource model × CheckedDocument model) := do
  let prepared ←
    (prepareFlatStringContext aggregateWorld builtinStringPatternCompiler
      model).toOption
  let source ← (elaborateNumberEntitySource model ["Form"]
    (aggregateSource (.star aggregateStar) [])).toOption
  let rows := values.mapIdx fun index _ =>
    { group := 10, path := [index + 1] }
  let cells := values.mapIdx fun index value =>
    match value with
    | some number => {
        address := { field := repeated.id, path := [index + 1] }
        stored := toString number
        raw := .parsed (.num number) }
    | none => {
        address := { field := repeated.id, path := [index + 1] }
        stored := "x"
        raw := .rejected .malformed }
  let document ←
    (checkDocument prepared "en_US" { instantiatedRows := rows, cells }).toOption
  pure (source, document)

/-- `Sum` over the plain star on the checked-document validation and computation routes, then on the
reader validation and computation routes that the aggregate cascades and generated computation
validation use, the readers reading the same checked document. -/
def plainCapacitySums (values : List (Option Nat)) : Option (List (Option NumericOperand)) := do
  let (source, document) ← plainCapacityFixture values
  let read := fun environment field =>
    match document.checkedCellWithRead document.read environment field with
    | .ok cell => cell
    | .error _ => malformedCheckedCell
  pure [
    (source.evaluateCheckedDocumentValidationAggregate .sum document []).toOption,
    (source.evaluateCheckedDocumentComputationAggregate .sum document []).toOption,
    (source.evaluateValidationAggregateIn .sum document.source.toDocument []
      document.flatContext read).toOption,
    (source.evaluateComputationAggregate .sum document.source.toDocument []
      document.flatContext.read read read).toOption]

structure NumberEntityConsumerSlot where
  field : FieldId
  repeated : Bool
  filtered : Bool
  signed : Bool
  deriving Repr, DecidableEq

def numberEntityConsumerSlots
    (source : CheckedNumberEntitySource model) :
    List NumberEntityConsumerSlot :=
  source.operands.map fun
    | .selected operand =>
        { field := operand.first.id, repeated := operand.isAlreadyMany, filtered := false,
          signed := operand.first.info.signed }
    | .field operand =>
        { field := operand.field.id, repeated := false, filtered := false,
          signed := operand.field.info.signed }
    | .star operand =>
        { field := operand.field.id, repeated := true, filtered := false,
          signed := operand.field.info.signed }
    | .starHaving operand =>
        { field := operand.source.field.id, repeated := true, filtered := true,
          signed := operand.source.field.info.signed }
    | .group operand =>
        { field := operand.first.id, repeated := operand.isStarred, filtered := false,
          signed := operand.firstDeclarationSigned }

def checkedDocumentPartialSnapshot
    (valueCount filtered : Bool) (scope : ValidationRelevanceScope) :
    Option (List NumberEntityConsumerSlot × CheckedDocumentPartialSnapshot) := do
  let prepared ←
    (prepareFlatStringContext aggregateWorld builtinStringPatternCompiler
      model).toOption
  let document ← (checkDocument prepared "en_US" checkedAggregateData).toOption
  let authored :=
    if filtered then
      aggregateSource
        (.starHaving aggregateStar computationAggregateHaving) []
    else
      aggregateSource (.field (bare "UnsignedA")) [.star aggregateStar]
  let source ← (elaborateNumberEntitySource model ["Form"] authored).toOption
  let result := match if valueCount then
      source.evaluateCheckedDocumentPartialValueCount 2 document [] scope
    else
      source.evaluateCheckedDocumentPartialAggregate .sum document [] scope with
    | .ok result => .result result
    | .error cause => .error cause
  pure (numberEntityConsumerSlots source, result)

/- Both phases accumulate the same authored direct/star source from one immutable checked document. -/
example :
    checkedDocumentAggregateSnapshot false =
      some (.result (.value 10 .fixed)) ∧
    checkedDocumentAggregateSnapshot true =
      some (.result (.value 10 .fixed)) := by
  native_decide

/- A formal direct prefix hides later missing star scope, while an empty prefix reaches that topology and keeps its failure structural in both phases. -/
example :
    checkedDocumentAggregateStructuralSnapshot false true =
      some (.result (.unknown .declaredConstraint)) ∧
    checkedDocumentAggregateStructuralSnapshot true true =
      some (.result (.unknown .declaredConstraint)) ∧
    checkedDocumentAggregateStructuralSnapshot false false =
      some (.error (.addressing (.missingBinding 10))) ∧
    checkedDocumentAggregateStructuralSnapshot true false =
      some (.error (.addressing (.missingBinding 10))) := by
  native_decide

/- Partial evaluation keeps the same prefix laziness and structural-error boundary rather than mapping a reached addressing failure to UNKNOWN. -/
example :
    checkedDocumentPartialStructuralSnapshot true =
      some (.result (.evaluated (.unknown .declaredConstraint))) ∧
    checkedDocumentPartialStructuralSnapshot false =
      some (.error (.addressing (.missingBinding 10))) := by
  native_decide

/- Once extent relevance admits the source, a cause-free unavailable projected read remains distinct from extent nonrelevance. -/
example :
    partialViewSilentAggregateSnapshot =
      some .silentlyUnavailable := by
  native_decide

/- Available projected cells retain the established complete aggregate result inside the Number-only view carrier. -/
example :
    partialViewFilledAggregateSnapshot =
      some (.result (.evaluated (.value 10 .fixed))) := by
  native_decide

/- A star whose extent is not covered returns nonrelevance after topology but before forcing the projected reader. -/
example :
    partialViewStarNonRelevantSnapshot =
      some (.result .nonRelevant) := by
  native_decide

/- The checked resolving context feeds both phase-specific filter traversals; empty filter cells compare as zero, so all repeated targets contribute and the reached filter keeps both-directional polarity. -/
example :
    checkedDocumentFilteredAggregateSnapshot false =
      some (.result (.value 9 .both)) ∧
    checkedDocumentFilteredAggregateSnapshot true =
      some (.result (.value 9 .both)) := by
  native_decide

/- Value count reuses the same checked operand route while retaining selected-match provenance for filtered cells. -/
example :
    checkedDocumentValueCountSnapshot false false =
      some (.result (.value 1 .fixed)) ∧
    checkedDocumentValueCountSnapshot true false =
      some (.result (.value 1 .fixed)) ∧
    checkedDocumentValueCountSnapshot false true =
      some (.result (.value 1 .both)) ∧
    checkedDocumentValueCountSnapshot true true =
      some (.result (.value 1 .both)) := by
  native_decide

/- A structural filter does not reintroduce an over-capacity Number cell into any aggregate. The
   star's own resolution leaves the row out, so even its complete side is available, and every fold
   answers from the in-capacity rows, while selected matches retain value-count movement. -/
example :
    checkedFilteredCapacityCompleteAvailability [5, 5, 5, 7] =
        some true ∧
      checkedFilteredCapacityAggregateSnapshot .sum [5, 5, 5, 7] =
        some (.value 15 .both) ∧
      checkedFilteredCapacityAggregateSnapshot .minimum [5, 5, 5, 7] =
        some (.value 5 .both) ∧
      checkedFilteredCapacityAggregateSnapshot .maximum [5, 5, 5, 7] =
        some (.value 5 .both) ∧
      checkedFilteredCapacityAggregateSnapshot .distinctCount [5, 5, 5, 7] =
        some (.value 1 .both) ∧
      checkedFilteredCapacityValueCountSnapshot [5, 5, 5, 7] =
        some (.value 0 .growOnly) ∧
      checkedFilteredCapacityValueCountSnapshot [7, 5, 5, 5] =
        some (.value 1 .both) ∧
      checkedFilteredCapacityValueCountSnapshot [7, 7, 5, 5] =
        some (.value 2 .both) := by
  native_decide

/- Every route leaves an over-limit row out of a plain star's extent rather than reading it as
   unavailable, so neither a well-formed nor a malformed fourth row over a `max 3` group reaches the
   `Sum`, while the same malformed cell in capacity makes every route unavailable
   ([checkpoint](../../../docs/sources/group-and-iteration-probes.md#src-capacity-projection-computation-arm)).
   The reader routes had read it as over-repetition poison. -/
example :
    let definite := some (NumericOperand.value 15 { canGrow := false, canShrink := false })
    let unavailable := some (NumericOperand.unknown .malformed)
    plainCapacitySums [some 5, some 5, some 5, some 7] = some (List.replicate 4 definite) ∧
      plainCapacitySums [some 5, some 5, some 5, none] = some (List.replicate 4 definite) ∧
      plainCapacitySums [some 5, some 5, none] = some (List.replicate 4 unavailable) := by
  native_decide

/-- One filtered Number star over rows holding `values`, each row's `FilterLeft` holding `6`. -/
def filteredCapacityFixture (having : SurfaceCorrelatedHaving) (values : List Nat) :
    Option (CheckedNumberEntitySource model × CheckedDocument model) := do
  let prepared ←
    (prepareFlatStringContext aggregateWorld builtinStringPatternCompiler
      model).toOption
  let source ← (elaborateNumberEntitySource model ["Form"]
    (aggregateSource (.starHaving aggregateStar having) [])).toOption
  let rows := values.mapIdx fun index _ => { group := 10, path := [index + 1] }
  let cells := (values.mapIdx fun index value => [
    { address := { field := repeated.id, path := [index + 1] }
      stored := toString value, raw := .parsed (.num value) },
    { address := { field := filterLeft.id, path := [index + 1] }
      stored := "6", raw := .parsed (.num 6) }]).flatten
  let document ←
    (checkDocument prepared "en_US" { instantiatedRows := rows, cells }).toOption
  pure (source, document)

/-- The filtered star's `Sum` on the four routes: checked validation, checked computation, reader
validation and reader computation. -/
def filteredCapacitySums (having : SurfaceCorrelatedHaving) (values : List Nat) :
    Option (List (Option NumericOperand)) := do
  let (source, document) ← filteredCapacityFixture having values
  let read := fun environment field =>
    match document.checkedCellWithRead document.read environment field with
    | .ok cell => cell
    | .error _ => malformedCheckedCell
  pure [
    (source.evaluateCheckedDocumentValidationAggregate .sum document []).toOption,
    (source.evaluateCheckedDocumentComputationAggregate .sum document []).toOption,
    (source.evaluateValidationAggregateIn .sum document.source.toDocument []
      document.flatContext read).toOption,
    (source.evaluateComputationAggregate .sum document.source.toDocument []
      document.flatContext.read read read).toOption]

/-- `left < right` between two fields of the same row. -/
def rowLess (left right : String) : SurfaceCorrelatedHaving :=
  .compareNumbers .less
    { origin := .inner, field := absolute ["Form", "Rows"] left }
    { origin := .inner, field := absolute ["Form", "Rows"] right }

/- A filtered star answers from its declared-capacity rows on every route, so an over-limit fourth row
   neither contributes nor poisons, and the reversed rows show that the in-capacity rows are what is
   summed. Against Lean's former complete-rows account, only the reflexive conjuncts fail on the
   validation routes, because that account read an over-limit row's filter as unknown and so dropped
   the row under the keeping and dropping filters alike; on the computation routes every conjunct
   fails. The Kernel rows separate all three filters either way. Measured on both arms and both codegen
   strategies ([checkpoint](../../../docs/sources/group-and-iteration-probes.md#src-filtered-star-capacity-both-arms)).
   The measured keep and drop filters compare `V` with the constant `6`, which this filter fragment
   cannot write, so the same split is reached through a same-row `FilterLeft` holding `6`. -/
example :
    let all (n : Rat) := some (List.replicate 4
      (some (NumericOperand.value n { canGrow := true, canShrink := true })))
    let keep := rowLess "FilterLeft" "Amount"
    let drop := rowLess "Amount" "FilterLeft"
    filteredCapacitySums aggregateCapacityHaving [5, 5, 5, 7] = all 15 ∧
      filteredCapacitySums aggregateCapacityHaving [7, 5, 5, 5] = all 17 ∧
      filteredCapacitySums keep [5, 5, 5, 7] = all 0 ∧
      filteredCapacitySums keep [7, 5, 5, 5] = all 7 ∧
      filteredCapacitySums drop [5, 5, 5, 7] = all 15 ∧
      filteredCapacitySums drop [7, 5, 5, 5] = all 10 ∧
      filteredCapacitySums drop [5, 5, 5] = all 15 := by
  native_decide

/- Partial checked-document evaluation preserves concrete direct relevance, wildcard star extent, and rule-level filter skip for both accumulators. -/
example :
    let relevant := ValidationRelevanceScope.partialSet [
      { path := unsignedA.path,
        indices := [.concrete 1, .concrete 1] },
      { path := repeated.path,
        indices := [.concrete 1, .all, .concrete 1] }]
    let mixed := ValidationRelevanceScope.partialSet [
      { path := unsignedA.path,
        indices := [.concrete 1, .concrete 1] },
      { path := repeated.path,
        indices := [.concrete 1, .all, .concrete 1] },
      { path := ["Form", "Rows"],
        indices := [.concrete 1, .concrete 1] }]
    let unfilteredSlots := [
      { field := unsignedA.id, repeated := false, filtered := false,
        signed := false : NumberEntityConsumerSlot },
      { field := repeated.id, repeated := true, filtered := false,
        signed := false }]
    let filteredSlots := [
      { field := repeated.id, repeated := true, filtered := true,
        signed := false : NumberEntityConsumerSlot }]
    checkedDocumentPartialSnapshot false false relevant =
      some (unfilteredSlots, .result (.evaluated (.value 10 .fixed))) ∧
    checkedDocumentPartialSnapshot true false relevant =
      some (unfilteredSlots, .result (.evaluated (.value 1 .fixed))) ∧
    checkedDocumentPartialSnapshot false false mixed =
      some (unfilteredSlots, .result .nonRelevant) ∧
    checkedDocumentPartialSnapshot true false mixed =
      some (unfilteredSlots, .result (.evaluated (.value 1 .fixed))) ∧
    checkedDocumentPartialSnapshot false false (.partialSet []) =
      some (unfilteredSlots, .result .nonRelevant) ∧
    checkedDocumentPartialSnapshot true false (.partialSet []) =
      some (unfilteredSlots, .result .nonRelevant) ∧
    checkedDocumentPartialSnapshot false true (.partialSet []) =
      some (filteredSlots, .result .skippedHaving) ∧
    checkedDocumentPartialSnapshot true true (.partialSet []) =
      some (filteredSlots, .result .skippedHaving) := by
  native_decide


end A12Kernel.Conformance.NumericAggregateElaboration.CheckedDocument
