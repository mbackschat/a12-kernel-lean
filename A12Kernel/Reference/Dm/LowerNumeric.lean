module

public import A12Kernel.Reference.Dm.LowerEntity
public import A12Kernel.Elaboration.NumericComputation.Atom

@[expose] public section

/-! # Lowering numeric operands

One lowering serves both arms' numeric operands, parameterized by what an aggregate ranges over:
a validation comparison's scalar atom aggregates direct field lists only, while a computation's
aggregates entity lists with stars, groups and filters. The atom forms themselves, field reads,
extractors, date differences, `Length`, `RangeAsNumber`, `FieldValueAsNumber`, `CurrentRepetition`
and `BaseYear`, mean the same on both arms and are lowered once.
-/

namespace A12Kernel.Dm

def entityTextOperand? : Expr → Option SurfaceTextFieldOperand
  | .entity { path, index := none, category := none, filter := none } => (path.toFieldPath?).map .direct
  | .entity { path, index := none, category := some name, filter := none } => (path.toFieldPath?).map (.category · name)
  | _ => none

private def dateDifferenceOperand? : Expr → Option SurfaceDateDifferenceOperand :=
  dateDifferenceOperandWith? Expr.fieldEntity?

/-- One numeric atom. `aggregate` lowers an aggregate call's operands and `groups` a filled-group
count's, the two places the arms differ. -/
@[no_expose] def lowerNumericAtomWith
    (aggregate : NumericAggregateOp → List Argument → Lowering Aggregate)
    (groups : List Argument → Lowering (List SurfaceGroupCountOperand)) :
    Expr → Lowering (SurfaceNumericAtom Aggregate)
  | .value { path, index := none, category := none, filter := none } => match path.toFieldPath? with
      | some field => pure (.field field)
      | none => refuse "StarredValue"
  | .value _ => refuse "IndexedValue"
  | .constant "BaseYear" => pure .baseYear
  | .call "CurrentRepetition" [.mk group none] none none => match group.groupReference? with
      | some (.path path) => pure (.currentRepetition path)
      | _ => refuse "CurrentRepetition"
  | .call "NumberOfFilledGroups" arguments none none => (.filledGroupCount ·) <$> groups arguments
  | .call "RangeAsNumber" [.mk field none, .mk (.number start) none,
      .mk (.number finish) none] none none =>
      match field.fieldEntity?, start.toNat?, finish.toNat? with
      | some path, some start, some finish => pure (.stringRange path start finish)
      | _, _, _ => refuse "RangeAsNumber" "operand"
  | .call id [.mk left none, .mk right none] none none =>
      match id, calendarUnit? id, subdayUnit? id, dateDifferenceOperand? left,
          dateDifferenceOperand? right, aggregateOp? id with
      | "DifferenceInDays", _, _, some left, some right, _ => pure (.dayDifference left right)
      | _, some unit, _, some left, some right, _ => pure (.dateDifference unit left right)
      | _, _, some unit, some left, some right, _ => pure (.dateTimeDifference unit left right)
      | _, _, _, _, _, some op => (.aggregate op ·) <$> aggregate op [.mk left none, .mk right none]
      | _, _, _, _, _, none => refuse id "operand"
  | .call id [.mk operand none] none none => do
      if let some part := datePart? id then
        if let some source := baseYearDateSource? operand then
          return .baseYearDatePart source part
      match datePart? id, timePart? id, aggregateOp? id, operand with
      | some part, _, _, .call bound [.mk range none] none none =>
          match bound, range.fieldEntity? with
          | "StartOfDateRange", some path => pure (.dateRangeBoundPart path .start part)
          | "EndOfDateRange", some path => pure (.dateRangeBoundPart path .finish part)
          | _, _ => refuse id "operand"
      | some part, _, _, _ => match operand.fieldEntity? with
          | some path => pure (.temporalFieldPart path (.date part))
          | none => refuse id "operand"
      | _, some part, _, _ => match operand.fieldEntity? with
          | some path => pure (.temporalFieldPart path (.time part))
          | none => refuse id "operand"
      | _, _, some op, _ => (.aggregate op ·) <$> aggregate op [.mk operand none]
      | none, none, none, _ =>
          match id, operand.fieldEntity?, entityTextOperand? operand with
          | "Length", some path, _ => pure (.stringLength path)
          | "FieldValueAsNumber", _, some source => pure (.fieldValueAsNumber source)
          | _, _, _ => refuse id "numeric operand"
  | .call id arguments none none => match aggregateOp? id with
      | some op => (.aggregate op ·) <$> aggregate op arguments
      | none => refuse id "numeric operand"
  | other => refuse other.construct "numeric operand"

/-- A validation comparison's scalar atom: aggregates over two or more direct fields, fixed group
counts. Starred and filtered operands belong to the ordered carrier. -/
def lowerValidationNumericAtom : Expr → Lowering SurfaceNumericAtom :=
  lowerNumericAtomWith
    (fun op arguments =>
      match arguments.mapM fun | .mk expr none => expr.fieldEntity? | _ => none with
      | some (first :: rest) => pure { first, rest }
      | _ => refuse (match op with
          | .sum => "Sum" | .minimum => "MinValue" | .maximum => "MaxValue"
          | .distinctCount => "NumberOfDifferentValues") "entity operand")
    (fun arguments =>
      match arguments.mapM fun | .mk expr none => expr.groupReference? | _ => none with
      | some groups => pure (groups.map .fixed)
      | none => refuse "NumberOfFilledGroups" "starred operand")

/-- A computation operation's atom, whose aggregates, counts and `FirstFilledValue` range over
entity lists. -/
def lowerComputationNumericAtom (model : FlatModel) [FlatModel.Validity model] (group : GroupPath) (expression : Expr)
    (bindingGroup? : Option GroupPath := none) (suppress : Bool := false) : Lowering SurfaceNumericComputationAtom := match expression with
  | .call "Length" [.mk (.entity { path, index := some key, category := none, filter := none }) none] none none =>
      (fun source => .indexedString source .length) <$> lowerIndexedSource model group path key
  | .call "RangeAsNumber" [.mk (.entity { path, index := some key, category := none, filter := none }) none,
      .mk (.number start) none, .mk (.number finish) none] none none => do
      let source ← lowerIndexedSource model group path key
      let some start := start.toNat? | refuse "RangeAsNumber" "start"
      let some finish := finish.toNat? | refuse "RangeAsNumber" "finish"
      pure (.indexedString source (.range start finish))
  | .call "FieldValueAsNumber" [.mk (.entity { path, index := some key, category, filter := none }) none] none none =>
      (fun source => .indexedString source (.asNumber (category.map EnumerationProjectionRef.category |>.getD .stored))) <$>
        lowerIndexedSource model group path key
  | .value { path, index := some key, category := none, filter := none } =>
      (.indexed ·) <$> lowerIndexedSource model group path key
  | .call "NumberOfFilledFields" arguments none none =>
      (.filledFieldCount ·) <$> lowerEntitySource model group arguments bindingGroup? suppress
  | .call "FirstFilledValue" arguments none none =>
      (.firstFilled ·) <$> lowerEntitySource model group arguments bindingGroup? suppress
  | .call "SumOfProducts" arguments none none => (.sumOfProducts ·) <$> lowerProductAggregate model group arguments bindingGroup? suppress
  | .call "SumOfTerms" arguments none none => (.sumOfTerms ·) <$> lowerSumOfTerms model group arguments bindingGroup? suppress
  | .call "NumberOfValueInFields" [.mk expected none] (some listed) none =>
      match expected with
      | .number text => match decodeNumber? text with
          | some literal => (.valueCount literal.value ·) <$> lowerEntitySource model group listed bindingGroup? suppress
          | none => refuse "NumberOfValueInFields" "expected value"
      | .constant "True" => (.booleanValueCount true ·) <$> lowerEntitySource model group listed bindingGroup? suppress
      | .constant "False" => (.booleanValueCount false ·) <$> lowerEntitySource model group listed bindingGroup? suppress
      | .string text =>
          if isTemporalConstant text then refuse "NumberOfValueInFields" "temporal constant"
          else (.tokenEntityValueCount text ·) <$> lowerEntitySource model group listed bindingGroup? suppress
      | _ => refuse "NumberOfValueInFields" "expected value"
  | other => (.numeric ·) <$> lowerNumericAtomWith
      (fun _ arguments => lowerEntitySource model group arguments bindingGroup? suppress)
      (·.mapM lowerGroupCountOperand) other

end A12Kernel.Dm
