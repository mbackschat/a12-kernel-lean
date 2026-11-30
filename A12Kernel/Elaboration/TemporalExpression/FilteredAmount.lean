module

public import A12Kernel.Elaboration.DistinctCountSource
public import A12Kernel.Elaboration.TokenDistinctCount
public import A12Kernel.Elaboration.FieldFillList
public import A12Kernel.Elaboration.TokenValueCount
public import A12Kernel.Elaboration.BooleanValueCount
public import A12Kernel.Elaboration.TokenEntityFieldIds
public import A12Kernel.Elaboration.SumOfTerms.Core
import all A12Kernel.Elaboration.BooleanValueCount
import all A12Kernel.Elaboration.TemporalDistinctCount
import all A12Kernel.Elaboration.TemporalValuesNotUnique

@[expose] public section

/-! # Filtered shift amounts

A shift amount may read a filtered entity list, which the Kernel admits wherever the ordinary
numeric grammar does (`docs/sources/temporal-runtime-fold-probes.md#src-expanded-shift-amounts`).
The Having atom family cannot carry that filter: a filter is itself built from Having atoms. The
amount therefore retains the ordinary filtered carriers unchanged, so their elaboration, filter
semantics, references and omission responsibility stay with their existing owners. Only a route
holding the checked document can evaluate them; it supplies that evaluation to the temporal
evaluator. A `SumOfTerms` amount rides the same route, since its term is a Having-atom expression
the amount's own atom family cannot nest; kernel 31.3.1 admits and computes it
(`docs/sources/fc1b-computation-table-probes.md#src-fc7d-temporal-nested-shift`).
-/

namespace A12Kernel

/-- The authored entity-list operators of a filtered shift amount, in the ordinary surface shapes. -/
inductive SurfaceFilteredShiftAmount where
  | aggregate (op : NumericAggregateOp) (source : SurfaceNumberEntitySource)
  | firstFilled (source : SurfaceNumberEntitySource)
  | valueCount (expected : Rat) (source : SurfaceNumberEntitySource)
  | tokenValueCount (expected : String) (source : SurfaceTokenValueCountSource)
  | tokenEntityValueCount (expected : String) (source : SurfaceTokenEntitySource)
  | booleanValueCount (expected : Bool) (source : SurfaceBooleanValueCountSource)
  | filledFieldCount (source : SurfaceFieldEntitySource)
  | sumOfTerms (source : SurfaceSumOfTerms)

/-- One arm per ordinary checked carrier; each corresponds to exactly one ordered numeric atom. -/
inductive CheckedFilteredShiftAmount (model : FlatModel) where
  | aggregate (op : NumericAggregateOp) (source : CheckedNumberEntitySource model)
  | firstFilled (source : CheckedNumberEntitySource model)
  | valueCount (expected : Rat) (source : CheckedNumberEntitySource model)
  | tokenValueCount (source : CheckedTokenValueCountSource model)
  | booleanValueCount (source : CheckedBooleanValueCountSource model)
  | tokenDistinctCount (source : CheckedTokenEntitySource model)
  | temporalDistinctCount (run : CheckedTemporalDistinctCountRun model)
  | filledFieldCount (source : CheckedFieldFillList model)
  | sumOfTerms (source : CheckedSumOfTerms model)

inductive FilteredShiftAmountElabError where
  | number (error : NumberEntityElabError)
  | fieldFill (error : FieldFillListElabError)
  | tokenValueCount (error : TokenValueCountElabError)
  | booleanValueCount (error : BooleanValueCountElabError)
  | sumOfTerms (error : SumOfTermsElabError)
  /-- A carrier binds a repeatable level the amount's row does not. -/
  | unbound
  deriving Repr, DecidableEq

/-- The fields a Boolean count slot reads, a filtered star's filter reads listed by `havingIds?`. -/
def CheckedBooleanValueCountOperand.fieldIdsWith? (havingIds? : CorrelatedHaving → Option (List FieldId)) :
    CheckedBooleanValueCountOperand model expected → Option (List FieldId)
  | .field source => some [source.declaration.id]
  | .selected source => some (selectionFieldIds source.source)
  | .star source => match source.filter with
    | none => some [source.source.declaration.id]
    | some having => (source.source.declaration.id :: ·) <$> havingIds? having.condition
  | .group source => some (source.fields.map (·.id))

theorem CheckedBooleanValueCountOperand.referencesField_eq_fieldIdsWith
    (havingIds? : CorrelatedHaving → Option (List FieldId)) {operand : CheckedBooleanValueCountOperand model expected}
    {ids : List FieldId} (listed : operand.fieldIdsWith? havingIds? = some ids) (field : FieldId)
    (filterReads : CorrelatedHaving → FieldId → Bool)
    (havingAgree : ∀ having havingIds, havingIds? having = some havingIds → filterReads having field = havingIds.contains field) :
    operand.referencesField field filterReads = ids.contains field := by
  cases operand with
  | field source =>
      simp only [fieldIdsWith?, Option.some.injEq] at listed; subst listed
      simp [referencesField, FieldId.beq_eq_decide_symm]
  | selected source =>
      simp only [fieldIdsWith?, Option.some.injEq] at listed; subst listed
      exact referencesField_eq_selectionFieldIds source.source field
  | star source =>
      simp only [fieldIdsWith?] at listed
      cases filtered : source.filter with
      | none =>
          simp only [filtered, Option.some.injEq] at listed; subst listed
          simp [referencesField, filtered, FieldId.beq_eq_decide_symm]
      | some having =>
          simp only [filtered] at listed
          cases filterIds : havingIds? having.condition with
          | none => simp [filterIds] at listed
          | some filterListed =>
              simp only [filterIds, Option.map_some, Option.some.injEq, Functor.map] at listed
              subst listed
              simp only [referencesField, filtered, havingAgree _ _ filterIds, List.contains_cons]
              simp [FieldId.beq_eq_decide_symm, eq_comm]
  | group source =>
      simp only [fieldIdsWith?, Option.some.injEq] at listed; subst listed
      simp only [referencesField, CheckedBooleanValueCountGroup.referencesField]
      exact any_beq_eq_contains_map _ _ field

/-- The fields a Boolean count reads, its filters' reads listed by `havingIds?`. -/
def CheckedBooleanValueCountSource.fieldIdsWith? (source : CheckedBooleanValueCountSource model)
    (havingIds? : CorrelatedHaving → Option (List FieldId)) : Option (List FieldId) :=
  fieldIdsOfAll? (CheckedBooleanValueCountOperand.fieldIdsWith? havingIds?) source.operands

theorem CheckedBooleanValueCountSource.referencesField_eq_fieldIdsWith
    (havingIds? : CorrelatedHaving → Option (List FieldId)) {source : CheckedBooleanValueCountSource model}
    {ids : List FieldId} (listed : source.fieldIdsWith? havingIds? = some ids) (field : FieldId)
    (filterReads : CorrelatedHaving → FieldId → Bool)
    (havingAgree : ∀ having havingIds, havingIds? having = some havingIds → filterReads having field = havingIds.contains field) :
    source.referencesField field filterReads = ids.contains field :=
  any_eq_of_fieldIdsOfAll?_at field
    (fun _ _ operandListed => CheckedBooleanValueCountOperand.referencesField_eq_fieldIdsWith havingIds? operandListed
      field filterReads havingAgree) listed

/-- The fields a temporal distinct-count slot reads, a filtered star's filter reads listed by `havingIds?`. -/
def CheckedTemporalDistinctCountOperand.fieldIdsWith? (havingIds? : CorrelatedHaving → Option (List FieldId)) :
    CheckedTemporalDistinctCountOperand model → Option (List FieldId)
  | .slot operand => operand.fieldIdsWith? havingIds?
  | .selected source _ => some (selectionFieldIds source.source)
  | .group source => some (source.declarations.map (·.id))

theorem CheckedTemporalDistinctCountOperand.referencesField_eq_fieldIdsWith
    (havingIds? : CorrelatedHaving → Option (List FieldId)) {operand : CheckedTemporalDistinctCountOperand model}
    {ids : List FieldId} (listed : operand.fieldIdsWith? havingIds? = some ids) (field : FieldId)
    (filterReads : CorrelatedHaving → FieldId → Bool)
    (havingAgree : ∀ having havingIds, havingIds? having = some havingIds → filterReads having field = havingIds.contains field) :
    operand.referencesField field filterReads = ids.contains field := by
  cases operand with
  | slot operand =>
      rw [← CheckedTemporalUniquenessOperand.referencesField_eq_fieldIdsWith listed field filterReads havingAgree]
      cases operand <;> rfl
  | selected source _ =>
      simp only [fieldIdsWith?, Option.some.injEq] at listed; subst listed
      exact referencesField_eq_selectionFieldIds source.source field
  | group source =>
      simp only [fieldIdsWith?, Option.some.injEq] at listed; subst listed
      simp only [referencesField]
      exact any_beq_eq_contains_map _ _ field

/-- The fields a temporal distinct count reads, its filters' reads listed by `havingIds?`. -/
def CheckedTemporalDistinctCountSource.fieldIdsWith? (source : CheckedTemporalDistinctCountSource model)
    (havingIds? : CorrelatedHaving → Option (List FieldId)) : Option (List FieldId) :=
  fieldIdsOfAll? (CheckedTemporalDistinctCountOperand.fieldIdsWith? havingIds?) source.operands

theorem CheckedTemporalDistinctCountSource.referencesField_eq_fieldIdsWith
    (havingIds? : CorrelatedHaving → Option (List FieldId)) {source : CheckedTemporalDistinctCountSource model}
    {ids : List FieldId} (listed : source.fieldIdsWith? havingIds? = some ids) (field : FieldId)
    (filterReads : CorrelatedHaving → FieldId → Bool)
    (havingAgree : ∀ having havingIds, havingIds? having = some havingIds → filterReads having field = havingIds.contains field) :
    source.referencesField field filterReads = ids.contains field :=
  any_eq_of_fieldIdsOfAll?_at field
    (fun _ _ operandListed => CheckedTemporalDistinctCountOperand.referencesField_eq_fieldIdsWith havingIds?
      operandListed field filterReads havingAgree) listed

namespace CheckedFilteredShiftAmount

def bindingScopes : CheckedFilteredShiftAmount model → List (List RepeatableLevel)
  | .aggregate _ source | .firstFilled source | .valueCount _ source => source.bindingScopes
  | .tokenValueCount source => source.source.bindingScopes
  | .booleanValueCount source => source.bindingScopes
  | .tokenDistinctCount source => source.bindingScopes
  | .temporalDistinctCount run => run.source.bindingScopes
  | .filledFieldCount source => source.operands.flatMap (·.bindingScopes)
  | .sumOfTerms source => [source.bindingScope]

/-- `filterReads` selects which filter-body reads count, as each carrier's own query does. -/
def referencesWith (source : CheckedFilteredShiftAmount model) (field : FieldId)
    (filterReads : CorrelatedHaving → FieldId → Bool) : Bool :=
  match source with
  | .aggregate _ source | .firstFilled source | .valueCount _ source => source.referencesField field filterReads
  | .tokenValueCount source => source.referencesField field filterReads
  | .booleanValueCount source => source.referencesField field filterReads
  | .tokenDistinctCount source => source.referencesField field filterReads
  | .temporalDistinctCount run => run.source.referencesField field filterReads
  | .filledFieldCount source => source.referencesField field filterReads
  | .sumOfTerms source => source.referencesWith field (filterReads · field)

def referencesField (source : CheckedFilteredShiftAmount model) (field : FieldId) : Bool :=
  source.referencesWith field (·.referencesField)

/-- The fields `referencesWith` reads, its filters' reads listed by `havingIds?`. -/
def fieldIdsWith? (havingIds? : CorrelatedHaving → Option (List FieldId)) :
    CheckedFilteredShiftAmount model → Option (List FieldId)
  | .aggregate _ source | .firstFilled source | .valueCount _ source => source.fieldIdsWith? havingIds?
  | .filledFieldCount source => source.fieldIdsWith? havingIds?
  | .tokenValueCount source => source.source.fieldIdsWith? havingIds?
  | .tokenDistinctCount source => source.fieldIdsWith? havingIds?
  | .booleanValueCount source => source.fieldIdsWith? havingIds?
  | .temporalDistinctCount run => run.source.fieldIdsWith? havingIds?
  | .sumOfTerms source => source.fieldIdsWith? havingIds?

theorem referencesWith_eq_fieldIdsWith (havingIds? : CorrelatedHaving → Option (List FieldId))
    {source : CheckedFilteredShiftAmount model} {ids : List FieldId}
    (listed : source.fieldIdsWith? havingIds? = some ids) (field : FieldId)
    (filterReads : CorrelatedHaving → FieldId → Bool)
    (havingAgree : ∀ having havingIds, havingIds? having = some havingIds →
      filterReads having field = havingIds.contains field) :
    source.referencesWith field filterReads = ids.contains field := by
  cases source <;> simp only [fieldIdsWith?] at listed
  all_goals first
    | exact CheckedNumberEntitySource.referencesField_eq_fieldIdsWith _ havingIds? listed field filterReads havingAgree
    | exact CheckedFieldFillList.referencesField_eq_fieldIdsWith _ havingIds? listed field filterReads havingAgree
    | exact CheckedTokenEntitySource.referencesField_eq_fieldIdsWith havingIds? listed field filterReads havingAgree
    | exact CheckedBooleanValueCountSource.referencesField_eq_fieldIdsWith havingIds? listed field filterReads havingAgree
    | exact CheckedTemporalDistinctCountSource.referencesField_eq_fieldIdsWith havingIds? listed field filterReads havingAgree
    | exact CheckedSumOfTerms.referencesWith_eq_fieldIdsWith havingIds? listed field _ havingAgree

def fieldIds (source : CheckedFilteredShiftAmount model) : List FieldId :=
  (model.fields.filter fun declaration => source.referencesField declaration.id).map (·.id)

def summary : CheckedFilteredShiftAmount model → NumericScaleSummary
  | .aggregate op source => source.aggregateScaleSummary op
  | .firstFilled source => source.scaleSummary
  | .tokenValueCount source => source.scaleSummary
  | .booleanValueCount source => source.scaleSummary
  | .tokenDistinctCount source => source.distinctScaleSummary
  | .sumOfTerms source => source.scaleSummary
  | .valueCount _ _ | .temporalDistinctCount _ | .filledFieldCount _ => NumericScaleSummary.field 0

/-- Upward counts own the omission responsibility of their filter reads (spec/10 §4.1). -/
def isCount : CheckedFilteredShiftAmount model → Bool
  | .aggregate .distinctCount _ | .tokenDistinctCount _ | .temporalDistinctCount _
  | .filledFieldCount _ => true
  | .sumOfTerms source => source.holdsCount
  | _ => false

end CheckedFilteredShiftAmount

/-- Elaborate at the rule or target group whose row the amount binds, as the ordinary numeric
comparison does for the same carriers. -/
def elaborateFilteredShiftAmount (model : FlatModel) [FlatModel.Validity model] (rowGroup bindingGroup : GroupPath) :
    SurfaceFilteredShiftAmount → Except FilteredShiftAmountElabError (CheckedFilteredShiftAmount model)
  | .aggregate .distinctCount source => do
      match ← (elaborateDistinctCountSource model rowGroup source (bindingGroup? := some bindingGroup)).mapError .number with
      | .number checked => pure (.aggregate .distinctCount checked)
      | .token checked => pure (.tokenDistinctCount checked)
      | .temporal run => pure (.temporalDistinctCount run)
  | .aggregate op source =>
      (elaborateNumberEntitySource model rowGroup source (writtenGroup := bindingGroup)
        (bindingGroup? := some bindingGroup)).map (.aggregate op) |>.mapError .number
  | .firstFilled source =>
      (elaborateNumberEntitySource model rowGroup source (writtenGroup := bindingGroup)
        (bindingGroup? := some bindingGroup)).map .firstFilled |>.mapError .number
  | .valueCount expected source =>
      (elaborateNumberEntitySource model rowGroup source (writtenGroup := bindingGroup)
        (bindingGroup? := some bindingGroup)).map (.valueCount expected) |>.mapError .number
  | .tokenValueCount expected source =>
      (elaborateTokenValueCountSource model rowGroup expected source (writtenGroup := bindingGroup)
        (bindingGroup? := some bindingGroup)).map .tokenValueCount |>.mapError .tokenValueCount
  | .tokenEntityValueCount expected source =>
      (elaborateTokenEntityValueCountSource model rowGroup expected source (writtenGroup := bindingGroup)
        (bindingGroup? := some bindingGroup)).map .tokenValueCount |>.mapError .tokenValueCount
  | .booleanValueCount expected source =>
      (elaborateBooleanValueCountSource model rowGroup expected source (writtenGroup := bindingGroup)
        (bindingGroup? := some bindingGroup)).map .booleanValueCount |>.mapError .booleanValueCount
  | .filledFieldCount source => do
      let checked ← (elaborateFieldFillList model rowGroup source bindingGroup).mapError .fieldFill
      if !checked.rowBoundBool (model.repeatableScopeForGroupPath bindingGroup) then throw .unbound
      pure (.filledFieldCount checked)
  | .sumOfTerms source =>
      (elaborateSumOfTerms model rowGroup source bindingGroup).map .sumOfTerms |>.mapError .sumOfTerms

end A12Kernel
