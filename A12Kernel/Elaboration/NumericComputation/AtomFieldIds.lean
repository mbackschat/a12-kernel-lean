module

public import A12Kernel.Elaboration.NumericComputation.Core
import all A12Kernel.Elaboration.NumericComputation.Core
import all A12Kernel.Elaboration.IndexedStringNumeric
import all A12Kernel.Elaboration.TokenValueCount
public import A12Kernel.Elaboration.ValidationCondition.FieldIds

@[expose] public section

/-! # The fields a numeric computation atom lists

An atom listing none made a plan test every model field and producer against its step, so planning grew
with the steps times the fields (scaling guard, 2026-11-17 and 2026-11-29). An atom lists its reads where
its source lists them, each filter's reads by the caller's per-filter list. -/

namespace A12Kernel

variable {model : FlatModel}

/-- The fields one atom reads, `referencesWith`'s support, where the atom is an ordinary numeric source
and `havingIds?` lists its filters' reads. -/
def CheckedNumericComputationAtom.fieldIdsWith? (havingIds? : CorrelatedHaving → Option (List FieldId)) :
    CheckedNumericComputationAtom model → Option (List FieldId)
  | .numeric atom => atom.fieldIdsWith? (·.fieldIds model) (·.fieldIdsWith? havingIds?)
  -- Unlisted, a keyed read made its step tested against every field when a plan selects its operands, so a
  -- model with a keyed computation per group planned in its groups squared (scaling guard, 2026-11-17).
  | .indexed source => some source.toCheckedSemanticIndexSource.fieldIds
  | .indexedString source => some source.selection.fieldIds
  | .filledFieldCount source => source.fieldIdsWith? havingIds?
  | .firstFilled source | .valueCount _ source => source.fieldIdsWith? havingIds?
  | .tokenDistinctCount source => source.fieldIdsWith? havingIds?
  | .temporalDistinctCount run => run.source.fieldIdsWith? havingIds?
  | .tokenValueCount source => source.source.fieldIdsWith? havingIds?
  | .booleanValueCount source => source.fieldIdsWith? havingIds?
  | .temporalExpression source => source.fieldIdsWith? havingIds?
  | .sumOfTerms source => source.fieldIdsWith? havingIds?
  | .sumOfProducts source => some source.fieldIds
  | .filledGroupCountMixed operands => some (operands.flatMap (·.fieldIds model))

theorem CheckedNumericComputationAtom.referencesWith_eq_fieldIdsWith
    (havingIds? : CorrelatedHaving → Option (List FieldId)) {atom : CheckedNumericComputationAtom model}
    {ids : List FieldId} (listed : atom.fieldIdsWith? havingIds? = some ids) (field : FieldId)
    (filterReads : CorrelatedHaving → Bool)
    (havingAgree : ∀ having havingIds, havingIds? having = some havingIds → filterReads having = havingIds.contains field) :
    atom.referencesWith model field filterReads = ids.contains field := by
  cases atom with
  | numeric atom =>
      exact ResolvedNumericAtom.referencesFieldWith_eq_fieldIds model field _ _
        (fun source _ sourceListed => source.referencesField_eq_fieldIdsWith havingIds? sourceListed field _ havingAgree)
        (fun group => group.referencesField_eq_fieldIds model field) listed
  | indexed source =>
      simp only [fieldIdsWith?, Option.some.injEq] at listed
      subst listed
      exact source.toCheckedSemanticIndexSource.referencesField_eq_fieldIds field
  | indexedString source =>
      simp only [fieldIdsWith?, Option.some.injEq] at listed
      subst listed
      exact source.selection.referencesField_eq_fieldIds field
  | filledFieldCount source =>
      exact source.referencesField_eq_fieldIdsWith havingIds? listed field _ havingAgree
  | firstFilled source | valueCount _ source =>
      exact source.referencesField_eq_fieldIdsWith havingIds? listed field _ havingAgree
  | tokenDistinctCount source =>
      exact CheckedTokenEntitySource.referencesField_eq_fieldIdsWith havingIds? listed field _ havingAgree
  | temporalDistinctCount run =>
      exact CheckedTemporalDistinctCountSource.referencesField_eq_fieldIdsWith havingIds? listed field _ havingAgree
  | tokenValueCount source =>
      exact CheckedTokenEntitySource.referencesField_eq_fieldIdsWith havingIds? listed field _ havingAgree
  | booleanValueCount source =>
      exact CheckedBooleanValueCountSource.referencesField_eq_fieldIdsWith havingIds? listed field _ havingAgree
  | temporalExpression source =>
      exact source.referencesWith_eq_fieldIdsWith havingIds? listed field _ havingAgree
  | sumOfTerms source => exact source.referencesWith_eq_fieldIdsWith havingIds? listed field _ havingAgree
  | sumOfProducts source =>
      simp only [fieldIdsWith?, Option.some.injEq] at listed; subst listed
      exact source.referencesField_eq_fieldIds field
  | filledGroupCountMixed operands =>
      simp only [fieldIdsWith?, Option.some.injEq] at listed; subst listed
      simp only [referencesWith, CheckedGroupCountOperand.referencesField_eq_fieldIds]
      exact any_contains_eq_flatMap _ _ field

/-- The fields one atom reads, `references`' support, every filter read included. -/
def CheckedNumericComputationAtom.fieldIds? : CheckedNumericComputationAtom model → Option (List FieldId) :=
  CheckedNumericComputationAtom.fieldIdsWith? fun having => some having.fieldIds

theorem CheckedNumericComputationAtom.fieldIds?_agree :
    FieldIdsAgree (fun (atom : CheckedNumericComputationAtom model) field => atom.references model field)
      CheckedNumericComputationAtom.fieldIds? := fun _ _ listed field =>
  referencesWith_eq_fieldIdsWith _ listed field _ fun _ _ filterListed => by cases filterListed; rfl

/-- The producers one atom requires, `requiresProducer`'s support, where its filters read no group. -/
def CheckedNumericComputationAtom.producerIds? : CheckedNumericComputationAtom model → Option (List FieldId) :=
  CheckedNumericComputationAtom.fieldIdsWith? CorrelatedHaving.producerIds?

theorem CheckedNumericComputationAtom.requiresProducer_eq_producerIds {atom : CheckedNumericComputationAtom model}
    {ids : List FieldId} (listed : atom.producerIds? = some ids) (consumer producer : FieldId)
    (protectedGroup : ResolvedGroupReference → Bool) :
    atom.requiresProducer model consumer producer protectedGroup = ids.contains producer :=
  referencesWith_eq_fieldIdsWith _ listed producer _ fun having _ filterListed =>
    having.requiresProducer_eq_producerIds filterListed consumer producer protectedGroup

end A12Kernel
