module

public import A12Kernel.Semantics.NumericExpression
public import A12Kernel.Semantics.FieldIdsOf
public import A12Kernel.Elaboration.DateRangeBoundComponent
public import A12Kernel.Elaboration.NumericAggregate
public import A12Kernel.Elaboration.FirstFilledValue
public import A12Kernel.Elaboration.StringContext
public import A12Kernel.Elaboration.TokenValueCount
public import A12Kernel.Elaboration.ValidationContext
public import A12Kernel.Semantics.FirstFilledValue
public import A12Kernel.Semantics.NumericTolerance

@[expose] public section

/-! # Checked numeric validation

This capsule connects model-resolved numeric expressions to the existing authored-scale, one-pass lowering, arithmetic-fillability, ordinary-comparison, and fixed-tolerance semantics. Ordinary rules retain exact same-group admission; generated computation validation selects model-wide nonrepeatable admission for scalar sources and model-wide checked-computation admission for sources that retain repeatable certificates. Number fields, numeric `BaseYear`, Base-Year date-component extraction, direct temporal field-component sources, UTF-16 String `Length`, checked ordinary String/Enumeration/category `FieldValueAsNumber`, Date-only month/year differences, exact-instant DateTime field/`Now` hour/minute/second differences, concrete-profile Date/DateTime day differences, and direct Number field-list aggregates share arithmetic. Dynamic `Now` is read only from the explicit evaluation `World`; checking retains the dependency without sampling it. The atom-parameterized comparison carrier lets generated validation retain checked direct/plain-star/filtered-star `FirstFilledValue`, entity-list aggregate, and row-paired `SumOfProducts` sources without adding another arithmetic tree or evaluator; ordinary addressed rules accept that same checked product source through the immutable checked document. Its bounded addressed context also carries the call-local projection used by admitted partial leaves; filter and relevance orchestration remain rule-owned, and structural address failures remain outside semantic UNKNOWN. Operation-form rounding, absolute value, and Min/Max operand-list calls compose at ordinary arithmetic operand positions. Every Min/Max list member is a complete numeric operation, while each call independently permits at most one immediate or grouped literal. Rounding and absolute value still reject an immediate literal body. Structured input is assumed to come from a grammar-valid decoder that keeps each literal value coherent with its authored scale; concrete parsing, constructed-Date legacy execution, and that decoder contract remain outside this module.

The numeric, typed String/stored-Enumeration, and Boolean/Confirm value-count atoms retain their checked direct/plain-star/filtered-star sources, distinct static family certificates, and per-cell provenance; scalar validation accepts only direct subsets, while repeatable evaluation requires the bounded addressed context.
-/

/-! This focused module owns checked numeric-validation syntax and admission. Surface resolution and checked-carrier construction live in `A12Kernel.Elaboration.NumericValidation.Resolution`; runtime evaluation is isolated in `A12Kernel.Elaboration.NumericValidation.Evaluation`. -/

namespace A12Kernel

/-- Model-resolved numeric-validation atoms. Numeric Base Year and component sources remain non-expandable scale-0 atoms rather than becoming authored literals. -/
abbrev NumericValidationAtom := ResolvedNumericAtom FlatNumberField

/-- One exclusive backing input for addressed validation. Generated computation validation retains its established bounded document/read pair; whole-rule full validation consumes the immutable checked document with its selected index preliminaries, which a full-validation driver derives once per document and which are otherwise derived per keyed read; partial validation pairs that same document with its call-local availability-aware read. The forms cannot drift inside one context. -/
inductive AddressedValidationInput (model : FlatModel) where
  | legacy (document : Document) (read : Env → FieldId → CheckedCell)
  | checked (document : CheckedDocument model)
      (selected : SelectedIndexPreliminaries document := .direct document)
  | partialView (document : CheckedDocument model)
      (read : Env → FieldId →
        Except CheckedAddressingError (Option CheckedCell))

/-- The bounded checked inputs needed when one validation leaf retains a repeatable source. The backing-input variant selects full or call-local partial reads; filter and relevance orchestration remain outside. This is an addressed leaf context, not a scheduler or result boundary. -/
structure AddressedValidationEvaluationContext (model : FlatModel) where
  scalar : ValidationEvaluationContext
  outer : Env
  input : AddressedValidationInput model
  /-- Levels `outer` pins to their first row without iterating them: a repeating group error
  target's own level. A field read there takes the pinned row, while the presence of the group
  whose own level it is reads every row
  ([checkpoint](../../../docs/sources/key-join-and-parallel-probes.md#src-group-target-nested-join),
  `group-target` and `group-level`). -/
  unindexed : List RepeatableLevel := []

namespace AddressedValidationEvaluationContext

/-- The level a group's presence releases: the group's own level when it is unindexed, so the
presence reads every row of the group. -/
def groupPresenceReleased (context : AddressedValidationEvaluationContext model) (path : GroupPath) :
    List RepeatableLevel :=
  match context.unindexed with
  | [] => []
  | unindexed =>
      ((model.repeatableGroupAtPath? path).map (·.level)).toList.filter unindexed.contains

/-- Read one addressed cell without collapsing a checked-document field, environment, or placement failure into semantic malformed input. -/
def readCell (context : AddressedValidationEvaluationContext model)
    (environment : Env) (field : FieldId) :
    Except CheckedAddressingError CheckedCell :=
  match context.input with
  | .legacy _ read => pure (read environment field)
  | .checked document _ =>
      (document.fullValidationAddressedCell environment field).map (·.cell)
  | .partialView _ read => do
      match ← read environment field with
      | some cell => pure cell
      | none => throw (.partialUnavailable environment field)

/-- Read one partial-validation cell without inventing a formal cause for call-local silent unavailability. Full contexts lift their ordinary addressed read into the available branch. -/
def readPartialCell (context : AddressedValidationEvaluationContext model)
    (environment : Env) (field : FieldId) :
    Except CheckedAddressingError (Option CheckedCell) :=
  match context.input with
  | .partialView _ read => read environment field
  | .legacy _ _ | .checked _ _ =>
      (context.readCell environment field).map some

end AddressedValidationEvaluationContext

/-- Parser-independent input to the checked numeric consumer. -/
abbrev SurfaceNumericComparison := NumericComparisonOf SurfaceNumericAtom

/-- Ordinary resolved numeric comparisons retain their established atom type and API. -/
abbrev NumericComparison := NumericComparisonOf NumericValidationAtom

/-- One resolved numeric operation before a comparison or another checked consumer projects its arithmetic outcome. -/
abbrev NumericValidationExpression :=
  AuthoredNumericExpr NumericValidationAtom

/-- Closed rejection classes for this deliberately narrow consumer, not kernel diagnostic codes. -/
inductive NumericValidationElabError where
  | resolve (error : ResolveError)
  /-- A starred group-count operand reaching the **scalar** numeric atom, which carries no document
  and so can read neither a star's row count nor the environments a fixed group below a star is
  counted in. The mixed carrier admits both forms on the ordered route; this arm stays a
  fail-closed refusal for the scalar one. -/
  | starredGroupCountOperand (reference : SurfaceStarGroupPath)
  /-- A starred group-count operand whose star plan itself does not check. -/
  | starredGroupCountPlan (error : StarredGroupElabError)
  | fieldOutsideRowGroup (path : List String) (rowGroup : GroupPath)
  | fieldNotNumber (path : List String)
  | lengthOperandNotEvaluatedString (path : List String)
  | rangeOperandNotString (path : List String)
  | invalidStringRange (start finish : Nat)
  | fieldValueAsNumberSource (path : List String)
      (error : FieldValueAsNumberSourceError)
  | incompatibleTemporalSource (path : List String)
  | temporalFieldPartPrecision (path : List String) (part : TemporalNumericPart)
  /-- A direct temporal-component extractor received a non-temporal declaration. The requested part remains explicit because only measured extractor carriers may project a Kernel class. -/
  | temporalFieldPartSourceNotTemporal (path : List String)
      (part : TemporalNumericPart)
  /-- A temporal declaration does not expose a direct extractor's requested component. Kind and components preserve the exact measured carrier/control rather than widening the diagnostic to adjacent formats. -/
  | temporalFieldPartNotExposed (path : List String)
      (part : TemporalNumericPart) (kind : TemporalKind)
      (components : TemporalComponents)
  | incompatibleDateDifference
  | unsupportedCalendarProfile (zoneId : String)
  | baseYearNotDeclared
  | aggregate (error : NumericAggregateElabError)
  | groupReference (error : FixedGroupReferenceError)
  | currentRepetitionSource (error : FixedGroupReferenceError)
  | groupCountNeedsMultipleOperands
  | rootGroupInGroupCount (path : GroupPath)
  | overlappingGroupCountOperands (left right : GroupPath)
  | constantExpression
  | unsupportedExpression
  | authoring (result : NumericAuthoringCheck)
  | exactScaleMismatch (left right : NumericScaleSummary)
  /-- The declared DateRange profile does not expose the requested date component at its
  endpoint. Kept apart from the general temporal-source refusal because only this class has a
  measured Kernel diagnostic. -/
  | dateRangeBoundPartNotExposed (path : List String) (part : DateNumericPart)
  | incoherentCore
  deriving Repr, DecidableEq

namespace NumericValidationElabError

/-- Project the measured filled-group-count admission classes. The count's own multiplicity class fires for a lone operand whose group holds the rule's error field at or below it while the rule group holds that field too; an unbound path beside an error field outside the counted group draws the star class, and an error field outside the rule group keeps the containment class. Exact duplicate and ancestor overlap are two classes carried by one local error. A disjoint root beside another operand has its own class; strict overlap pre-empts it. Every other refusal returns `none`. -/
def groupCountDiagnostic? :
    NumericValidationElabError → Option KernelStaticDiagnostic
  | .groupCountNeedsMultipleOperands => some .paramSizeInvalidGN
  | .overlappingGroupCountOperands left right =>
      some (if left == right then .duplicateParam1 else .duplicateParam2)
  | .rootGroupInGroupCount _ => some .rootGroupWithOtherParameters
  | .groupReference error => error.diagnostic?
  | .starredGroupCountPlan error => error.diagnostic?
  | _ => none

/-- Project the measured scope class of a repetition coordinate. `CurrentRepetition(G)` is admitted
in a rule whose scope binds `G` and refused in a rule at an enclosing group, `MVK_NO_WILDCARD` beside
an error field in the rule group and the class the error field places otherwise. That
is why the comparison's constant gate above is a claim about the rule's scope as much as about the
operand: the coordinate reads no cell either way, so an outer-scope row reports the binding class and
never the constant one (peer `kf451`, measured 2026-09-22). A name resolving to no group under a
declared root answers ahead of that gate with the entity class, and a path naming a field of a
group that passed it the field class, both measured from a root rule
([inbound](../../../docs/sources/inbound-handbacks.md#inbound-2026-09-27a-current-repetition)) and carried to the
addressed carrier unmeasured. A missing root and the plain-reference arm stay unmapped: no row
measures either. -/
def repetitionScopeDiagnostic? :
    NumericValidationElabError → Option KernelStaticDiagnostic
  | .currentRepetitionSource (.unknownGroup _) => some .invalidEntity
  | .currentRepetitionSource (.fieldNamedAsGroup _) => some .noFieldsAllowed
  | .currentRepetitionSource (.repeatableGroupRequiresAddress _) => some .noWildcard
  | .currentRepetitionSource (.unboundOperandLevel _ unbound) => unbound.diagnostic?
  | _ => none

/-- Project the measured DateRange-endpoint component class. The general temporal-source refusal
stays unmapped, because it also covers a declaration that is not temporal at all, which the Kernel
reports differently. -/
def dateRangeBoundPartDiagnostic? :
    NumericValidationElabError → Option KernelStaticDiagnostic
  | .dateRangeBoundPartNotExposed _ _ => some .wrongDateFormatForOp
  | _ => none

/-- Project only the exact reviewed direct-extractor diagnostic controls. The flat declaration
universe's non-temporal branch is the seven authorable kinds measured for `YearFromDate`; `UNKNOWN`
has no constructor here. Declared precision refuses all seven extractors before the format gate
(spec/05 §3, KF529). The format projection remains narrower: only complete-date `HoursFromTime`
is measured, so adjacent format refusals remain unmapped.

The **declared kind is not read**, and that is measured rather than assumed: the same
`MVK_WRONG_DATE_FORMAT_FOR_OP` comes back for a DATE-declared complete-date field and for a
TIME-declared one, so the component set alone selects the code
([checkpoint](../../../docs/sources/computation-placement-and-constant-probes.md#src-temporal-operand-family-is-the-formats-not-the-kinds)). -/
def temporalFieldPartDiagnostic? :
    NumericValidationElabError → Option KernelStaticDiagnostic
  | .temporalFieldPartPrecision _ _ => some .invalidDateType
  | .temporalFieldPartSourceNotTemporal _ (.date .year) => some .noDate
  | .temporalFieldPartNotExposed _ (.time .hour) _ components =>
      if components == TemporalComponents.fullDate then
        some .wrongDateFormatForOp
      else
        none
  | _ => none

end NumericValidationElabError

/-- Static field-admission policy for one resolved numeric comparison. Ordinary rules use exact-group or scope-bound reads; generated computation validation either retains the legacy nonrepeatable scope or carries a model-certified repeatable computation source. -/
inductive NumericOperandScope where
  | sameGroup
  | sameGroupAddressed
  | modelWideNonrepeatable
  | modelWideCheckedComputation
  deriving Repr, DecidableEq

/-- Whether one checked Number field is the model-owned nonrepeatable declaration in an exact ordinary validation group. -/
def FlatModel.admitsNumberInGroup (model : FlatModel) (rowGroup : GroupPath)
    (field : FlatNumberField) : Bool :=
  match model.lookupUniqueId field.id with
  | .ok declaration =>
      declaration.groupPath == rowGroup &&
        declaration.repeatableScope.isEmpty &&
        declaration.toNumberField? == some field
  | .error _ => false

private def FlatModel.admitsAddressedNumber (model : FlatModel)
    (rowGroup : GroupPath) (field : FlatNumberField) : Bool :=
  match model.lookupUniqueId field.id with
  | .ok declaration =>
      declaration.toNumberField? == some field &&
        declaration.repeatableScope.isPrefixOf
          (model.repeatableScopeForGroupPath rowGroup)
  | .error _ => false

private def FlatModel.admitsAddressedTemporal (model : FlatModel)
    (rowGroup : GroupPath) (field : FlatTemporalField) : Bool :=
  match model.lookupUniqueId field.id with
  | .ok declaration =>
      declaration.toTemporalField? == some field &&
        declaration.repeatableScope.isPrefixOf
          (model.repeatableScopeForGroupPath rowGroup)
  | .error _ => false

private def FlatModel.admitsTemporalInGroup (model : FlatModel)
    (rowGroup : GroupPath) (field : FlatTemporalField) : Bool :=
  match model.lookupUniqueId field.id with
  | .ok declaration =>
      declaration.groupPath == rowGroup &&
        declaration.repeatableScope.isEmpty &&
        declaration.toTemporalField? == some field
  | .error _ => false

private def FlatModel.admitsStringInGroup (model : FlatModel)
    (rowGroup : GroupPath) (field : FlatStringField) : Bool :=
  match model.lookupUniqueId field.id with
  | .ok declaration =>
      declaration.groupPath == rowGroup &&
        declaration.repeatableScope.isEmpty &&
        declaration.toStringValueField? == some field
  | .error _ => false

private def FlatModel.admitsAddressedString (model : FlatModel)
    (rowGroup : GroupPath) (field : FlatStringField) : Bool :=
  match model.lookupUniqueId field.id with
  | .ok declaration =>
      declaration.toStringValueField? == some field &&
        declaration.repeatableScope.isPrefixOf
          (model.repeatableScopeForGroupPath rowGroup)
  | .error _ => false

/-- Whether one checked Number field is a model-owned nonrepeatable declaration independent of an ordinary rule group. -/
def FlatModel.admitsNumberModelWide (model : FlatModel)
    (field : FlatNumberField) : Bool :=
  match model.lookupUniqueId field.id with
  | .ok declaration =>
      declaration.repeatableScope.isEmpty &&
        declaration.toNumberField? == some field
  | .error _ => false

private def FlatModel.admitsAddressedDateRange (model : FlatModel)
    (rowGroup : GroupPath) (field : FlatDateRangeField) : Bool :=
  match model.lookupUniqueId field.id with
  | .ok declaration =>
      declaration.policy.kind.surfaceKind == .dateRange &&
        declaration.repeatableScope.isPrefixOf
          (model.repeatableScopeForGroupPath rowGroup)
  | .error _ => false

private def FlatModel.admitsDateRangeInGroup (model : FlatModel)
    (rowGroup : GroupPath) (field : FlatDateRangeField) : Bool :=
  match model.lookupUniqueId field.id with
  | .ok declaration =>
      declaration.groupPath == rowGroup &&
        declaration.repeatableScope.isEmpty &&
        declaration.policy.kind.surfaceKind == .dateRange
  | .error _ => false

private def FlatModel.admitsTemporalModelWide (model : FlatModel)
    (field : FlatTemporalField) : Bool :=
  match model.lookupUniqueId field.id with
  | .ok declaration =>
      declaration.repeatableScope.isEmpty &&
        declaration.toTemporalField? == some field
  | .error _ => false

private def FlatModel.admitsStringModelWide (model : FlatModel)
    (field : FlatStringField) : Bool :=
  model.admitsStringValueField field

private def FlatModel.admitsFieldValueAsNumberInGroup (model : FlatModel)
    (rowGroup : GroupPath) (source : ResolvedFieldValueAsNumberSource) : Bool :=
  match model.lookupUniqueId source.fieldId with
  | .ok declaration =>
      declaration.groupPath == rowGroup &&
        model.admitsFieldValueAsNumberSource source
  | .error _ => false

private def FlatModel.admitsAddressedFieldValueAsNumber (model : FlatModel)
    (rowGroup : GroupPath) (source : ResolvedFieldValueAsNumberSource) : Bool :=
  match model.certifiedFieldValueAsNumberDeclaration? source with
  | some declaration =>
      declaration.repeatableScope.isPrefixOf
        (model.repeatableScopeForGroupPath rowGroup)
  | none => false

/-- Static numeric-scale summary shared by admission and checked surface resolution. -/
def numericValidationSummary (atom : NumericValidationAtom) :
    NumericScaleSummary :=
  atom.summary fun source => source.info.staticSummary

/-- Static admission for one scalar numeric-validation atom under the selected ordinary, addressed, or generated-computation scope. -/
@[no_expose] def NumericValidationAtom.admitted
    (model : FlatModel) (rowGroup : GroupPath) (scope : NumericOperandScope) :
    NumericValidationAtom → Bool
  | .field source =>
      match scope with
      | .sameGroup => model.admitsNumberInGroup rowGroup source
      | .sameGroupAddressed =>
          model.admitsAddressedNumber rowGroup source
      | .modelWideNonrepeatable | .modelWideCheckedComputation =>
          model.admitsNumberModelWide source
  | .baseYear year => model.baseYear == some year
  | .fixedCurrentRepetition reference => reference.scalarRepetitionWellFormedBool model
  | .boundCurrentRepetition source =>
      match scope with
      | .sameGroupAddressed =>
          source.wellFormedIn model (model.repeatableScopeForGroupPath rowGroup)
      | .sameGroup | .modelWideNonrepeatable | .modelWideCheckedComputation => false
  | .baseYearDatePart year _ _ => model.baseYear == some year
  | .temporalFieldPart source part format =>
      (match scope with
        | .sameGroup => model.admitsTemporalInGroup rowGroup source
        | .sameGroupAddressed =>
            model.admitsAddressedTemporal rowGroup source
        | .modelWideNonrepeatable | .modelWideCheckedComputation =>
            model.admitsTemporalModelWide source) &&
        model.admitsTemporalNumericPart source part format
  | .dateRangeBoundPart source _ part =>
      (match scope with
        | .sameGroup => model.admitsDateRangeInGroup rowGroup source
        | .sameGroupAddressed =>
            model.admitsAddressedDateRange rowGroup source
        | .modelWideNonrepeatable | .modelWideCheckedComputation =>
            model.nonrepeatableDateRangeSource source) &&
        model.exposesDateRangeBoundPart source part
  | .stringLength source =>
      match scope with
      | .sameGroup => model.admitsStringInGroup rowGroup source
      | .sameGroupAddressed =>
          model.admitsAddressedString rowGroup source
      | .modelWideNonrepeatable | .modelWideCheckedComputation =>
          model.admitsStringModelWide source
  | .stringRange source start finish =>
      validStringRange start finish &&
        match scope with
        | .sameGroup => model.admitsStringInGroup rowGroup source
        | .sameGroupAddressed =>
            model.admitsAddressedString rowGroup source
        | .modelWideNonrepeatable | .modelWideCheckedComputation =>
            model.admitsStringModelWide source
  | .fieldValueAsNumber source =>
      match scope with
      | .sameGroup => model.admitsFieldValueAsNumberInGroup rowGroup source
      | .sameGroupAddressed =>
          model.admitsAddressedFieldValueAsNumber rowGroup source
      | .modelWideNonrepeatable | .modelWideCheckedComputation =>
          model.admitsFieldValueAsNumberSource source
  | .dateDifference unit profile left right =>
      let admitted : ResolvedDateDifferenceOperand → Bool
        | .field source =>
            match scope with
            | .sameGroup => model.admitsTemporalInGroup rowGroup source
            | .sameGroupAddressed =>
                model.admitsAddressedTemporal rowGroup source
            | .modelWideNonrepeatable | .modelWideCheckedComputation =>
                model.admitsTemporalModelWide source
        | .literal source year profile => source.admittedIn model year profile
        | .baseYear year _ => model.baseYear == some year
        | .today profile => ModelZone.ConcreteProfile.ofId? model.timeZoneId == some profile
      ModelZone.ConcreteProfile.ofId? model.timeZoneId == some profile &&
        admitted left && admitted right &&
        unit.compatible model.hasBaseYear left.components right.components
  | .dateTimeDifference unit left right =>
      let admitted : FlatTemporalOperand → Bool
        | .fieldValue source =>
            unit.admittedBy source.components &&
              match scope with
              | .sameGroup => model.admitsTemporalInGroup rowGroup source
              | .sameGroupAddressed =>
                  model.admitsAddressedTemporal rowGroup source
              | .modelWideNonrepeatable | .modelWideCheckedComputation =>
                  model.admitsTemporalModelWide source
        | .nowValue => unit.admittedBy TemporalComponents.now
        | _ => false
      match left.dateTimeDifferenceComponents?,
          right.dateTimeDifferenceComponents? with
      | some leftComponents, some rightComponents =>
          admitted left && admitted right &&
            unit.compatible leftComponents rightComponents
      | _, _ => false
  | .dayDifference profile left right =>
      let admitted : ResolvedDateDifferenceOperand FlatTemporalField true → Bool
        | .field source =>
            (match scope with
              | .sameGroup => model.admitsTemporalInGroup rowGroup source
              | .sameGroupAddressed =>
                  model.admitsAddressedTemporal rowGroup source
              | .modelWideNonrepeatable | .modelWideCheckedComputation =>
                  model.admitsTemporalModelWide source) &&
              CalendarDayDifference.admittedBy source.components
        | .literal source year profile => source.admittedIn model year profile
        | .baseYear year _ => model.baseYear == some year
        | .today profile | .now profile _ => ModelZone.ConcreteProfile.ofId? model.timeZoneId == some profile
      ModelZone.ConcreteProfile.ofId? model.timeZoneId == some profile &&
        admitted left && admitted right &&
        CalendarDayDifference.yearCompatible model.hasBaseYear
          left.components right.components
  | .aggregate _ source =>
      source.hasMultipleFields && source.hasUniqueFields &&
        source.fields.all fun field =>
          match scope with
          | .sameGroup => model.admitsNumberInGroup rowGroup field
          | .sameGroupAddressed => false
          | .modelWideNonrepeatable | .modelWideCheckedComputation =>
              model.admitsNumberModelWide field
  | .filledGroupCount groups =>
      -- An addressed count needs one row-bound operand; a fixed group outside the row reads its sole
      -- instance beside it, as the computing row reads it (row `e-fx-tb` of the star-binding batch).
      (scope != .sameGroupAddressed ||
        groups.any (fun reference => !reference.boundRepeatableScope.isEmpty)) &&
        1 < groups.length &&
        !groups.any ResolvedGroupReference.isRoot &&
        (ResolvedGroupReferences.firstOverlap? groups).isNone &&
        ResolvedGroupReferences.wellFormedBool groups model rowGroup

def NumericComparison.wellFormedInBool
    (comparison : NumericComparison)
    (model : FlatModel) (rowGroup : GroupPath)
    (scope : NumericOperandScope) : Bool :=
  comparison.admittedWith (NumericValidationAtom.admitted model rowGroup scope) numericValidationSummary

def NumericComparison.wellFormedBool
    (comparison : NumericComparison)
    (model : FlatModel) (rowGroup : GroupPath) : Bool :=
  comparison.wellFormedInBool model rowGroup .sameGroup

def NumericComparison.WellFormedIn
    (comparison : NumericComparison)
    (model : FlatModel) (rowGroup : GroupPath)
    (scope : NumericOperandScope) : Prop :=
  comparison.wellFormedInBool model rowGroup scope = true

def NumericComparison.WellFormed
    (comparison : NumericComparison)
    (model : FlatModel) (rowGroup : GroupPath) : Prop :=
  comparison.wellFormedBool model rowGroup = true

/-- Check one standalone numeric operation without importing comparison-only data-dependency or cross-side scale rules. -/
def NumericValidationExpression.wellFormedInBool
    (expression : NumericValidationExpression)
    (model : FlatModel) (rowGroup : GroupPath)
    (scope : NumericOperandScope) : Bool :=
  expression.isAdmittedResolvedNumericOperation &&
    expression.allAtoms (NumericValidationAtom.admitted model rowGroup scope) &&
    expression.numericOperationAuthoringCheck == .accepted &&
    (expression.summary? numericValidationSummary).isSome

/-- A model-coherent standalone numeric operation whose existing arithmetic outcome can be consumed without fabricating a comparison. -/
structure CheckedNumericValidationExpression (model : FlatModel) where
  rowGroup : GroupPath
  operandScope : NumericOperandScope := .sameGroup
  core : NumericValidationExpression
  modelWellFormed : model.validate.isOk = true
  wellFormed :
    NumericValidationExpression.wellFormedInBool
      core model rowGroup operandScope = true

/-- A model-coherent numeric comparison produced only after every static stage succeeds. -/
structure CheckedNumericComparison (model : FlatModel) where
  rowGroup : GroupPath
  operandScope : NumericOperandScope := .sameGroup
  core : NumericComparison
  modelWellFormed : model.validate.isOk = true
  wellFormed : core.WellFormedIn model rowGroup operandScope

/-- Whether one resolved validation atom references a field ID. Context-free Base-Year sources contribute no reference; a fixed group count references every field in each counted subtree. -/
def NumericValidationAtom.referencesField (model : FlatModel) :
    NumericValidationAtom → FieldId → Bool
  | .field source, field => source.id == field
  | .fixedCurrentRepetition _, _ => false
  | .boundCurrentRepetition _, _ => false
  | .baseYear _, _ | .baseYearDatePart _ _ _, _ => false
  | .temporalFieldPart source _ _, field => source.id == field
  | .dateRangeBoundPart source _ _, field => source.id == field
  | .stringLength source, field => source.id == field
  | .stringRange source _ _, field => source.id == field
  | .fieldValueAsNumber source, field => source.fieldId == field
  | .dateDifference _ _ left right, field =>
      left.references field || right.references field
  | .dateTimeDifference _ left right, field =>
      left.dateTimeDifferenceReferences field ||
        right.dateTimeDifferenceReferences field
  | .dayDifference _ left right, field =>
      left.references field || right.references field
  | .aggregate _ source, field => source.referencesField field
  | .filledGroupCount groups, field =>
      groups.any fun group => group.referencesField model field

/-- The fields a numeric validation atom reads, for the atoms that name theirs; `none` for group counts,
whose group subtrees only the model lists. -/
def NumericValidationAtom.fieldIds? : NumericValidationAtom → Option (List FieldId)
  | .field source => some [source.id]
  | .temporalFieldPart source _ _ => some [source.id]
  | .dateRangeBoundPart source _ _ => some [source.id]
  | .stringLength source => some [source.id]
  | .stringRange source _ _ => some [source.id]
  | .fieldValueAsNumber source => some [source.fieldId]
  | .fixedCurrentRepetition _ | .boundCurrentRepetition _ | .baseYear _ | .baseYearDatePart _ _ _ => some []
  | .aggregate _ source => some (source.fields.map (·.id))
  | .dateDifference _ _ left right => some (left.fieldIds ++ right.fieldIds)
  | .dayDifference _ left right => some (left.fieldIds ++ right.fieldIds)
  | .dateTimeDifference _ left right => some ((left.fields ++ right.fields).map (·.id))
  | .filledGroupCount _ => none

theorem NumericValidationAtom.fieldIds?_agree (model : FlatModel) :
    FieldIdsAgree (NumericValidationAtom.referencesField model) NumericValidationAtom.fieldIds? := by
  intro atom ids listed field
  cases atom
  case dateDifference left right | dayDifference left right =>
    simp only [fieldIds?, Option.some.injEq] at listed; subst listed
    simp only [referencesField, List.contains_append, ResolvedDateDifferenceOperand.references_eq_fieldIds]
  case dateTimeDifference left right =>
    simp only [fieldIds?, Option.some.injEq] at listed; subst listed
    simp only [referencesField, FlatTemporalOperand.dateTimeDifferenceReferences, List.map_append,
      List.contains_append, any_beq_eq_contains_map]
  all_goals simp only [fieldIds?, Option.some.injEq, reduceCtorEq] at listed <;> subst listed <;>
    simp only [referencesField, ResolvedNumericAggregateFields.referencesField] <;> rw [Bool.eq_iff_iff] <;>
    simp only [beq_iff_eq, List.contains_cons, List.contains_nil, Bool.or_false, Bool.false_eq_true,
      List.any_eq_true, List.contains_iff_mem, List.mem_map]
  all_goals first | exact eq_comm | exact Iff.rfl

/-- Whether a `CurrentRepetition(G)` atom names a group `G` whose subtree holds `field`. It reads no
field, so `referencesField` and the message pointers omit it, but the Kernel's error-field reference
set counts it as a group operand naming `G`: reporting on a field in `G`'s subtree,
`FieldFilled(X) And CurrentRepetition(G) > 1` is admitted where `FieldFilled(X)` alone draws
`MVK_ERROR_FIELD_NOT_REFERENCED`
([checkpoint](../../../docs/sources/fc4b-nested-probes.md#src-current-repetition-reference)). -/
def NumericValidationAtom.currentRepetitionReaches (model : FlatModel) :
    NumericValidationAtom → FieldId → Bool
  | .fixedCurrentRepetition reference, field => reference.referencesField model field
  | .boundCurrentRepetition source, field =>
      ({ path := source.path, origin := .path } : ResolvedGroupReference).referencesField model field
  | _, _ => false

/-- Whether every field read by one resolved validation atom is relevant. -/
def NumericValidationAtom.allRelevant (atom : NumericValidationAtom)
    (isRelevant : FlatRelevance) : Bool :=
  match atom with
  | .field source => isRelevant source.id
  | .fixedCurrentRepetition _ => true
  | .boundCurrentRepetition _ => true
  | .baseYear _ | .baseYearDatePart _ _ _ => true
  | .temporalFieldPart source _ _ => isRelevant source.id
  | .dateRangeBoundPart source _ _ => isRelevant source.id
  | .stringLength source => isRelevant source.id
  | .stringRange source _ _ => isRelevant source.id
  | .fieldValueAsNumber source => isRelevant source.fieldId
  | .dateDifference _ _ left right =>
      let operandRelevant : ResolvedDateDifferenceOperand → Bool
        | .field source => isRelevant source.id
        | .baseYear _ _ | .literal _ _ _ | .today _ => true
      operandRelevant left && operandRelevant right
  | .dateTimeDifference _ left right =>
      left.fields.all (isRelevant ∘ FlatField.id) &&
        right.fields.all (isRelevant ∘ FlatField.id)
  | .dayDifference _ left right =>
      let operandRelevant : ResolvedDateDifferenceOperand FlatTemporalField true → Bool
        | .field source => isRelevant source.id
        | .baseYear _ _ | .literal _ _ _ | .today _ | .now _ _ => true
      operandRelevant left && operandRelevant right
  | .aggregate _ source => source.allRelevant isRelevant
  | .filledGroupCount _ => true

/-- Reference membership traverses both authored operands without erasing expression shape. -/
def NumericComparison.referencesField (comparison : NumericComparison)
    (model : FlatModel) (field : FieldId) : Bool :=
  comparison.left.anyAtom (·.referencesField model field) ||
    comparison.right.anyAtom (·.referencesField model field)

/-- Partial relevance covers every field atom across both operands. -/
def NumericComparison.allRelevant (comparison : NumericComparison)
    (isRelevant : FlatRelevance) : Bool :=
  comparison.left.allAtoms (·.allRelevant isRelevant) &&
    comparison.right.allAtoms (·.allRelevant isRelevant)

end A12Kernel
