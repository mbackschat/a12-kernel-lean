module

public import A12Kernel.Elaboration.DocumentComputationStep
public import A12Kernel.Elaboration.StringFirstFilledComputation
public import A12Kernel.Elaboration.AddressedEnumerationFirstFilledComputation
public import A12Kernel.Elaboration.SuppressedEnumerationFirstFilledComputation
import all A12Kernel.Elaboration.SuppressedEnumerationFirstFilledComputation
import all A12Kernel.Elaboration.AddressedEnumerationFirstFilledComputation

@[expose] public section

/-! # First-filled operations at one selected target instance

The alternative selector must decide before an operation reads any source (spec/09 §1).
Retain existing source/target certificates and per-instance evaluators so the same operation can
serve a standalone row step and a selected alternative without traversing unselected target rows.
-/

namespace A12Kernel

inductive CheckedFirstFilledAlternative (model : FlatModel) where
  | string (operation : CheckedStringFirstFilledComputation model)
  | fixedEnumeration (operation : CheckedEnumerationFirstFilledComputationOperation model)
      (declaration : FlatFieldDecl) (sameField : declaration.id = operation.target.field)
      (fixed : declaration.repeatableScope = [])
  | addressedEnumeration (operation : CheckedAddressedEnumerationFirstFilledComputation model)
  /-- A fixed or repeatable target whose preamble lifted the domain check. -/
  | suppressedEnumeration (operation : CheckedSuppressedEnumerationFirstFilledComputation model)
  | boolean (operation : CheckedBooleanFirstFilledComputation model)
  | time (operation : CheckedTimeFirstFilledComputation model)
  | dateTime (operation : CheckedDateTimeFirstFilledComputation model)
  | fullDate (operation : CheckedFullDateFirstFilledComputation model)
  | dateRange (operation : CheckedDateRangeFirstFilledComputation model)
  | directDateRange (operation : CheckedDateRangeFirstFilledDirectComputation model)

inductive FirstFilledAlternativeFault where
  | string (cause : StringFirstFilledComputationFault)
  | fixedEnumeration (cause : CheckedAddressingError)
  | enumeration (cause : AddressedEnumerationFirstFilledComputationFault)
  | site (cause : FirstFilledSiteFault)
  | dateTime (cause : DateTimeFirstFilledComputationFault)
  | fullDate (cause : FullDateFirstFilledComputationFault)
  | dateRange (cause : DateRangeFirstFilledComputationFault)
  | readBack (cause : DocumentComputationStepFault)
  deriving Repr, DecidableEq

namespace CheckedFirstFilledAlternative

def target : CheckedFirstFilledAlternative model → FlatFieldDecl
  | .string operation => operation.target
  | .fixedEnumeration _ declaration _ _ => declaration
  | .addressedEnumeration operation => operation.target.declaration
  | .suppressedEnumeration operation => operation.target
  | .boolean operation => operation.target
  | .time operation => operation.target
  | .dateTime operation => operation.target
  | .fullDate operation => operation.target
  | .dateRange operation => operation.target
  | .directDateRange operation => operation.targetDeclaration

def family : CheckedFirstFilledAlternative model → DocumentTargetFamily
  | .string _ => .string
  | .fixedEnumeration .. | .addressedEnumeration _ | .suppressedEnumeration _ => .enumeration
  | .boolean _ => .boolean
  | .time _ => .time
  | .dateTime _ => .dateTime
  | .fullDate _ => .fullDate
  | .dateRange _ | .directDateRange _ => .dateRange

def referencesWith : CheckedFirstFilledAlternative model → FieldId → (CorrelatedHaving → Bool) → Bool
  | .string operation => operation.referencesWith
  | .fixedEnumeration operation _ _ _ => operation.referencesWith
  | .addressedEnumeration operation => operation.source.referencesWith
  | .suppressedEnumeration operation => operation.referencesWith
  | .boolean operation => operation.referencesWith
  | .time operation => operation.referencesWith
  | .dateTime operation => operation.referencesWith
  | .fullDate operation => operation.referencesWith
  | .dateRange operation => operation.referencesWith
  | .directDateRange operation => fun field _ => operation.sources.any (·.direct.source.id == field)

/-- The fields `referencesWith` reads whatever the filters read, for the alternatives that list them: an
unlisted String or Enumeration alternative made planning test every model field per step (scaling guard,
2026-11-29). -/
def fieldIds? : CheckedFirstFilledAlternative model → Option (List FieldId)
  | .string operation => operation.fieldIds?
  | .fixedEnumeration operation _ _ _ => operation.source.fieldIds?
  | .addressedEnumeration operation => operation.source.fieldIds?
  | .suppressedEnumeration operation => operation.source.unfilteredFieldIds?
  | .boolean operation => operation.fieldIds?
  | .time operation => operation.fieldIds?
  | .dateTime operation => operation.fieldIds?
  | .fullDate operation => operation.fieldIds?
  | .dateRange operation => operation.fieldIds?
  | .directDateRange operation => some (operation.sources.map (·.direct.source.id))

theorem referencesWith_eq_fieldIds {alternative : CheckedFirstFilledAlternative model} {ids : List FieldId}
    (listed : alternative.fieldIds? = some ids) (field : FieldId) (filterReads : CorrelatedHaving → Bool) :
    alternative.referencesWith field filterReads = ids.contains field := by
  cases alternative <;> simp only [fieldIds?, reduceCtorEq] at listed
  case string operation => exact operation.referencesWith_eq_fieldIds listed field filterReads
  case fixedEnumeration operation _ _ _ => exact operation.source.referencesWith_eq_fieldIds listed field filterReads
  case addressedEnumeration operation => exact operation.source.referencesWith_eq_fieldIds listed field filterReads
  case suppressedEnumeration operation => exact operation.source.referencesField_eq_unfilteredFieldIds listed field _
  case boolean operation => exact operation.referencesWith_eq_fieldIds listed field filterReads
  case time operation => exact operation.referencesWith_eq_fieldIds listed field filterReads
  case dateTime operation => exact operation.referencesWith_eq_fieldIds listed field filterReads
  case fullDate operation => exact operation.referencesWith_eq_fieldIds listed field filterReads
  case dateRange operation => exact operation.referencesWith_eq_fieldIds listed field filterReads
  case directDateRange operation =>
    simp only [Option.some.injEq] at listed; subst listed
    exact any_beq_eq_contains_map operation.sources (·.direct.source.id) field

/-- `fieldIds?` widened to an alternative whose filtered stars' filters list their producers. -/
def filteredIds? (havingIds? : CorrelatedHaving → Option (List FieldId))
    : CheckedFirstFilledAlternative model → Option (List FieldId)
  | .string operation => operation.filteredIds? havingIds?
  | .fixedEnumeration operation _ _ _ => operation.source.filteredIds? havingIds?
  | .addressedEnumeration operation => operation.source.filteredIds? havingIds?
  | .boolean operation => operation.filteredIds? havingIds?
  | .time operation => operation.filteredIds? havingIds?
  | .dateTime operation => operation.filteredIds? havingIds?
  | .fullDate operation => operation.filteredIds? havingIds?
  | .dateRange operation => operation.filteredIds? havingIds?
  | alternative => alternative.fieldIds?

theorem referencesWith_eq_filteredIds {havingIds? : CorrelatedHaving → Option (List FieldId)}
    {alternative : CheckedFirstFilledAlternative model} {ids : List FieldId}
    (listed : alternative.filteredIds? havingIds? = some ids) (field : FieldId) (filterReads : CorrelatedHaving → Bool)
    (filterAgree : ∀ having havingIds, havingIds? having = some havingIds → filterReads having = havingIds.contains field) :
    alternative.referencesWith field filterReads = ids.contains field := by
  cases alternative
  case string operation => exact operation.referencesWith_eq_filteredIds listed field filterReads filterAgree
  case fixedEnumeration operation _ _ _ =>
    exact operation.source.referencesWith_eq_filteredIds listed field filterReads filterAgree
  case addressedEnumeration operation =>
    exact operation.source.referencesWith_eq_filteredIds listed field filterReads filterAgree
  case boolean operation => exact operation.referencesWith_eq_filteredIds listed field filterReads filterAgree
  case time operation => exact operation.referencesWith_eq_filteredIds listed field filterReads filterAgree
  case dateTime operation => exact operation.referencesWith_eq_filteredIds listed field filterReads filterAgree
  case fullDate operation => exact operation.referencesWith_eq_filteredIds listed field filterReads filterAgree
  case dateRange operation => exact operation.referencesWith_eq_filteredIds listed field filterReads filterAgree
  all_goals exact referencesWith_eq_fieldIds (by simpa only [filteredIds?] using listed) field filterReads

private def targetAddress (target : FlatFieldDecl) (environment : Env)
    (fault : EnvBindingError → FirstFilledAlternativeFault) : Except FirstFilledAlternativeFault CellAddr := do
  let path ← (environment.pathForScope target.repeatableScope).mapError fault
  pure { field := target.id, path }

private def isFilterValueFailure : FirstFilledAlternativeFault → Bool
  | .string (.source error) | .fixedEnumeration error | .enumeration (.source error) | .site (.source error)
  | .dateTime (.site (.source error)) | .fullDate (.site (.source error))
  | .dateRange (.site (.source error)) => error.isFilterValueFailure
  | _ => false

/-- A selected operation uses the current overlay and preserves target-local filter failure (spec/09). -/
@[no_expose] def evaluateAt (operation : CheckedFirstFilledAlternative model) (world : World)
    (patterns : PreparedFlatStringPatterns model compilePattern) (document : CheckedDocument model)
    (environment : Env) (columns : SemanticIndexColumnReader := document.resolveSemanticIndexColumnWith document.read) :
    Except FirstFilledAlternativeFault (DocumentTargetOutcome × CheckedCell) := do
  let result : Except FirstFilledAlternativeFault (DocumentTargetOutcome × CheckedCell) := do
    match operation with
    | .string operation =>
        let some matcher := patterns.targetMatcher? operation.targetField
          | throw (.string (.targetPatternUnavailable operation.targetField))
        let entry ← (operation.evaluateAt (world := some world) matcher document document.read environment columns).mapError .string
        pure (.string entry.outcome, ← (DocumentComputationReadBack.string entry.outcome).mapError .readBack)
    | .fixedEnumeration operation _ _ _ =>
        let selected ← (operation.source.evaluateCheckedDocumentWithRead (world := some world)
          document document.read environment columns).mapError .fixedEnumeration
        let outcome := selected.asComputationResult.asExactStringTargetOutcome
        pure (.enumeration outcome, DocumentComputationReadBack.enumeration operation.target.projection outcome)
    | .addressedEnumeration operation =>
        let entry ← (operation.evaluateAtWithRead (world := some world) document document.read environment columns).mapError .enumeration
        let outcome := entry.result.asExactStringTargetOutcome
        pure (.enumeration outcome, DocumentComputationReadBack.enumeration operation.target.projection outcome)
    | .suppressedEnumeration operation =>
        let outcome ← (operation.evaluateAtWithRead (world := some world) document document.read
          environment columns).mapError .string
        pure (.enumeration outcome, DocumentComputationReadBack.enumeration operation.projection outcome)
    | .boolean operation =>
        let address ← targetAddress operation.target environment (.site ∘ .targetEnvironment)
        let entry ← (operation.evaluateAt (world := some world) document document.read address environment columns).mapError .site
        pure (.boolean entry.result, DocumentComputationReadBack.boolean entry.result)
    | .time operation =>
        let address ← targetAddress operation.target environment (.site ∘ .targetEnvironment)
        let entry ← (operation.evaluateAt (world := some world) document document.read address environment columns).mapError .site
        pure (.time entry.outcome, ← (DocumentComputationReadBack.time model operation.targetField entry.outcome).mapError .readBack)
    | .dateTime operation =>
        let address ← targetAddress operation.target environment (.dateTime ∘ .site ∘ .targetEnvironment)
        let entry ← (operation.evaluateAt (world := some world) document document.read address environment columns).mapError .dateTime
        pure (.dateTime entry.outcome, ← (DocumentComputationReadBack.dateTime model operation.targetField entry.outcome).mapError .readBack)
    | .fullDate operation =>
        let address ← targetAddress operation.target environment (.fullDate ∘ .site ∘ .targetEnvironment)
        let entry ← (operation.evaluateAt (world := some world) document document.read address environment columns).mapError .fullDate
        pure (.fullDate entry.outcome, ← (DocumentComputationReadBack.dateConstant operation.targetPolicy entry.outcome).mapError .readBack)
    | .dateRange operation =>
        let address ← targetAddress operation.target environment (.dateRange ∘ .site ∘ .targetEnvironment)
        let entry ← (operation.evaluateAt (world := some world) document document.read address environment columns).mapError .dateRange
        let some policy := operation.target.toDateRangeDeclarationPolicy? | throw (.readBack .targetNotReadable)
        pure (.dateRange entry.outcome, ← (DocumentComputationReadBack.dateRange model policy entry.outcome).mapError .readBack)
    | .directDateRange operation =>
        let outcome ← (operation.execute document).mapError .dateRange
        pure (.dateRange outcome, ← (DocumentComputationReadBack.dateRange model operation.target.policy outcome).mapError .readBack)
  match result with
  | .error error =>
      if isFilterValueFailure error then
        pure (.valueError operation.family, DocumentComputationReadBack.poison)
      else throw error
  | result => result

end CheckedFirstFilledAlternative
end A12Kernel
