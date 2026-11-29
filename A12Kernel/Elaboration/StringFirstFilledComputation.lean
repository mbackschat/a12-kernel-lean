module

public import A12Kernel.Elaboration.ExactTokenComputationResult
public import A12Kernel.Elaboration.AddressedRepeatableTarget
public import A12Kernel.Elaboration.ComputationFormalInput
public import A12Kernel.Elaboration.StringComputation
public import A12Kernel.Elaboration.StringComputationRunApplication
public import A12Kernel.Elaboration.TokenEntityList
public import A12Kernel.Semantics.FirstFilledValue
public import A12Kernel.Semantics.FieldIdsOf
import all A12Kernel.Elaboration.TokenEntityList
import all A12Kernel.Elaboration.SelectedTokenEntity

public section

/-! # Ordinary String `FirstFilledValue` at a fixed or a repeatable target

One carrier serves both address classes. The source is the shared String/Enumeration entity list,
its shape asked against the target's group, so every repeatable level an operand leaves unstarred is
bound by the target's rows ([`spec/09`](../../spec/09-computations.md) §1). A fixed target runs once,
at its single instance, the empty environment; a repeatable one runs at every instantiated row of its
scope and clears an over-limit row. The scan is the kind-neutral computation walk
`scanComputationFirstFilledSelections`, here over token cells.

Placement stays split, as measured: a repeatable target must lie at or below the declaring group and
must not be an index field, while a fixed target is unrestricted until an operand derives iteration
([`spec/09`](../../spec/09-computations.md) §1).
-/

namespace A12Kernel


namespace CheckedTokenEntityOperand

/-- The declarations one slot reads: a field's, a star's, or every slot of a group's expansion. -/
def declarations : CheckedTokenEntityOperand model → List FlatFieldDecl
  | .field source => [source.declaration]
  | .star source => [source.source.declaration]
  | .selected source => source.slots.map (·.declaration)
  | .group source => source.slots.map (·.declaration)

/-- Resolve one reached slot at the scan's environment `outer`: a field read at it, a star's
in-capacity rows below it, filtered or not, or a selected/group extent in the shared walk's order. -/
def computationSelection (document : Document) (outer : Env)
    (read : Env → FieldId → CheckedCell)
    (world : Option World := none)
    (selectedRead : CheckedSelectedTokenEntity model → Except StarAddressingError (ResolvedValueListSide .token) :=
      fun source => .error (.unsupportedGroupOperand source.path))
    (filterStoredText : Env → FieldId → Option String := fun _ _ => none)
    (filterNumberText : Env → FieldId → Option String := fun _ _ => none) :
    CheckedTokenEntityOperand model →
      Except StarAddressingError (FirstFilledComputationSelection .token)
  | .selected source => (.side ·) <$> selectedRead source
  | .field source => pure (.cell (source.valueListCellAt .computation (read outer)))
  | .star source => do
      let resolved ← source.source.path.resolveInCapacity document outer
      let classify := source.valueListCellAt .computation read
      match source.filter with
      | none => pure (.rows resolved.environments resolved.domain.hasOpenTail classify)
      | some having => do
          let candidates ← model.filterEnvironmentsIn source.source.path
            document outer
          let read := model.filterRead document read
          pure (.filtered having.condition
            (({ read, world, storedText := filterStoredText, numberText := filterNumberText } : CorrelationContext).withModelComputationGroups model document) candidates
            resolved.domain.hasOpenTail (source.valueListCellAt .computation read))
  | .group source => (.side ·) <$> source.resolvedSideIn .computation document outer read

end CheckedTokenEntityOperand

inductive StringFirstFilledComputationElabError where
  | target (cause : ResolveError)
  /-- A repeatable target's placement, which the shared repeatable-target certificate owns. -/
  | placement (cause : AddressedRepeatableTargetElabError)
  | targetNotOrdinaryString (path : List String)
  | source (cause : TokenEntityElabError)
  | unsupportedSourceCarrier (path : List String)
  /-- A source naming the target itself. -/
  | targetSelfReference (path : List String)
  | declaringGroupInvalid (group : GroupPath)
  deriving Repr, DecidableEq

/-- Project the source's shape refusals, whose classes belong to the path rather than the carrier: an
unstarred level the target does not bind draws its class on every carrier measured, the String
`FirstFilledValue` computation among them
([checkpoint](../../docs/sources/group-list-and-capacity-probes.md#src-computation-star-binding-gate)),
and a source naming the target the target-read class, measured on this carrier
([checkpoint](../../docs/sources/diagnostic-class-vocabulary-and-sweeps.md#src-computation-self-read-sweep),
row `F01`). The other refusals are unmeasured here and claim no class. -/
def StringFirstFilledComputationElabError.diagnostic? :
    StringFirstFilledComputationElabError → Option KernelStaticDiagnostic
  | .source (.shape cause) => cause.diagnostic?
  | .targetSelfReference _ => some .errorReferenceToCalculatedField
  | .target _ | .placement _ | .targetNotOrdinaryString _ | .source _
  | .unsupportedSourceCarrier _ | .declaringGroupInvalid _ => none

/-- First-filled text results retain stored or category tokens across String/Enumeration sources;
the ordinary String target applies its own policy (spec/06 §B.1, spec/09 §1). A Custom source of any
type joins them, admitted beside an ordinary String (rows `c18` and `c19` of the
[fourth batch](../../evidence/kernel-30.8.1/captures/k22-static-s4-2026-10-24/custom-first-filled/)),
and so does a raw String, whose text the scan reads unvalidated (`rk1`, `rk2` and `rk6` of its
`raw-members` rows). -/
def FlatFieldDecl.isStringFirstFilledSource (declaration : FlatFieldDecl) : Bool :=
  declaration.isOrdinaryStringComputationCarrier || declaration.policy.kind == .enumeration ||
    (declaration.customType.isSome && declaration.stringValueMode == .evaluated) || declaration.isRawString

/-- One ordinary String target and a checked text entity list bound by that target's rows. -/
structure CheckedStringFirstFilledComputation (model : FlatModel) where
  private mk ::
  targetField : FieldId
  target : FlatFieldDecl
  targetOwned : model.lookupUniqueId targetField = .ok target
  source : CheckedTokenEntitySource model
  /-- The group the computation is declared in, which a fixed target need not lie in. -/
  declaringGroup : GroupPath
  declaringGroupValid : GroupPath.isValid declaringGroup = true
  /-- A repeatable target lies at or below the declaring group and is no index field. -/
  targetPlaced : (target.repeatableScope.isEmpty ||
    (GroupPath.isPrefixOf declaringGroup target.groupPath && !model.isIndexField targetField)) = true
  targetOrdinary : target.isOrdinaryStringComputationCarrier = true
  sourceSupported :
    source.operands.all (·.declarations.all (·.isStringFirstFilledSource)) = true
  excludesTarget : source.referencesField targetField (fun having _ => having.forbidsTarget targetField) = false

/-- Check the target's placement and carrier, then the source against the target's group. -/
def checkStringFirstFilledComputation
    (model : FlatModel) [FlatModel.Validity model] (declaringGroup : GroupPath) (targetField : FieldId)
    (authored : SurfaceTokenEntitySource) :
    Except StringFirstFilledComputationElabError (CheckedStringFirstFilledComputation model) := do
  match hOwned : model.lookupUniqueId targetField with
  | .error cause => throw (.target cause)
  | .ok target =>
    if !target.repeatableScope.isEmpty then
      discard <| (checkAddressedRepeatableTarget model declaringGroup targetField).mapError .placement
    if hTarget : target.isOrdinaryStringComputationCarrier = true then
      let source ← (elaborateTokenEntitySource model declaringGroup authored
          (fixedTargetGroup? := some target.groupPath) (admitRaw := true)).mapError .source
      if hSource : source.operands.all
          (·.declarations.all (·.isStringFirstFilledSource)) = true then
        if hExcludes : source.referencesField targetField (fun having _ => having.forbidsTarget targetField) = false then
          if hValid : GroupPath.isValid declaringGroup = true then
            if hPlaced : (target.repeatableScope.isEmpty || (GroupPath.isPrefixOf declaringGroup
                target.groupPath && !model.isIndexField targetField)) = true then
              pure {
                targetField, target, source, declaringGroup
                targetOwned := hOwned
                declaringGroupValid := hValid
                targetPlaced := hPlaced
                targetOrdinary := hTarget
                sourceSupported := hSource
                excludesTarget := hExcludes }
            -- The repeatable-target certificate above already refused every placement failing here.
            else throw (.placement (.targetOutsideDeclaringGroup target.path declaringGroup))
          else throw (.declaringGroupInvalid declaringGroup)
        else throw (.targetSelfReference target.path)
      else
        let other := ((source.operands.flatMap (·.declarations)).find?
          (!·.isStringFirstFilledSource)).getD target
        throw (.unsupportedSourceCarrier other.path)
    else throw (.targetNotOrdinaryString target.path)



inductive StringFirstFilledComputationFault where
  | targetPatternUnavailable (field : FieldId)
  | targetRows (cause : ActualRowEnvironmentError)
  | targetEnvironment (cause : EnvBindingError)
  | source (cause : StarAddressingError)
  deriving Repr, DecidableEq

/-- One target instance's outcome at its exact address before source-relative classification. -/
structure StringFirstFilledComputationOutcome where
  targetField : CellAddr
  outcome : StringTargetOutcome
  deriving Repr, DecidableEq

/-- One checked String first-filled result retaining its admitted operation. -/
structure StringFirstFilledComputationRunView (model : FlatModel) (ResidualMessage : Type) where
  private mk ::
  operation : CheckedStringFirstFilledComputation model
  string : StringComputationRunView ResidualMessage CellAddr

/-- The first filled token of `source` at one target instance's environment, as a computation reads its
members: a String first-filled target and a suppressed Enumeration one select alike and differ only in how
their target judges the token. -/
def CheckedTokenEntitySource.computationFirstFilledToken (source : CheckedTokenEntitySource model)
    (input : CheckedDocument model) (read : CellAddr → Except CheckedDocumentError CheckedCell)
    (environment : Env) (world : Option World := none) (columns : SemanticIndexColumnReader := input.resolveSemanticIndexColumnWith read) :
    Except StringFirstFilledComputationFault FirstFilledTokenResult := do
  let selected ← scanComputationFirstFilledSelections environment
    (fun
      | .calendarUnavailable => .unsupportedDateCalendar
      | .valueFailure => .temporalValueFailure
      | .worldUnavailable => .worldUnavailable
      | .typeValidityValueFailure => .typeValidityValueFailure
      | .stringExpressionUnavailable => .stringExpressionUnavailable
      | .storedTextUnavailable fieldId => .storedTextUnavailable fieldId
      | .groupUnavailable path => .unsupportedGroupOperand path)
      (·.computationSelection (world := world) (filterStoredText := input.storedTextWithRead read) input.readDocument environment (input.computationCellAt read)
        (selectedRead := fun source => source.sideWith .computation input.readDocument environment
          (input.computationCellAt read environment) (input.storedTextWithRead read environment) (input.computationCellAt read)
          columns |>.mapError (fun _ => .unsupportedGroupOperand source.path)))
      source.operands {}
    |>.mapError .source
  pure (match selected with
    | .inl _ => .noValue
    | .inr result => result.asToken)

/-- The fields a token slot reads whatever its filter reads, unless it is a filtered star. -/
def CheckedTokenEntityOperand.unfilteredFieldIds? : CheckedTokenEntityOperand model → Option (List FieldId)
  | .field source => some [source.operand.field.id]
  | .selected source => some (selectionFieldIds source.source)
  | .star source => if source.filter.isNone then some [source.operand.field.id] else none
  | .group source => some (source.slots.map (·.declaration.id))

theorem CheckedTokenEntityOperand.referencesField_eq_unfilteredFieldIds {operand : CheckedTokenEntityOperand model}
    {ids : List FieldId} (listed : operand.unfilteredFieldIds? = some ids) (field : FieldId)
    (filterReads : CorrelatedHaving → FieldId → Bool) : operand.referencesField field filterReads = ids.contains field := by
  cases operand with
  | field source =>
      simp only [unfilteredFieldIds?, Option.some.injEq] at listed; subst listed
      simp [referencesField, FieldId.beq_eq_decide_symm]
  | selected source =>
      simp only [unfilteredFieldIds?, Option.some.injEq] at listed; subst listed
      exact referencesField_eq_selectionFieldIds source.source field
  | star source =>
      simp only [unfilteredFieldIds?] at listed
      cases filtered : source.filter with
      | none =>
          simp only [filtered, Option.isNone_none, ↓reduceIte, Option.some.injEq] at listed; subst listed
          simp [referencesField, filtered, FieldId.beq_eq_decide_symm]
      | some _ => simp [filtered] at listed
  | group source =>
      simp only [unfilteredFieldIds?, Option.some.injEq] at listed; subst listed
      simp only [referencesField, CheckedTokenEntityGroup.referencesField]
      exact any_beq_eq_contains_map _ _ field

/-- The fields a token list reads whatever its filters read, where no slot is a filtered star. -/
def CheckedTokenEntitySource.unfilteredFieldIds? (source : CheckedTokenEntitySource model) : Option (List FieldId) :=
  fieldIdsOfAll? CheckedTokenEntityOperand.unfilteredFieldIds? source.operands

theorem CheckedTokenEntitySource.referencesField_eq_unfilteredFieldIds {source : CheckedTokenEntitySource model}
    {ids : List FieldId} (listed : source.unfilteredFieldIds? = some ids) (field : FieldId)
    (filterReads : CorrelatedHaving → FieldId → Bool) : source.referencesField field filterReads = ids.contains field :=
  any_eq_of_fieldIdsOfAll?_at field
    (fun _ _ operandListed => CheckedTokenEntityOperand.referencesField_eq_unfilteredFieldIds operandListed field
      filterReads) listed

/-- The fields a token slot reads, a filtered star's filter reads listed by `havingIds?`. -/
def CheckedTokenEntityOperand.fieldIdsWith? (havingIds? : CorrelatedHaving → Option (List FieldId)) :
    CheckedTokenEntityOperand model → Option (List FieldId)
  | .star source => match source.filter with
    | none => some [source.operand.field.id]
    | some having => (source.operand.field.id :: ·) <$> havingIds? having.condition
  | operand => operand.unfilteredFieldIds?

theorem CheckedTokenEntityOperand.referencesField_eq_fieldIdsWith (havingIds? : CorrelatedHaving → Option (List FieldId))
    {operand : CheckedTokenEntityOperand model} {ids : List FieldId} (listed : operand.fieldIdsWith? havingIds? = some ids)
    (field : FieldId) (filterReads : CorrelatedHaving → FieldId → Bool)
    (havingAgree : ∀ having havingIds, havingIds? having = some havingIds → filterReads having field = havingIds.contains field) :
    operand.referencesField field filterReads = ids.contains field := by
  cases operand
  case star source =>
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
  all_goals exact referencesField_eq_unfilteredFieldIds (by simpa only [fieldIdsWith?] using listed) field filterReads

/-- The fields a token list reads, its filters' reads listed by `havingIds?`. -/
def CheckedTokenEntitySource.fieldIdsWith? (source : CheckedTokenEntitySource model)
    (havingIds? : CorrelatedHaving → Option (List FieldId)) : Option (List FieldId) :=
  fieldIdsOfAll? (CheckedTokenEntityOperand.fieldIdsWith? havingIds?) source.operands

theorem CheckedTokenEntitySource.referencesField_eq_fieldIdsWith (havingIds? : CorrelatedHaving → Option (List FieldId))
    {source : CheckedTokenEntitySource model} {ids : List FieldId} (listed : source.fieldIdsWith? havingIds? = some ids)
    (field : FieldId) (filterReads : CorrelatedHaving → FieldId → Bool)
    (havingAgree : ∀ having havingIds, havingIds? having = some havingIds → filterReads having field = havingIds.contains field) :
    source.referencesField field filterReads = ids.contains field :=
  any_eq_of_fieldIdsOfAll?_at field
    (fun _ _ operandListed => CheckedTokenEntityOperand.referencesField_eq_fieldIdsWith havingIds? operandListed field
      filterReads havingAgree) listed

namespace CheckedStringFirstFilledComputation

def referencesWith (operation : CheckedStringFirstFilledComputation model) (field : FieldId)
    (filterReads : CorrelatedHaving → Bool) : Bool :=
  operation.source.referencesField field (fun having _ => filterReads having)

def referencesField (operation : CheckedStringFirstFilledComputation model) (field : FieldId) : Bool :=
  operation.referencesWith field (·.referencesField field)

/-- The fields `referencesWith` reads whatever the filters read, where its source lists them. -/
def fieldIds? (operation : CheckedStringFirstFilledComputation model) : Option (List FieldId) :=
  operation.source.unfilteredFieldIds?

theorem referencesWith_eq_fieldIds {operation : CheckedStringFirstFilledComputation model} {ids : List FieldId}
    (listed : operation.fieldIds? = some ids) (field : FieldId) (filterReads : CorrelatedHaving → Bool) :
    operation.referencesWith field filterReads = ids.contains field :=
  operation.source.referencesField_eq_unfilteredFieldIds listed field _

/-- `fieldIds?` widened to filtered stars whose filters list their producers: the list answers every
filter-reads test answering as those lists, the plan's read and producer tests among them. -/
def filteredIds? (operation : CheckedStringFirstFilledComputation model) : Option (List FieldId) :=
  operation.source.fieldIdsWith? CorrelatedHaving.producerIds?

theorem referencesWith_eq_filteredIds {operation : CheckedStringFirstFilledComputation model} {ids : List FieldId}
    (listed : operation.filteredIds? = some ids) (field : FieldId) (filterReads : CorrelatedHaving → Bool)
    (filterAgree : ∀ having havingIds, having.producerIds? = some havingIds → filterReads having = havingIds.contains field) :
    operation.referencesWith field filterReads = ids.contains field :=
  operation.source.referencesField_eq_fieldIdsWith _ listed field _ filterAgree

/-- Scan the source at one target instance's environment, then run the exact declaration-owned
String target policy and the target's prepared matcher. -/
def evaluateAt (operation : CheckedStringFirstFilledComputation model)
    (matcher : Option (String → Bool)) (input : CheckedDocument model)
    (read : CellAddr → Except CheckedDocumentError CheckedCell) (environment : Env)
    (world : Option World := none) (columns : SemanticIndexColumnReader := input.resolveSemanticIndexColumnWith read) :
    Except StringFirstFilledComputationFault StringFirstFilledComputationOutcome := do
  let targetPath ← environment.pathForScope operation.target.repeatableScope
    |>.mapError .targetEnvironment
  let result ← operation.source.computationFirstFilledToken input read environment world columns
  pure {
    targetField := { field := operation.targetField, path := targetPath }
    outcome := operation.target.stringPolicy.checkTargetWithPattern matcher
      result.asComputationResult.asStringStore }

/-- The no-value outcome an over-limit target row takes instead of a scan, at its exact address, so
the application projection clears it. -/
def clearedAt (operation : CheckedStringFirstFilledComputation model) (environment : Env) :
    Except StringFirstFilledComputationFault StringFirstFilledComputationOutcome := do
  let targetPath ← environment.pathForScope operation.target.repeatableScope
    |>.mapError .targetEnvironment
  pure { targetField := { field := operation.targetField, path := targetPath }, outcome := .noValue }

/-- Run at the fixed target's single instance, or at every instantiated row of a repeatable target's
scope with a clear at each over-limit row, through a caller-supplied exact-address view. -/
def executeWithMatcher (operation : CheckedStringFirstFilledComputation model)
    (matcher : Option (String → Bool)) (input : CheckedDocument model)
    (read : CellAddr → Except CheckedDocumentError CheckedCell)
    (world : Option World := none) :
    Except StringFirstFilledComputationFault (List StringFirstFilledComputationOutcome) :=
  input.computationTargetOutcomes operation.target.repeatableScope .targetRows operation.clearedAt
    (operation.evaluateAt (world := world) matcher input read)

/-- Run with the target's prepared matcher, which must be present before any instance runs. -/
def executeWithRead (operation : CheckedStringFirstFilledComputation model)
    (patterns : PreparedFlatStringPatterns model compilePattern) (input : CheckedDocument model)
    (read : CellAddr → Except CheckedDocumentError CheckedCell)
    (world : Option World := none) :
    Except StringFirstFilledComputationFault (List StringFirstFilledComputationOutcome) := do
  let matcher ← match patterns.targetMatcher? operation.targetField with
    | some matcher => pure matcher
    | none => throw (.targetPatternUnavailable operation.targetField)
  operation.executeWithMatcher (world := world) matcher input read

def execute (operation : CheckedStringFirstFilledComputation model)
    (patterns : PreparedFlatStringPatterns model compilePattern) (input : CheckedDocument model)
    (world : Option World := none) :
    Except StringFirstFilledComputationFault (List StringFirstFilledComputationOutcome) :=
  operation.executeWithRead (world := world) patterns input input.read

/-- Classify caller-view outcomes against the immutable source target at the same addresses. -/
def executeResultWithRead (operation : CheckedStringFirstFilledComputation model)
    (patterns : PreparedFlatStringPatterns model compilePattern) (input : CheckedDocument model)
    (read : CellAddr → Except CheckedDocumentError CheckedCell)
    (residualMessages : List ResidualMessage)
    (world : Option World := none) :
    Except StringFirstFilledComputationFault
      (StringFirstFilledComputationRunView model ResidualMessage) := do
  let outcomes ← operation.executeWithRead (world := world) patterns input read
  pure {
    operation
    string := StringComputationRunView.fromSourcedOutcomes residualMessages
      (outcomes.map fun entry => {
        targetField := entry.targetField
        outcome := entry.outcome
        source := input.sourceStringTargetStateAt entry.targetField }) }

def executeResult (operation : CheckedStringFirstFilledComputation model)
    (patterns : PreparedFlatStringPatterns model compilePattern) (input : CheckedDocument model)
    (residualMessages : List ResidualMessage)
    (world : Option World := none) :
    Except StringFirstFilledComputationFault
      (StringFirstFilledComputationRunView model ResidualMessage) :=
  operation.executeResultWithRead (world := world) patterns input input.read residualMessages

end CheckedStringFirstFilledComputation

namespace StringFirstFilledComputationRunView

/-- Apply retained exact-address actions to a separate same-model destination without reclassifying them. -/
def applyToChecked (view : StringFirstFilledComputationRunView model ResidualMessage)
    (destination : CheckedDocument model) :
    Except (StringComputationRunView.StringComputationRunApplicationError CellAddr)
      (StringComputationDestination CellAddr) :=
  view.string.applyTo destination.sourceStringTargetStateAt

end StringFirstFilledComputationRunView

/-- Failure while composing selected formal-input preparation with String `FirstFilledValue`. -/
inductive StringFirstFilledCheckedResultFault where
  | formalInput (cause : ComputationFormalInputPlanError)
  | preliminary (cause : CheckedIndexPreliminaryError)
  | execution (formalErrorsInOperands : List ComputationFormalInputFinding)
      (cause : StringFirstFilledComputationFault)
  | assembly (formalErrorsInOperands : List ComputationFormalInputFinding)
      (cause : ComputationReportAssemblyFault)
  deriving Repr, DecidableEq

namespace CheckedStringFirstFilledComputation

/-- Bind every source declaration and the computed target to the shared eager inventory. -/
def formalInputPlan (operation : CheckedStringFirstFilledComputation model) :
    Except ComputationFormalInputPlanError (CheckedComputationFormalInputPlan model) :=
  checkImplicitGuardFormalInputPlan model
    ((operation.source.operands.flatMap (·.declarations)).map (·.id)) [operation.targetField]

/-- Prepare the selected sources once, retain every eager finding, and run lazily through the
prepared read. -/
def executeResultWithFormalInputs (operation : CheckedStringFirstFilledComputation model)
    (patterns : PreparedFlatStringPatterns model compilePattern) (input : CheckedDocument model)
    (world : Option World := none) :
    Except StringFirstFilledCheckedResultFault
      (StringFirstFilledComputationRunView model ComputationFormalInputFinding) := do
  let plan ← operation.formalInputPlan |>.mapError .formalInput
  let prepared ← plan.prepare input |>.mapError .preliminary
  match operation.executeResultWithRead (world := world) patterns input prepared.preliminary.readComputation
      prepared.formalErrorsInOperands with
  | .error cause => .error (.execution prepared.formalErrorsInOperands cause)
  | .ok result =>
      (ComputationFormalInputFinding.assembleResult prepared.formalErrorsInOperands result)
        |>.mapError (.assembly prepared.formalErrorsInOperands)

end CheckedStringFirstFilledComputation

end A12Kernel
