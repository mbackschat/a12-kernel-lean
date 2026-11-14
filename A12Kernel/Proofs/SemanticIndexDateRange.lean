module

public import A12Kernel.Elaboration.SemanticIndexDateRange
public import A12Kernel.Proofs.DateRangeOverlapOperators
import all A12Kernel.Elaboration.SemanticIndexDateRange
import all A12Kernel.Proofs.DateRangeOverlapOperators
import all A12Kernel.Elaboration.DateRangeInput
import all A12Kernel.Elaboration.DateRangeBound

@[expose] public section

/-! # Keyed DateRange operand laws

The keyed read is deliberately not a second component account. These laws pin the two properties that
make that true: it factors through the same shared component clause the direct read uses, and its two
failure classes stay separated — an unresolvable lookup propagates while a wrong-kind selected cell
collapses the way a direct malformed read does.
-/

namespace A12Kernel

/-- The keyed read factors into the range projection followed by the shared component clause, so
emptiness, unavailability, and fillability follow from that clause's own laws rather than being
restated for this route. Together with `resolveDateRangeBoundNumericOperand_factors` this is what
makes the keyed and direct reads structurally unable to disagree about a reached observation. -/
theorem semanticIndexDateRangeBoundPart_resolve_factors
    (operation : CheckedSemanticIndexDateRangeBoundPart model)
    (preliminary : CheckedIndexPreliminary model) (keyRaw : RawFlatContext)
    (outer : Env) (phase : Phase) (observed : CellObservation DateRangeCellValue)
    (reached : operation.source.observePreliminaryRange preliminary keyRaw
      phase outer = .ok observed) :
    operation.resolvePreliminaryNumericOperand preliminary keyRaw outer phase =
      .ok (operation.part.fromDateRangeBoundObservation operation.bound
        observed) := by
  simp [CheckedSemanticIndexDateRangeBoundPart.resolvePreliminaryNumericOperand,
    reached]

/-- A lookup that could not be resolved at all keeps its own error, because a consumer must be able
to tell an unresolvable column from a resolved one that selected nothing. -/
theorem semanticIndexDateRangeBoundPart_resolve_context
    (operation : CheckedSemanticIndexDateRangeBoundPart model)
    (preliminary : CheckedIndexPreliminary model) (keyRaw : RawFlatContext)
    (outer : Env) (phase : Phase) (error : SemanticIndexContextError)
    (failed : operation.source.observePreliminaryRange preliminary keyRaw
      phase outer = .error (.context error)) :
    operation.resolvePreliminaryNumericOperand preliminary keyRaw outer phase =
      .error error := by
  simp [CheckedSemanticIndexDateRangeBoundPart.resolvePreliminaryNumericOperand,
    failed]

/-- A selected cell whose kind is not a DateRange collapses to formal unavailability rather than to
an error or a zero. The static gate makes it unreachable; this keeps a malformed checked document
from acquiring a value through the keyed route when it could not through the direct one. -/
theorem semanticIndexDateRangeBoundPart_resolve_wrongKind
    (operation : CheckedSemanticIndexDateRangeBoundPart model)
    (preliminary : CheckedIndexPreliminary model) (keyRaw : RawFlatContext)
    (outer : Env) (phase : Phase) (fault : DirectDateRangeFault)
    (failed : operation.source.observePreliminaryRange preliminary keyRaw
      phase outer = .error (.payload fault)) :
    operation.resolvePreliminaryNumericOperand preliminary keyRaw outer phase =
      .ok (.unknown .malformed) := by
  simp [CheckedSemanticIndexDateRangeBoundPart.resolvePreliminaryNumericOperand,
    failed]

/-- The keyed source carries the shared semantic-index certificate unchanged, so widening the index
field's kind reaches this operand without a second admission rule. -/
theorem checkedDateRangeSemanticIndex_index_unconstrained
    (checked : CheckedDateRangeSemanticIndexSource model) :
    model.admitsSemanticIndexDeclaration checked.group
        checked.indexDeclaration = true ∧
      (checked.group.indexField == some checked.indexDeclaration.id) = true :=
  ⟨checked.indexOwned, checked.indexDeclared⟩

/-- The certified component read carries its selected declaration's own exposure witness, so no
consumer can reach a component the policy does not expose. The witness uses the same policy-owned
set as the direct gate, including interpreted full-Date admission (spec/05 §8). -/
theorem checkedSemanticIndexDateRangeBoundPart_exposed
    (operation : CheckedSemanticIndexDateRangeBoundPart model) :
    operation.part.admittedBy model.hasBaseYear
      (operation.source.policy.endpointComponents operation.source.format) = true :=
  operation.componentExposed

/-- The keyed source's retained profile is the model's own certified profile for that declaration, so
no consumer can compare or extract against a profile the model does not declare. -/
theorem checkedDateRangeSemanticIndex_profile_owned
    (checked : CheckedDateRangeSemanticIndexSource model) :
    model.dateRangeSourceProfile checked.target =
      some (checked.targetDeclaration, checked.policy, checked.format) :=
  checked.targetAdmitted

/-- Stored equality reads each operand once and takes the direct carrier's own verdict over the two
retained identities in authored order, so the keyed pairing cannot describe a second equality. -/
theorem semanticIndexDateRangeEquality_evaluate_verdict
    (operation : CheckedSemanticIndexDateRangeEquality model)
    (preliminary : CheckedIndexPreliminary model) (keyRaw : RawFlatContext)
    (environment : Env) (keyed direct : CellObservation DateRangeCellValue)
    (keyedRead : operation.keyed.observePreliminaryRange preliminary keyRaw
      .validation environment = .ok keyed)
    (directRead : operation.direct.evaluateAt environment .validation
      preliminary.base = .ok direct) :
    (operation.evaluate preliminary keyRaw environment).map (·.verdict) =
      .ok (operation.comparison.evalDateRangeCellValues
        (if operation.keyedFirst then keyed else direct).asValidationSimpleOperand
        (if operation.keyedFirst then direct else keyed).asValidationSimpleOperand) := by
  simp [CheckedSemanticIndexDateRangeEquality.evaluate, keyedRead, directRead,
    Except.map, Except.mapError, bind, Except.bind, pure, Except.pure]

/-- The authored order is retained rather than normalized: swapping the flag swaps which observation
each side of the verdict receives. An Explain consumer therefore recovers the authored shape. -/
theorem semanticIndexDateRangeEquality_order_retained
    (operation : CheckedSemanticIndexDateRangeEquality model)
    (preliminary : CheckedIndexPreliminary model) (keyRaw : RawFlatContext)
    (environment : Env) (keyed direct : CellObservation DateRangeCellValue)
    (keyedRead : operation.keyed.observePreliminaryRange preliminary keyRaw
      .validation environment = .ok keyed)
    (directRead : operation.direct.evaluateAt environment .validation
      preliminary.base = .ok direct) :
    (operation.evaluate preliminary keyRaw environment).map
        (fun result => (result.left, result.right)) =
      .ok (if operation.keyedFirst then (keyed, direct) else (direct, keyed)) := by
  simp [CheckedSemanticIndexDateRangeEquality.evaluate, keyedRead, directRead,
    Except.map, Except.mapError, bind, Except.bind, pure, Except.pure]
  split <;> simp

/-- The two direct endpoint owners gate on complementary conditions, so one retained profile falls
into exactly one runtime domain under one model. This is the claim that licenses reading the keyed
endpoint's domain off its certificate instead of off which owner certified the operand. -/
theorem dateRangeSemanticIndex_domain_total (policy : DateRangeDeclarationPolicy)
    (format : DateRangeInputFormat) (baseYear : Option Int) :
    policy.supportsExactBound format baseYear = true ↔
      ¬ (policy.interpretationOfYear = none ∧ format.includesYear = false ∧ baseYear = none) := by
  cases interpretation : policy.interpretationOfYear <;> cases format <;> cases baseYear <;>
    simp [DateRangeDeclarationPolicy.supportsExactBound, interpretation,
      DateRangeInputFormat.supportsDirectBound, DateRangeInputFormat.includesYear]

/-- A keyed endpoint whose profile resolves to Dates never compares against a bare label. The static
gate does not establish this, so it fails closed rather than manufacturing a domain. -/
theorem semanticIndexDateRangeBoundComparison_exactAgainstYearless
    (operation : CheckedSemanticIndexDateRangeBoundComparison model)
    (preliminary : CheckedIndexPreliminary model) (keyRaw : RawFlatContext)
    (environment : Env) (direct : CheckedYearlessDateRangeBound model)
    (isYearless : operation.direct = .yearless direct)
    (isExact : operation.keyed.exactDomain = true)
    (range : CellObservation DateRangeCellValue)
    (reached : operation.keyed.observePreliminaryRange preliminary keyRaw
      .validation environment = .ok range) :
    operation.evaluate preliminary keyRaw environment =
      .error (.endpoint .mixedDomains) := by
  simp [CheckedSemanticIndexDateRangeBoundComparison.evaluate, reached,
    isYearless, isExact, Except.mapError, bind, Except.bind, throw,
    throwThe, MonadExceptOf.throw]

/-- And the other direction: a bare-label profile never acquires a resolved comparison from a direct
operand its own model could complete. -/
theorem semanticIndexDateRangeBoundComparison_yearlessAgainstExact
    (operation : CheckedSemanticIndexDateRangeBoundComparison model)
    (preliminary : CheckedIndexPreliminary model) (keyRaw : RawFlatContext)
    (environment : Env) (direct : CheckedDateRangeSourceBound model)
    (isExact : operation.direct = .exact direct)
    (isYearless : operation.keyed.exactDomain = false)
    (range : CellObservation DateRangeCellValue)
    (reached : operation.keyed.observePreliminaryRange preliminary keyRaw
      .validation environment = .ok range) :
    operation.evaluate preliminary keyRaw environment =
      .error (.endpoint .mixedDomains) := by
  simp [CheckedSemanticIndexDateRangeBoundComparison.evaluate, reached,
    isExact, isYearless, Except.mapError, bind, Except.bind, throw,
    throwThe, MonadExceptOf.throw]

/-- The certified pair retains its comparability witness, so no consumer can compare two endpoint
profiles the ordinary direct temporal rule refuses. -/
theorem semanticIndexDateRangeBoundComparison_admitted
    (operation : CheckedSemanticIndexDateRangeBoundComparison model) :
    operation.comparison.admitsFormats model.baseYear.isSome
      (operation.keyed.policy.endpointComponents operation.keyed.format) operation.direct.components = true :=
  operation.formatsAdmitted

/-- Both overlap operands carry the operator's own declaration certificates and satisfy its
uniform-year rule, so a keyed operand cannot reach a profile the operator refuses elsewhere. -/
theorem semanticIndexDateRangeOverlap_gates_owned
    (operation : CheckedSemanticIndexDateRangeOverlap model) :
    DateRangeFormat.ofPolicy? operation.keyedCanonical.policy =
        some operation.keyedCanonical.format ∧
      DateRangeFormat.ofPolicy? operation.directCanonical.policy =
        some operation.directCanonical.format ∧
      dateRangeProfileIncludesYear model operation.keyed.format =
        dateRangeProfileIncludesYear model operation.direct.format :=
  ⟨operation.keyedCanonical.formatOwned, operation.directCanonical.formatOwned,
    operation.yearClassUniform⟩

/-- An absent or formally unavailable keyed row suppresses the predicate rather than making it
unknown, whatever the direct operand holds. This is the measured empty rule reaching the keyed
operand through the shared slot projection, and it holds in either authored order. -/
theorem semanticIndexDateRangeOverlap_keyedSkipped_notFired
    (operation : CheckedSemanticIndexDateRangeOverlap model)
    (preliminary : CheckedIndexPreliminary model) (keyRaw : RawFlatContext)
    (environment : Env) (keyed : CellObservation DateRangeCellValue)
    (directObserved : CellObservation DateRangeCellValue)
    (directSlot : ResolvedDateRangeSlot)
    (keyedRead : operation.keyed.observePreliminaryRange preliminary keyRaw
      .validation environment = .ok keyed)
    (keyedSkips : dateRangeOverlapSlotOf
      { field := operation.keyed.target.id, path := [] } keyed = .ok .skipped)
    (directRead : operation.direct.evaluateAt environment .validation
      preliminary.base = .ok directObserved)
    (directProjects : dateRangeOverlapSlotOf
      { field := operation.direct.source.id, path := [] } directObserved =
        .ok directSlot) :
    operation.evaluate preliminary keyRaw environment = .ok .notFired := by
  simp [CheckedSemanticIndexDateRangeOverlap.evaluate, keyedRead, directRead,
    keyedSkips, directProjects, Except.mapError, bind, Except.bind, pure,
    Except.pure]
  split
  · exact (dateRangesOverlap_unfiltered_pair_oneSkipped directSlot).1
  · exact (dateRangesOverlap_unfiltered_pair_oneSkipped directSlot).2

/-- Two kept slots delegate to the operator's closed relation, so the keyed operand's truth is the
direct pair's and the authored order cannot change it. `keyedFirst` is therefore Explain-only here,
unlike the directional endpoint comparison where it decides the verdict. -/
theorem semanticIndexDateRangeOverlap_keptPair_delegates
    (operation : CheckedSemanticIndexDateRangeOverlap model)
    (preliminary : CheckedIndexPreliminary model) (keyRaw : RawFlatContext)
    (environment : Env) (keyed : CellObservation DateRangeCellValue)
    (directObserved : CellObservation DateRangeCellValue)
    (keyedRange directRange : ResolvedDateRange)
    (keyedRead : operation.keyed.observePreliminaryRange preliminary keyRaw
      .validation environment = .ok keyed)
    (keyedKeeps : dateRangeOverlapSlotOf
      { field := operation.keyed.target.id, path := [] } keyed =
        .ok (.kept keyedRange))
    (directRead : operation.direct.evaluateAt environment .validation
      preliminary.base = .ok directObserved)
    (directKeeps : dateRangeOverlapSlotOf
      { field := operation.direct.source.id, path := [] } directObserved =
        .ok (.kept directRange)) :
    operation.evaluate preliminary keyRaw environment =
      .ok (if keyedRange.overlaps directRange then .fired .value
        else .notFired) := by
  simp [CheckedSemanticIndexDateRangeOverlap.evaluate, keyedRead, directRead,
    keyedKeeps, directKeeps, Except.mapError, bind, Except.bind, pure,
    Except.pure]
  split <;>
    simp [dateRangesOverlap_unfiltered_operand_pair, dateRange_overlap_symmetric]

end A12Kernel
