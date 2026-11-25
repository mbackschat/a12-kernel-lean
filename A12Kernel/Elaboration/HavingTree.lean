module

public import A12Kernel.Elaboration.HavingNumericAtom
public import A12Kernel.Elaboration.CorrelationSurface
public import A12Kernel.Elaboration.CorrelationWellFormed
public import A12Kernel.Elaboration.LiteralComparisonDiagnostic

@[expose] public section

/-! Route-independent filter-tree elaboration. Legacy and checked-star routes supply their own reference resolvers so shared connective and numeric admission stay identical. -/

namespace A12Kernel

private def SurfaceComparisonOp.toCorrelation : SurfaceComparisonOp → CorrelationComparisonOp
  | .equal => .equal
  | .notEqual => .notEqual
  | .less => .lessThan
  | .lessEqual => .lessEqual
  | .greater => .greaterThan
  | .greaterEqual => .greaterEqual

/-- The per-leaf reference resolvers one filter route supplies. They travel as a bundle because
    each route chooses all of them together, and a route that admits no String or presence leaf
    supplies a refusing resolver rather than a different combinator. -/
structure HavingLeafResolvers extends HavingNumericResolvers where
  /-- Whether the enclosing text suppresses the exact-scale warning, set by a
      `scaleWarningSuppressed` scope; it waives every `==`/`!=` scale gate below. -/
  suppressExactScaleWarning : Bool := false
  repetitionNotUnique : SurfaceHavingEntitySource → Option SurfaceHavingEntityOperand →
    Except CorrelationElabError Bool := fun _ _ => throw .disallowedConstructInFilter
  stringExpression : SurfaceComparisonOp → StringExpr SurfaceHavingSelectedOperand String → StringExpr SurfaceHavingSelectedOperand String →
    Except CorrelationElabError HavingStringComparison
  selectedComparison : SurfaceComparisonOp → SurfaceHavingSelectedOperand → SurfaceHavingSelectedOperand →
    Except CorrelationElabError HavingSelectedComparison
  boolean : SurfaceComparisonOp → SurfaceHavingStringRef → Bool → Except CorrelationElabError FlatComparison
  fields : SurfaceComparisonOp → SurfaceHavingStringRef → SurfaceHavingStringRef →
    Except CorrelationElabError (Option FlatComparison)

  temporalExpression : SurfaceComparisonOp → SurfaceHavingTemporalExpression → SurfaceHavingTemporalExpression →
    Except CorrelationElabError HavingTemporalComparison
  temporalDifference : TemporalOperationUnit → SurfaceHavingTemporalExpression → SurfaceHavingTemporalExpression → Except CorrelationElabError HavingNumericAtom
  temporalExpressionPart : TemporalNumericPart → SurfaceHavingTemporalExpression → Except CorrelationElabError HavingNumericAtom
  temporal : SurfaceComparisonOp → SurfaceHavingTemporalOperand → SurfaceHavingTemporalOperand →
    Except CorrelationElabError (Option (HavingOrigin × HavingOrigin × FlatComparison))
  string : SurfaceComparisonOp → SurfaceHavingStringRef → String →
    Except CorrelationElabError (EqualityOp × HavingStringRef)
  literalMembership : SurfaceHavingStringRef → Sum (List Int) (List String) →
    Except CorrelationElabError FlatLiteralMembership
  literalList : SurfaceHavingEntitySource → List String → Except CorrelationElabError HavingFieldValueList
  dateValidity : SurfaceHavingDateComponents → Except CorrelationElabError HavingConstructedDate
  dateRange : SurfaceHavingDateRangePredicate → Except CorrelationElabError HavingDateRangePredicate := fun _ => throw .stringLeafOutsideStarRoute
  uniqueness : SurfaceHavingEntitySource → Except CorrelationElabError HavingUniqueness
  fieldMembership : ComputationValueListOperator → SurfaceHavingEntitySource → SurfaceHavingEntitySource →
    Except CorrelationElabError HavingFieldValueList
  fieldFill : SurfaceHavingEntitySource → Except CorrelationElabError (List (HavingFieldListSlot HavingPresenceRef))
  groupPresence : HavingOrigin → SurfaceGroupReference → Except CorrelationElabError ComputationGroupOperand
  groupFill : GroupFillQuantifier → SurfaceHavingEntityOperand →
    List SurfaceHavingEntityOperand → Except CorrelationElabError (HavingGroupOperand × List HavingGroupOperand)
  stringPattern : HavingOrigin → SurfaceFieldPath → String →
    Except CorrelationElabError (HavingPresenceRef × CompiledStringPattern)
  typeValidity : HavingOrigin → SurfaceFieldPath → String → Except CorrelationElabError HavingPresenceRef
  presence : HavingOrigin → SurfaceFieldPath →
    Except CorrelationElabError HavingPresenceRef

/-- Both sides of an ordering comparison, a kind refusal carrying its partner's kind. A side whose
    read fails answers ahead of both kind gates, the left one first, so a left kind refusal meeting a
    right read failure raises the right's error. -/
private def orderingSides (left right : Except CorrelationElabError ResolvedHavingNumberRef) :
    Except CorrelationElabError (ResolvedHavingNumberRef × ResolvedHavingNumberRef) :=
  match left, right with
  | .ok leftResolved, .ok rightResolved => pure (leftResolved, rightResolved)
  | .error (.fieldNotNumber path actual), .ok _ =>
      throw (.orderingFieldNotNumber path actual .number)
  | .error (.fieldNotNumber path actual), .error (.fieldNotNumber _ partner) =>
      throw (.orderingFieldNotNumber path actual partner)
  | .error (.fieldNotNumber _ _), .error error => throw error
  | .error error, _ => throw error
  | .ok _, .error (.fieldNotNumber path actual) =>
      throw (.orderingFieldNotNumber path actual .number)
  | .ok _, .error error => throw error

/-- Resolve one authored numeric atom of a set expression, a filter's or a `SumOfTerms` term. -/
def HavingLeafResolvers.resolveNumericAtom (resolvers : HavingLeafResolvers)
    (atom : SurfaceHavingNumericAtom) : Except CorrelationElabError HavingNumericAtom :=
  let general := resolvers.toHavingNumericResolvers.resolveWith atom
    (fun unit left right _ _ => resolvers.temporalDifference unit left right)
    (fun part source _ => resolvers.temporalExpressionPart part source)
  match atom with
  -- An unreached range bound faults when read, which only the temporal route carries
  -- (src-fc2b-base-year-bound-routes).
  | .baseYearDatePart (.range endpoint) part =>
      if resolvers.baseYearFaults (.range endpoint) then
        resolvers.temporalExpressionPart (.date part) (.baseYearBound endpoint)
      else general
  | _ => general

/-- Resolve every atom of one authored numeric expression modelled as a set expression, keeping
its shape; admission of the whole operation belongs to the consumer. -/
def elaborateHavingNumericTermWith (resolvers : HavingLeafResolvers)
    (term : AuthoredNumericExpr SurfaceHavingNumericAtom) :
    Except CorrelationElabError (AuthoredNumericExpr HavingNumericAtom) :=
  term.mapM resolvers.resolveNumericAtom

private def elaborateHavingNumericExpression (resolvers : HavingLeafResolvers)
    (op : NumericValidationOp) (left right : AuthoredNumericExpr SurfaceHavingNumericAtom) :
    Except CorrelationElabError CorrelatedHaving := do
  let leftCore ← elaborateHavingNumericTermWith resolvers left
  let rightCore ← elaborateHavingNumericTermWith resolvers right
  if leftCore.isImmediateLiteral && rightCore.isImmediateLiteral then
    throw .constantNumericComparison
  let comparison : NumericComparisonOf HavingNumericAtom :=
    { op := op, left := leftCore, right := rightCore
      suppressExactScaleWarning := resolvers.suppressExactScaleWarning }
  if !comparison.havingAdmitted (fun _ => true) then
    throw .numericExpressionUnsupported
  pure (.leaf (.numeric comparison))

private def elaborateHavingNumeric (resolvers : HavingLeafResolvers)
    (op : SurfaceComparisonOp) (left right : AuthoredNumericExpr SurfaceHavingNumericAtom) :
    Except CorrelationElabError CorrelatedHaving := do
  match left, right with
  | .atom (.field left), .atom (.field right) => do
      let coreOp := op.toCorrelation
      let resolve (reference : SurfaceHavingNumberRef) :=
        resolvers.number reference.origin reference.field
      let (leftResolved, rightResolved) ← match coreOp with
        | .lessThan | .lessEqual | .greaterThan | .greaterEqual =>
            orderingSides (resolve left) (resolve right)
        | .equal | .notEqual => do
            let side (reference : SurfaceHavingNumberRef) :=
              (resolve reference).mapError fun
                | .fieldNotNumber path actual => .equalityFieldNotNumber path actual
                | error => error
            pure (← side left, ← side right)
      if !resolvers.suppressExactScaleWarning &&
          !coreOp.acceptsScales leftResolved.core.field rightResolved.core.field then
        throw (.equalityScaleMismatch
          leftResolved.declaration.path leftResolved.core.field.info.scale
          rightResolved.declaration.path rightResolved.core.field.info.scale)
      pure (.leaf (.numeric
        { op := .ordinary coreOp.toNumeric
          left := .atom (.field leftResolved.core)
          right := .atom (.field rightResolved.core)
          suppressExactScaleWarning := resolvers.suppressExactScaleWarning }))
  | .atom (.field reference), .literal literal
  | .literal literal, .atom (.field reference) => do
      let coreOp := op.toCorrelation
      let resolved ← (resolvers.number reference.origin reference.field).mapError fun
        | .fieldNotNumber path actual =>
            match coreOp with
            | .equal | .notEqual => .literalEqualityFieldNotNumber path actual
            | _ => .orderingFieldNotNumber path actual .number
        | error => error
      if !resolvers.suppressExactScaleWarning && !coreOp.acceptsLiteralScale resolved.core.field literal then
        throw (.literalScaleMismatch resolved.declaration.path resolved.core.field.info.scale
          literal.authoredScale)
      pure (.leaf (.numeric
        { op := .ordinary coreOp.toNumeric
          left := left.map (fun _ => .field resolved.core)
          right := right.map (fun _ => .field resolved.core)
          suppressExactScaleWarning := resolvers.suppressExactScaleWarning }))
  | .atom (.repetition left), .atom (.repetition right) => do
      let coreOp := op.toCorrelation
      pure (.compareRepetitions coreOp
        (← resolvers.repetition left.origin left.group)
        (← resolvers.repetition right.origin right.group))
  | _, _ => elaborateHavingNumericExpression resolvers (.ordinary op.toCorrelation.toNumeric) left right

@[no_expose] def elaborateHavingCoreWith (resolvers : HavingLeafResolvers) :
    SurfaceCorrelatedHaving → Except CorrelationElabError CorrelatedHaving
  | .customCondition _ | .repetitionNotUnique _ _ => throw .disallowedConstructInFilter
  | .compareStringExpression op left right =>
      (fun comparison => .leaf (.stringExpression comparison)) <$> resolvers.stringExpression op left right
  | .compareSelected op left right =>
      (fun comparison => .leaf (.selectedComparison comparison)) <$> resolvers.selectedComparison op left right
  | .compareBoolean op reference expected => do
      pure (.leaf (.simpleComparison reference.origin .inner (← resolvers.boolean op reference expected)))
  | .compareTemporalExpression op left right => (fun comparison => .leaf (.temporalExpression comparison)) <$> resolvers.temporalExpression op left right
  | .compareTemporal op left right => do
      match ← resolvers.temporal op left right with
      | some (leftOrigin, rightOrigin, comparison) =>
          pure (.leaf (.simpleComparison leftOrigin rightOrigin comparison))
      | none =>
          let rec numeric : SurfaceHavingTemporalOperand → Except CorrelationElabError (AuthoredNumericExpr SurfaceHavingNumericAtom)
            | .field reference => pure (.atom (.field { origin := reference.origin, field := reference.field }))
            | .constant (.baseYear .direct) => pure (.atom .baseYear)
            | .grouped source => .group <$> numeric source
            | _ => throw .incoherentCore
          elaborateHavingNumeric resolvers op (← numeric left) (← numeric right)
  | .compareFields op left right => do
      match ← resolvers.fields op left right with
      | some comparison => pure (.leaf (.simpleComparison left.origin right.origin comparison))
      | none =>
          if left.projectionRef != .stored || right.projectionRef != .stored then
            throw .stringLeafOutsideStarRoute
          else
            elaborateHavingNumeric resolvers op
              (.atom (.field { origin := left.origin, field := left.field }))
              (.atom (.field { origin := right.origin, field := right.field }))
  | .numeric op left right => elaborateHavingNumeric resolvers op left right
  | .tolerance range left right => elaborateHavingNumericExpression resolvers (.tolerance range) left right
  | .compareStrings op reference expected => do
      let (equality, source) ← resolvers.string op reference expected
      pure (.compareStringLiteral equality source expected)
  | .literalMembership operator reference values => do
      pure (.leaf (.literalMembership reference.origin operator (← resolvers.literalMembership reference values)))
  | .literalList quantifier subjects values => do
      pure (.leaf (.fieldMembership (.quantified quantifier) (← resolvers.literalList subjects values)))
  | .dateValidity operation source => (.leaf ∘ CorrelatedHavingLeaf.dateValidity operation) <$> resolvers.dateValidity source
  | .dateRange source => (.leaf ∘ CorrelatedHavingLeaf.dateRange) <$> resolvers.dateRange source
  | .uniqueness source => (.leaf ∘ CorrelatedHavingLeaf.uniqueness) <$> resolvers.uniqueness source
  | .fieldMembership operator subjects members => do
      pure (.leaf (.fieldMembership operator (← resolvers.fieldMembership operator subjects members)))
  | .fieldFill operator source => do
      pure (.leaf (.fieldFill operator (← resolvers.fieldFill source)))
  | .presence polarity reference => do
      pure (.presence polarity
        (← resolvers.presence reference.origin reference.field))
  | .stringPattern operation reference source => do
      let (reference, compiled) ← resolvers.stringPattern reference.origin reference.field source
      pure (.leaf (.stringPattern operation reference compiled))
  | .typeValidity operation reference name => do
      pure (.leaf (.typeValidity operation (← resolvers.typeValidity reference.origin reference.field name) name))
  | .groupPresence operator origin reference => do
      pure (.leaf (.groupPresence operator origin (← resolvers.groupPresence origin reference)))
  | .groupFill operator first rest => do
      let (first, rest) ← resolvers.groupFill operator first rest
      pure (.leaf (.groupFill operator first rest))
  | .and left right => do
      pure (.and (← elaborateHavingCoreWith resolvers left)
        (← elaborateHavingCoreWith resolvers right))
  | .or left right => do
      pure (.or (← elaborateHavingCoreWith resolvers left)
        (← elaborateHavingCoreWith resolvers right))
  | .scaleWarningSuppressed body =>
      elaborateHavingCoreWith { resolvers with suppressExactScaleWarning := true } body

/-- The forbidden-construct branch retains checked siblings only for the filter's iteration gate;
it has no executable body. The construct gate follows body and iteration checks (spec/07 §3). -/
inductive HavingBodyAdmission where
  | ordinary (body : CorrelatedHaving)
  | forbidden (ownIteration : Bool) (siblings : List CorrelatedHaving)

namespace HavingBodyAdmission

private def fragments : HavingBodyAdmission → List CorrelatedHaving
  | .ordinary body => [body]
  | .forbidden _ siblings => siblings

private def ownIteration : HavingBodyAdmission → Bool
  | .ordinary _ => false
  | .forbidden iterates _ => iterates

@[no_expose] def combine (join : CorrelatedHaving → CorrelatedHaving → CorrelatedHaving)
    (left right : HavingBodyAdmission) : HavingBodyAdmission :=
  match left, right with
  | .ordinary left, .ordinary right => .ordinary (join left right)
  | _, _ => .forbidden (left.ownIteration || right.ownIteration) (left.fragments ++ right.fragments)

def toCore (reachesIteration : CorrelatedHaving → Bool) :
    HavingBodyAdmission → Except CorrelationElabError CorrelatedHaving
  | .ordinary body => .ok body
  | .forbidden iterates siblings =>
      .error (if iterates || siblings.any reachesIteration then .disallowedConstructInFilter else .missingInner)

end HavingBodyAdmission

/-- Complete all ordinary body checks before deciding a forbidden construct's enclosing filter gates.
No callback is invoked or executable custom leaf manufactured for a forbidden filter. -/
def elaborateHavingBodyWith (resolvers : HavingLeafResolvers) :
    SurfaceCorrelatedHaving → Except CorrelationElabError HavingBodyAdmission
  | .customCondition _ => pure (.forbidden false [])
  | .repetitionNotUnique keys scope => do
      pure (.forbidden (← resolvers.repetitionNotUnique keys scope) [])
  | .and left right => do
      pure (HavingBodyAdmission.combine .and (← elaborateHavingBodyWith resolvers left)
        (← elaborateHavingBodyWith resolvers right))
  | .or left right => do
      pure (HavingBodyAdmission.combine .or (← elaborateHavingBodyWith resolvers left)
        (← elaborateHavingBodyWith resolvers right))
  | .scaleWarningSuppressed body =>
      elaborateHavingBodyWith { resolvers with suppressExactScaleWarning := true } body
  | source => HavingBodyAdmission.ordinary <$> elaborateHavingCoreWith resolvers source

end A12Kernel
