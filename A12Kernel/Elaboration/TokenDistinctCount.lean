module

public import A12Kernel.Elaboration.NumericScale
public import A12Kernel.Elaboration.TokenEntityList
public import A12Kernel.Semantics.NumericAggregate

@[expose] public section

/-! # Checked String/Enumeration distinct counts

This consumer applies the common checked String/ordinary stored-Enumeration entity list to `NumberOfDifferentValues`. It owns all-rows partial relevance, aggregate filter skipping, integral result scale, and the distinct-count fold; token admission and classification stay in `TokenEntityList`.
-/

namespace A12Kernel

abbrev SurfaceTokenDistinctCountOperand := SurfaceTokenEntityOperand
abbrev SurfaceTokenDistinctCountSource := SurfaceTokenEntitySource
abbrev CheckedTokenDistinctField := CheckedTokenField
abbrev CheckedTokenDistinctStarSource := CheckedTokenStarSource
abbrev CheckedTokenDistinctOperand := CheckedTokenEntityOperand
abbrev CheckedTokenDistinctSource := CheckedTokenEntitySource
/-- This operator's own refusals beside the shared token list's.

    The two extra arms exist because the Kernel's classes here are **positional** and the shared
    error is not: `TokenEntityElabError.fieldKindMismatch` carries the offending operand's path but
    not the list's first operand, so a Number in first position and a Number in third produce
    indistinguishable values while drawing different Kernel codes. The authored shape still has the
    order, which is why these are detected before certification rather than projected after it. -/
inductive TokenDistinctCountElabError where
  | source (error : TokenEntityElabError)
  /-- A **later** operand outside the string family in a string-family-first list. The Kernel reports
      homogeneity from the first operand's family, so this is the string-family half of the pair
      whose Number-first half draws `MVK_NUMBER_AND_NON_NUMBER` at the Number consumer. -/
  | laterNonToken (path : List String) (actual : SurfaceScalarKind)
  /-- A leading operand outside the operator's kind domain; later nonmembers use the leading
      family's homogeneity code ([checkpoint](../../docs/sources/group-list-and-capacity-probes.md#src-distinct-count-first-operand-class)). -/
  | kindOutsideDomain (path : List String) (actual : SurfaceScalarKind)
  deriving Repr, DecidableEq

def firstDuplicateDirectTokenDistinctField? :=
  @firstDuplicateDirectTokenField?

/-- Whether this kind belongs to the string family for **this** operator. A Custom-declared field is
    an ordinary `.string` kind here and is admitted with the family, which is the opposite of the
    custom-type validity predicate's answer for the same declaration; one field kind, two operators,
    two answers ([checkpoint](../../docs/sources/static-admission-and-class-probes.md#src-distinct-count-operand-domain)). -/
private def isTokenFamilyKind : SurfaceScalarKind → Bool
  | .string | .enumeration => true
  | _ => false

/-- Whether this kind is outside the operator's admitted domain altogether. -/
private def isOutsideDistinctDomain : SurfaceScalarKind → Bool
  | .boolean | .confirm => true
  | _ => false

/-- Project this operator's positional classes from the authored order, before token certification
    collapses every kind failure into one unpositioned mismatch.

    Both tests read the **first** operand, and that is the measured shape rather than a convenience.
    The domain gate is a first-operand class: a Boolean leading draws it whatever follows, while
    `(Number, Boolean)` draws the ordinary Number homogeneity code, because once an admissible
    operand leads a Boolean is merely a non-member of its family
    ([checkpoint](../../docs/sources/group-list-and-capacity-probes.md#src-distinct-count-first-operand-class)). So a later slot is
    only ever tested for membership in the leading family, never re-tested against the domain.

    Group slots contribute their recursive declaration stream at their authored position; the
    swapped-order group pair at that checkpoint isolates this from direct-field order. This is only
    the diagnostic view: shape checking still sees the authored group for arity and wildcard rules.

    A first operand that is neither token-family nor outside the domain — a Number — means the list
    was never this overload's, so nothing is classed and the Number consumer owns it. -/
private def distinctPositionalError? (operands : List (ResolvedFieldEntityOperand model)) :
    Option TokenDistinctCountElabError :=
  let kinds := operands.flatMap fun operand =>
    operand.expansionDeclarations.map fun declaration =>
      (declaration.path, declaration.policy.kind.surfaceKind)
  match kinds with
  | (firstPath, firstKind) :: later =>
      if isOutsideDistinctDomain firstKind then
        some (.kindOutsideDomain firstPath firstKind)
      else if isTokenFamilyKind firstKind then
        (later.find? (fun entry => !isTokenFamilyKind entry.2)).map
          fun (path, actual) => .laterNonToken path actual
      else none
  | [] => none

/-- Resolve the shared shape, class this operator's positional refusals from the authored order, and
    otherwise certify through the common token list unchanged. -/
@[no_expose] def elaborateTokenDistinctCountSource (model : FlatModel) [FlatModel.Validity model]
    (declaringGroup : GroupPath) (authored : SurfaceTokenDistinctCountSource)
    (writtenGroup : GroupPath := declaringGroup) (fixedTargetGroup? : Option GroupPath := none)
    (bindingGroup? : Option GroupPath := none) :
    Except TokenDistinctCountElabError (CheckedTokenEntitySource model) := do
  let shape ← elaborateFieldEntityShapeIn model declaringGroup
      (bindingGroup?.map model.repeatableScopeForGroupPath |>.getD []) authored (writtenGroup := writtenGroup)
      (categoryGate := .aheadOfRepeat) (fixedTargetGroup? := fixedTargetGroup?)
      (groupReadScope := if bindingGroup?.isSome && fixedTargetGroup?.isNone then .ruleBound else .scalar)
    |>.mapError fun error => .source (.shape error)
  match distinctPositionalError? shape.operands with
  | some error => throw error
  | none =>
      certifyTokenEntityShape model declaringGroup shape
        ((bindingGroup?.or fixedTargetGroup?).getD writtenGroup) |>.mapError .source

namespace TokenDistinctCountElabError

/-- Project this operator's two positional classes and delegate every shared shape refusal. A token
    refusal that is not one of the two stays unmapped rather than borrowing a sibling's class. -/
def diagnostic? : TokenDistinctCountElabError → Option KernelStaticDiagnostic
  | .source (.shape error) => error.diagnostic?
  | .laterNonToken _ _ => some .stringEnumAndNonStringEnum
  | .kindOutsideDomain _ _ => some .onlyStringEnumNumberCmpDateAllowed
  -- The filter's class is the **filter's own**, measured identical across three structurally
  -- different wrapping carriers ([checkpoint](../../docs/sources/static-admission-and-class-probes.md#src-having-filter-comparison-and-scope-classes)),
  -- so it delegates here rather than being dropped. Only the filter half delegates: the shared
  -- token checker's **kind** classes were measured against a String-literal value list and this is
  -- a different operator with its own message vocabulary.
  | .source (.having error) => error.diagnostic?
  | .source _ => none

end TokenDistinctCountElabError

namespace CheckedTokenEntitySource

/-- `NumberOfDifferentValues` always has integral scale 0 and no literal-driven scale expansion. -/
def distinctScaleSummary (_checked : CheckedTokenEntitySource model) :
    NumericScaleSummary :=
  NumericScaleSummary.field 0

end CheckedTokenEntitySource

namespace CheckedTokenEntitySource

/-- Evaluate full validation in authored slot order. Every wildcard occurrence resolves independently, and the first unavailable reached cell stops before later topology or reads. -/
def evaluateDistinctValidation (checked : CheckedTokenEntitySource model)
    (document : Document) (outer : Env)
    (directRead : FieldId → CheckedCell)
    (starRead : Env → FieldId → CheckedCell)
    (world : Option World := none) :
    Except StarAddressingError NumericOperand := do
  match ← scanResolvedValueListOperands
      (state := ResolvedValueListSide .token) (terminal := NumericOperand)
      (fun operand => do
        pure (.inl (← operand.resolvedValidationSide (world := world) (traversalMode := .sparse) document outer
          directRead starRead)))
      (fun cause => .unknown cause)
      (fun accumulated _ side => accumulated.append side)
      checked.operands ResolvedValueListSide.empty with
  | .inl side => pure (evalDistinctCountAggregate side)
  | .inr result => pure result

/-- Count through the shared computation-phase token stream, preserving its filter poison and
in-capacity group/star extent. The distinct fold has no value-count-specific matching state. -/
def evaluateDistinctComputation (checked : CheckedTokenEntitySource model)
    (document : Document) (outer : Env) (directRead : FieldId → CheckedCell)
    (filterRead starRead : Env → FieldId → CheckedCell)
    (world : Option World := none)
    (selectedRead : CheckedSelectedTokenEntity model → Except StarAddressingError (ResolvedValueListSide .token) :=
      fun source => .error (.unsupportedGroupOperand source.path))
    (filterStoredText : Env → FieldId → Option String := fun _ _ => none)
    (filterNumberText : Env → FieldId → Option String := fun _ _ => none) :
    Except StarAddressingError NumericOperand := do
  match ← scanResolvedValueListOperands
      (state := ResolvedValueListSide .token) (terminal := NumericOperand)
      (fun operand => operand.resolvedComputationSide (world := world) document outer directRead filterRead starRead (selectedRead := selectedRead) (filterStoredText := filterStoredText) (filterNumberText := filterNumberText))
      (fun cause => .unknown cause) (fun accumulated _ side => accumulated.append side)
      checked.operands ResolvedValueListSide.empty with
  | .inl side => pure (evalDistinctCountAggregate side)
  | .inr result => pure result

/-- Evaluate full validation from the immutable checked document through the shared phase-resolved token sides. Consumer-specific first-unavailability stopping and distinct-token folding remain here. -/
def evaluateCheckedDocumentDistinctValidation
    (checked : CheckedTokenEntitySource model)
    (document : CheckedDocument model) (outer : Env)
    (world : Option World := none)
    (selected : SelectedIndexPreliminaries document := .direct document) :
    Except CheckedAddressingError NumericOperand := do
  match ← scanResolvedValueListOperands
      (state := ResolvedValueListSide .token) (terminal := NumericOperand)
      (fun operand => do
        pure (.inl (← operand.checkedValidationSide (world := world) (traversalMode := .sparse) document outer
          (inCapacity := true) (selected := selected))))
      (fun cause => .unknown cause)
      (fun accumulated _ side => accumulated.append side)
      checked.operands ResolvedValueListSide.empty with
  | .inl side => pure (evalDistinctCountAggregate side)
  | .inr result => pure result

/-- Partial validation skips a filtered rule before topology or reads. Otherwise direct slots require concrete relevance and every star requires wildcard/ancestor all-rows coverage. -/
def evaluatePartialDistinctValidation (checked : CheckedTokenEntitySource model)
    (document : Document) (outer : Env) (scope : ValidationRelevanceScope)
    (directRead : FieldId → CheckedCell)
    (starRead : Env → FieldId → CheckedCell) :
    Except StarAddressingError PartialValidationAggregateResult :=
  if checked.hasHaving then
    pure .skippedHaving
  else do
    match ← scanResolvedValueListOperands
        (state := ResolvedValueListSide .token)
        (terminal := PartialValidationAggregateResult)
        (fun operand => operand.resolvedPartialValidationSide document outer scope
          directRead starRead)
        (fun cause => .evaluated (.unknown cause))
        (fun accumulated _ side => accumulated.append side)
        checked.operands ResolvedValueListSide.empty with
    | .inl side => pure (.evaluated (evalDistinctCountAggregate side))
    | .inr result => pure result

end CheckedTokenEntitySource

end A12Kernel
