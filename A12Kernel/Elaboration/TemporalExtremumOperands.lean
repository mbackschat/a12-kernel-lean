module

public import A12Kernel.Elaboration.Correlation
public import A12Kernel.Elaboration.Flat.Condition.SurfaceSupport
public import A12Kernel.Elaboration.Flat.Model
public import A12Kernel.Elaboration.FieldEntityList

@[expose] public section

/-! # A12Kernel.Elaboration.TemporalExtremumOperands — admission for `MinValue`/`MaxValue` over temporal operands

[`Semantics/DateAggregate.lean`](../Semantics/DateAggregate.lean) folds an already-resolved temporal
stream. Nothing built that stream from a model, so the extrema over the temporal operands the Kernel
admits could not be constructed at all. This module supplies the half of that which does **not**
depend on the unresolved value domain: which operand lists the Kernel accepts.

**The gate reads the format's component set, not the format string, and not the declared kind.** Two
DATE fields declared `yyyy-MM-dd` and `dd.MM.yyyy` carry the same components under different
spellings and are admitted; so are `yyyy-MM` beside `yyyyMM`, a DATE beside a DATE_FRAGMENT at
`yyyy`, and a TIME beside a DATE_TIME declared with the degenerate time-only format. Component sets
that genuinely differ are refused. The sibling `FieldValuesNotUnique` carrier is the one whose gate
really is the declared format **string**, and reading its rule onto the extrema rejects legal
models — the two are measured to differ, so neither is derived from the other.

**The family itself is chosen by the first operand, and that makes position semantic.** If the first
operand is temporal every later one must be too, and a Number or String there draws
`MVK_DATE_AND_NONDATE`; if the first is not temporal the list is the Number family's and its own
refusal, `MVK_NOT_SORTABLE`, is what the Kernel reports. So the *same two operands* in the other
order draw a different code, and an arm that keyed on the offending kind alone would be right in one
order and wrong in the other. The distinct count was already measured to select its class the same
way, so this is one mechanism across the entity-list operators rather than a rule of the extrema.

**The measured denominator of that rule is four operators and this module covers two.** The peer
enumerated `MinValue`, `MaxValue`, `Min` and `Max` reporting the same two codes in the same two
orders with a family-homogeneous control in both forms
([inbound](../../docs/sources/inbound-handbacks.md#inbound-2026-09-05b)). `Min`/`Max` are the **value-expression** pair
and a different operator from the field-list pair modelled here, so their agreement is coverage this
project does not hold rather than a consequence of it, and nothing below should be read as deciding
them ([SG23](../../docs/gaps/numeric-and-temporal.md)).

A declared **Base Year** supplies a missing year to a yearless operand before the comparison, which
is why `TemporalComponents.withBaseYear` is applied to both sides rather than tested as a special
case: a yearless `MM` then equals `yyyy-MM`, `MM-dd` equals a complete date, and both still differ
from a year-only operand, which is exactly the measured boundary.

Structure is delegated to the shared entity-list checker, so arity, the wildcard gate, and both
duplicate arms behave here exactly as they do for the sibling carriers, and a group or starred
operand is expressible; the component gate then reads a group's **expansion**, which is the extent
the Kernel's own gate reads.

**Every operand form the surface can express is admitted here**, each measured rather than inferred
from its neighbour. A `Having`-filtered star is an operand like any other, because the filter selects
rows while the gate reads fields. A star above a **nonrepeatable** terminal contributes its expansion
exactly as a starred repeatable group does. All three of this module's refusals of an operand *form*
turned out to be over-refusals against the Kernel, which is why none is left
([`LF152`](../../docs/LEAN-FINDINGS.md)).

Out of scope here, deliberately: the fold itself and therefore the value domain, and DATE_RANGE,
whose allowlisted `(format, separator)` pair the Kernel treats the same way but which this flat
model gives no component set to compare.
-/

namespace A12Kernel

/-- Static refusal of a temporal extremum's operand list. -/
inductive TemporalExtremumOperandElabError where
  /-- Two operands' component sets differ after the Base Year is supplied to both. -/
  | incompatibleComponents (path : List String)
      (found expected : TemporalComponents)
  /-- The list's **first** operand is not temporal, so it is not this family's list at all. **No class is claimed**: the extrema accept Number, whose operands the Number entity list owns, and that list draws its own code. -/
  | firstNotTemporal (path : List String) (actual : SurfaceScalarKind)
  /-- A **later** operand is not temporal after a temporal first one. This is the Kernel's own refusal, `MVK_DATE_AND_NONDATE`, and its text states the positional rule outright. -/
  | laterNotTemporal (path : List String) (actual : SurfaceScalarKind)
  /-- A group slot whose subtree declares no field, so no component set exists to agree on. Only
      `RuleGroup` in a rule declared at an empty repeatable group reaches this: the shared shape
      refuses an explicit empty starred group first, as `MVK_GROUP_IS_EMPTY`, and a fixed or
      presence group provably carries a field. No row measures the `RuleGroup` spelling. -/
  | groupExpansionEmpty (path : List String)
  /-- A **partially known** Date operand, which this operator admits only fully known. Measured on
      all three declared precisions at both extrema
      ([checkpoint](../../docs/sources/repeatable-temporal-computation-probes.md#src-partial-date-precision-operand-gate)). -/
  | partialDate (path : List String) (mode : TemporalPartialMode)
  /-- The shared entity-list checker's own refusal: arity, the wildcard gate, and both duplicate arms. It is delegated rather than restated, because those gates do not vary by carrier. -/
  | shape (error : FieldEntityShapeElabError)
  deriving Repr, DecidableEq

/-- One admitted temporal operand list for an extremum, carrying the component set every member
    agrees on once the Base Year has been supplied.

    The retained `components` is the **lifted** set, so a consumer reads the set the operands were
    actually compared on rather than any one declaration's. -/
structure CheckedTemporalExtremumOperands (model : FlatModel) where
  shape : CheckedFieldEntityShape model
  /-- The agreed component set, stored **supplemented** by the model Base Year — `withBaseYear` is
      applied to every declaration before they are compared, which is what makes a yearless operand
      agree with a year-bearing one at all.

      So this is not any single operand's declared set, and it must not be read as one. It is the
      right value for choosing the fold's element type, for selecting the component-omitting arm, and
      for a reader's own agreement check. It is the **wrong** value for deciding which components an
      operand's cell may contribute: masking against it would take a year from the cell of a
      declaration that names none, where the Kernel supplies the declared Base Year. A reader that
      masks asks the operand's own declaration instead ([`LF163`](../../docs/LEAN-FINDINGS.md)). -/
  components : TemporalComponents
  /-- The filter of each operand of `shape`, in the same order, present only at a filtered star this
      capsule could certify against that star's exact candidate and captured environments.

      Absence carries two meanings, told apart by the operand's own form rather than by this list.
      At any unfiltered form it means what it says: no filter. At a **filtered star** it means
      admitted but not foldable — the Kernel admits the operand
      ([checkpoint](../../docs/sources/static-admission-and-class-probes.md#src-filtered-star-temporal-carriers-and-binding-depth)),
      so refusing it here would re-introduce the over-refusal this gate was just corrected for, while
      folding an uncertified filter could select the wrong rows. The reader declines that operand
      instead, which is the one honest answer available.

      Certifying at admission rather than at read time is not a preference: an authored filter's
      legality is a static property, and the shared entity-list checker passes the filter through
      unelaborated, so nothing else in this capsule's path ever looks at it. -/
  filters : List (Option CorrelatedHaving)
  /-- Captured filter references use the target/rule binding environment, which can differ from
  the lexical declaring group (spec/08 §2); retaining it prevents rebinding a checked filter. -/
  filterBindingScope : List RepeatableLevel := []
  /-- One entry per operand. This is what keeps the two lists from drifting into a silent
      misalignment, where a filter would be applied to the wrong operand — the failure that makes an
      index-aligned side table worth a proof rather than a comment. -/
  filtersAligned : filters.length = shape.rest.length + 1

namespace TemporalExtremumOperands

/-- The component set a declaration contributes, or `none` when it is not temporal. DATE_RANGE is
    excluded here with every other non-temporal kind, and that exclusion is now **the Kernel's own
    verdict** rather than the representation limit an earlier comment claimed: the extrema refuse a
    DATE_RANGE operand outright with `MVK_NOT_SORTABLE`, in either operand position, and so do both
    distinct-count members with their own two codes
    ([checkpoint](../../docs/sources/group-list-and-capacity-probes.md#src-extrema-operand-family-is-positional)). So no component
    set is owed for it here, and none can be inferred later from an admission that does not exist. -/
def componentsOf? (declaration : FlatFieldDecl) : Option TemporalComponents :=
  match declaration.policy.kind with
  | .temporal _ components => some components
  | _ => none

/-- Every declaration one resolved operand contributes, in expansion order. A group slot contributes
    its recursive subtree, which is what the Kernel's own gate reads.

    A `Having`-filtered star contributes exactly what its unfiltered form does. The filter selects
    **rows**, never fields, so it cannot reach the component set of the field being read — and the
    Kernel agrees: the filtered star is admitted wherever the plain one is and draws the identical
    incompatibility against a differing set, in either operand position
    ([checkpoint](../../docs/sources/static-admission-and-class-probes.md#src-filtered-star-temporal-carriers-and-binding-depth)).
    No filter elaboration happens here because none is needed for this gate; the filter's own
    legality is the entity-list checker's business, delegated with every other shape gate. -/
private def operandDeclarations (model : FlatModel) :
    ResolvedFieldEntityOperand model →
      Except TemporalExtremumOperandElabError (List FlatFieldDecl)
  | .indexed source _ => pure [source.targetDeclaration]
  | .keyed source _ => pure source.declarations
  | .field declaration _ => pure [declaration]
  | .star source _ | .starHaving source _ _ => pure [source.declaration]
  | .group reference =>
      match model.groupSubtreeFields reference.path with
      | [] => throw (.groupExpansionEmpty reference.path)
      | fields => pure fields
  | .starredGroup source =>
      match model.groupSubtreeFields source.group.path with
      | [] => throw (.groupExpansionEmpty source.group.path)
      | fields => pure fields
  -- A star above a **nonrepeatable** terminal contributes its expansion exactly as a starred
  -- repeatable group does, and the Kernel admits it: the component gate refuses a differing set
  -- through it and admits the same set spelled otherwise, and its expansion fixes the leading class
  -- for later operands.
  | .starredGroupPresence source =>
      match model.groupSubtreeFields source.groupPath with
      | [] => throw (.groupExpansionEmpty source.groupPath)
      | fields => pure fields

/-- The authored filter of one operand, certified against that star's exact environments, or `none`.

    A certification failure is deliberately **not** a refusal. The Kernel admits the operand, so
    turning a filter this capsule cannot yet lower into a static refusal would over-reject a legal
    model — and the filter language is only partially covered here
    ([SG17](../../docs/SEMANTICS-GAPS.md#sg17--having-filter-leaf-and-connective-completion)), so
    that gap is expected rather than hypothetical. The cost lands on the fold, which declines the
    operand it cannot filter correctly. -/
private def certifiedFilter? (model : FlatModel) (declaringGroup bindingGroup : GroupPath) :
    ResolvedFieldEntityOperand model → Option CorrelatedHaving
  | .starHaving source having _ =>
      (elaborateStarHavingCore model declaringGroup source having bindingGroup).toOption.map
        (·.condition)
  | .indexed _ _ | .keyed _ _ | .field .. | .star .. | .group _ | .starredGroup _
  | .starredGroupPresence _ => none

/-- The lifted component set of one declaration, or the refusal its **position** earns. The two
    positions draw different Kernel codes and the caller alone knows which it is holding, so the
    position is a parameter here rather than a second function. -/
private def liftedComponentsOf (model : FlatModel) (isFirst : Bool)
    (declaration : FlatFieldDecl) :
    Except TemporalExtremumOperandElabError TemporalComponents :=
  match componentsOf? declaration with
  | none =>
      let kind := declaration.policy.kind.surfaceKind
      if isFirst then
        throw (.firstNotTemporal declaration.path kind)
      else
        throw (.laterNotTemporal declaration.path kind)
  | some components =>
      -- The precision gate sits **after** the temporal-kind one and before component agreement,
      -- because a partial declaration is a Date whose components are complete: reading components
      -- alone admits it, which is what this project used to do.
      match declaration.toTemporalTargetPolicy? with
      | some policy =>
          if policy.partialMode == .full then
            pure (components.withBaseYear model.baseYear.isSome)
          else
            throw (.partialDate declaration.path policy.partialMode)
      | none => pure (components.withBaseYear model.baseYear.isSome)

private def certifyAgainst (model : FlatModel) (expected : TemporalComponents) :
    List FlatFieldDecl → Except TemporalExtremumOperandElabError Unit
  | [] => pure ()
  | declaration :: rest => do
      let lifted ← liftedComponentsOf model false declaration
      if lifted == expected then
        certifyAgainst model expected rest
      else
        throw (.incompatibleComponents declaration.path lifted expected)

/-- Admit one authored temporal extremum operand list.

    Structure delegates to the shared entity-list checker, so arity, the wildcard gate, and both duplicate arms behave here exactly as they do for the sibling carriers and a group or starred operand is expressible. What this capsule owns is the component-set gate on top of it, applied to every declaration each operand contributes — for a group, its whole recursive expansion, which is the extent the Kernel's own gate reads.

    The **first** contributed declaration fixes the expected set. That is a reporting choice rather than a semantic one: every later declaration must equal it, so the admitted lists are the same whichever member is read first, and only the path named in a refusal depends on the order. -/
@[no_expose] def elaborate (model : FlatModel) [FlatModel.Validity model] (declaringGroup : GroupPath)
    (authored : SurfaceFieldEntitySource) (writtenGroup : GroupPath := declaringGroup)
    (boundScope : List RepeatableLevel := []) :
    Except TemporalExtremumOperandElabError
      (CheckedTemporalExtremumOperands model) := do
  let shape ←
    (elaborateFieldEntityShapeIn model declaringGroup boundScope authored (writtenGroup := writtenGroup)).mapError
      .shape
  let declarations ←
    (shape.first :: shape.rest).foldlM
      (fun accumulated operand => do
        pure (accumulated ++ (← operandDeclarations model operand)))
      ([] : List FlatFieldDecl)
  let filters :=
    (shape.first :: shape.rest).map (certifiedFilter? model declaringGroup writtenGroup)
  match declarations with
  | [] => throw (.groupExpansionEmpty [])
  | first :: rest =>
      let expected ← liftedComponentsOf model true first
      certifyAgainst model expected rest
      pure { shape, components := expected, filters
             filterBindingScope := model.repeatableScopeForGroupPath writtenGroup
             filtersAligned := by simp [filters] }

end TemporalExtremumOperands

namespace TemporalExtremumOperandElabError

/-- Two refusals carry a Kernel class, and they are told apart by operand **position** rather than by kind. A first non-temporal operand means the authored list is the Number family's, whose own list draws `MVK_NOT_SORTABLE`, so this arm claims nothing. An empty expansion claims nothing either, because the one spelling
that reaches it is unmeasured. -/
def diagnostic? : TemporalExtremumOperandElabError → Option KernelStaticDiagnostic
  | .incompatibleComponents _ _ _ => some .dateFormatsNotCompatible
  | .firstNotTemporal _ _ => none
  -- Every kind is measured in the later position now, across two models and both extremum operators
  -- ([checkpoint](../../docs/sources/static-admission-and-class-probes.md#src-later-position-class-is-total-and-presence-is-admitted)),
  -- so the projection no longer branches: the Kernel's generalizing message text turned out to be
  -- the rule. A `.temporal` operand never reaches this arm — a temporal later operand that disagrees
  -- is a component mismatch and carries its own class.
  | .laterNotTemporal _ _ => some .dateAndNonDate
  | .groupExpansionEmpty _ => none
  -- Measured, and it is the operand's declared **precision** rather than its components: a
  -- `dd.MM.yyyy` declaration carries the complete component set and is still refused when its
  -- `datePrecision` is any of the three optional ones.
  | .partialDate _ _ => some .partialDateNotAllowed
  | .shape error => error.diagnostic?

end TemporalExtremumOperandElabError

end A12Kernel
