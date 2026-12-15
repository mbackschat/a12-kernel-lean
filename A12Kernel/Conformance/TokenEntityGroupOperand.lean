module

public import A12Kernel.Elaboration.TokenFirstFilledValue
public meta import A12Kernel.Elaboration.TokenFirstFilledValue
public import A12Kernel.Elaboration.TokenEntityValueList
public meta import A12Kernel.Elaboration.TokenEntityValueList
public import A12Kernel.Elaboration.TokenValuesNotUnique
public meta import A12Kernel.Elaboration.TokenValuesNotUnique
public import A12Kernel.Elaboration.ValidationCondition.Reference
public meta import A12Kernel.Elaboration.ValidationCondition.Reference

@[expose] public section

/-! # A12Kernel.Conformance.TokenEntityGroupOperand — the token carrier's group slot

The shared entity-list gates over a group operand are locked once, on the Number carrier, in
[`FieldEntityGroupOperand`](FieldEntityGroupOperand.lean). What is new here is everything the
**String/Enumeration** carrier owns on top of them.

The headline is the projection. A token cell's meaning depends on the declaration that stored it —
a String cell and an Enumeration cell are read through different operands — so a group slot cannot
carry one operand for its whole expansion. The separating pair below reads the same two cells twice:
once through the declaration that stored each, and once through the first expanded declaration's
operand, which is what a per-operand accessor would silently do. The two answers differ.

The rest fixes the boundary this carrier actually reached: the whole `(row × field)` extent under
full and partial checked-document validation, the computation arm's raw-`Document` route, and the
refusals that route's validation arms still give.
-/

namespace A12Kernel.Conformance.TokenEntityGroupOperand

open A12Kernel

/-- `Bag` is the extent fixture: one String directly in the group and one inside a **repeatable**
    subgroup. `Mixed` is the projection fixture, deliberately Enumeration-**first** so that a
    first-slot-wins projection misreads the String rather than the other way round. `Bad` and `Num`
    place their offending kind only below a nested subgroup, so a direct-child expansion would miss
    both. `Boolies`, `Num`, and `Contact` form the homogeneous-wrong-kind, heterogeneous, and admitted
    control matrix for `FirstFilledValue`. -/
private def probeModel : FlatModel :=
  { fields := [
      { id := 1, groupPath := ["Form", "Bag"], name := "Tag",
        policy := { kind := .string } },
      { id := 2, groupPath := ["Form", "Bag", "Lines"], name := "Note",
        policy := { kind := .string }, repeatableScope := [20] },
      { id := 3, groupPath := ["Form", "Mixed"], name := "Kind",
        policy := { kind := .enumeration },
        enumeration := some { storedTokens := ["A", "B"], categories := [] } },
      { id := 4, groupPath := ["Form", "Mixed"], name := "Word",
        policy := { kind := .string } },
      { id := 5, groupPath := ["Form", "Bad"], name := "Ok",
        policy := { kind := .string } },
      { id := 6, groupPath := ["Form", "Bad", "Deep"], name := "Flag",
        policy := { kind := .boolean } },
      { id := 7, groupPath := ["Form", "Num"], name := "Label",
        policy := { kind := .string } },
      { id := 8, groupPath := ["Form", "Num", "Deep"], name := "Count",
        policy := { kind := .number { scale := 0, signed := false } } },
      { id := 9, groupPath := ["Form"], name := "Loose",
        policy := { kind := .string } },
      { id := 10, groupPath := ["Form"], name := "Other",
        policy := { kind := .string } },
      { id := 11, groupPath := ["Form", "Boolies"], name := "Accepted",
        policy := { kind := .confirm } },
      { id := 12, groupPath := ["Form", "Boolies"], name := "Reviewed",
        policy := { kind := .confirm } },
      { id := 13, groupPath := ["Form", "Contact"], name := "Email",
        policy := { kind := .string } },
      { id := 14, groupPath := ["Form", "Contact"], name := "Phone",
        policy := { kind := .string } },
      { id := 15, groupPath := ["Form", "Outer", "Fixed"], name := "First",
        policy := { kind := .string }, repeatableScope := [30] },
      { id := 16, groupPath := ["Form", "Outer", "Fixed"], name := "Second",
        policy := { kind := .string }, repeatableScope := [30] },
      { id := 17, groupPath := ["Form", "Outer", "Inner"], name := "Value",
        policy := { kind := .string }, repeatableScope := [30, 31] },
      { id := 18, groupPath := ["Form", "Encounter"], name := "ZetaDirect",
        policy := { kind := .string } },
      { id := 19, groupPath := ["Form", "Encounter"], name := "AlphaDirect",
        policy := { kind := .string } },
      { id := 20, groupPath := ["Form", "Encounter", "ZetaNested"], name := "Value",
        policy := { kind := .string } },
      { id := 21, groupPath := ["Form", "Encounter", "AlphaNested"], name := "Value",
        policy := { kind := .string } },
      { id := 22, groupPath := ["Form", "StarRows"], name := "First",
        policy := { kind := .string }, repeatableScope := [40] },
      { id := 23, groupPath := ["Form", "StarRows"], name := "Second",
        policy := { kind := .string }, repeatableScope := [40] }]
    repeatableGroups := [
      { level := 20, path := ["Form", "Bag", "Lines"] },
      { level := 30, path := ["Form", "Outer"] },
      { level := 31, path := ["Form", "Outer", "Inner"] },
      { level := 40, path := ["Form", "StarRows"], repeatability := some 3 }] }

private def prepared :
    PreparedFlatStringContext probeModel builtinStringPatternCompiler :=
  (prepareFlatStringContext { now := { epochMillis := 0 } }
    builtinStringPatternCompiler probeModel).toOption.get (by native_decide)

private def group (groups : GroupPath) : SurfaceFieldEntityOperand :=
  .group (.path { base := .absolute, groups })

private def field (name : String) : SurfaceFieldEntityOperand :=
  .field { base := .absolute, groups := ["Form"], field := name }

private def fieldAt (groups : GroupPath) (name : String) :
    SurfaceFieldEntityOperand :=
  .field { base := .absolute, groups, field := name }

private def starredGroup (groups : List SurfaceStarGroupSegment) :
    SurfaceFieldEntityOperand :=
  .starredGroup { base := .absolute, groups }

private def starFieldAt (groups : List SurfaceStarGroupSegment) (name : String) :
    SurfaceFieldEntityOperand :=
  .star { base := .absolute, groups, field := name }

private def rows : List RowAddr :=
  [{ group := 20, path := [1] }, { group := 20, path := [2] }]

private def str (field : FieldId) (row : List Nat) (value : String) :
    ClassifiedCellInput :=
  { address := { field, path := row }, stored := value,
    raw := .parsed (.str value) }

private def enumCell (field : FieldId) (value : String) : ClassifiedCellInput :=
  { address := { field, path := [] }, stored := value,
    raw := .parsed (.enum value) }

/-! ## Static admission is this carrier's own question about the expansion

Arity still reads the authored slot, so one group is already-many where one field is not. The kind
and category scans read the expansion **recursively**, and on this carrier they classify against the
String/Enumeration families: a Number below a nested subgroup mixes categories, a Boolean is refused
outright, and an Enumeration beside a String is a mix rather than a refusal. -/

private def diagnostic? (operands : List SurfaceFieldEntityOperand) :
    Option KernelStaticDiagnostic :=
  match operands with
  | [] => none
  | first :: rest =>
      match elaborateTokenValuesNotUniqueSource probeModel ["Form"]
          { first, rest } with
      | .ok _ => none
      | .error error => error.diagnostic?

example : diagnostic? [group ["Form", "Bag"]] = none := by native_decide

example : diagnostic? [field "Loose"] = some .paramSizeInvalidN := by
  native_decide

example :
    diagnostic? [group ["Form", "Bad"]] =
      some .onlyStringEnumNumberDateAllowed := by
  native_decide

example :
    diagnostic? [group ["Form", "Num"]] = some .varyingTypesNotAllowed := by
  native_decide

/- The String/Enumeration mix is this operator's refusal, not the family's: the same group is
   admitted by the shared token certification that the distinct count enters through, which is why
   the homogeneity obligation lives on `FieldValuesNotUnique` alone. -/
example :
    diagnostic? [group ["Form", "Mixed"]] = some .varyingTypesNotAllowed := by
  native_decide

/-! ## `FirstFilledValue` separates a homogeneous wrong kind from heterogeneous mixing

The real-kernel matrix at a12-dmkits `57ddd442` measures each group beside its exact explicit
expansion. A homogeneous Confirm expansion reports `MVK_NO_BOOLY_ALLOWED`; an ordinary evaluated
String/Number expansion reports `MVK_VARYING_TYPES_NOT_ALLOWED`; the homogeneous String control is
admitted. -/

private inductive FirstFilledDiagnosticDecision where
  | admitted
  | mapped (diagnostic : KernelStaticDiagnostic)
  | rejectedUnmapped
  deriving Repr, DecidableEq

private def firstFilledDiagnosticDecision
    (operands : List SurfaceFieldEntityOperand) :
    Option FirstFilledDiagnosticDecision :=
  match operands with
  | [] => none
  | first :: rest =>
      match elaborateFirstFilledTokenSource probeModel ["Form"] { first, rest } with
      | .ok _ => some .admitted
      | .error error =>
          match error.diagnostic? with
          | some diagnostic => some (.mapped diagnostic)
          | none => some .rejectedUnmapped

example :
    firstFilledDiagnosticDecision [group ["Form", "Boolies"]] =
      some (.mapped .noBoolyAllowed) := by
  native_decide

example :
    firstFilledDiagnosticDecision [fieldAt ["Form", "Boolies"] "Accepted",
      fieldAt ["Form", "Boolies"] "Reviewed"] =
        some (.mapped .noBoolyAllowed) := by
  native_decide

example :
    firstFilledDiagnosticDecision [group ["Form", "Num"]] =
      some (.mapped .varyingTypesNotAllowed) := by
  native_decide

example :
    firstFilledDiagnosticDecision [fieldAt ["Form", "Num"] "Label",
      fieldAt ["Form", "Num", "Deep"] "Count"] =
        some (.mapped .varyingTypesNotAllowed) := by
  native_decide

example :
    firstFilledDiagnosticDecision [group ["Form", "Contact"]] =
      some .admitted := by
  native_decide

example :
    firstFilledDiagnosticDecision [fieldAt ["Form", "Contact"] "Email",
      fieldAt ["Form", "Contact"] "Phone"] = some .admitted := by
  native_decide

/- The shared duplicate gate precedes the measured kind projection. A repeated Confirm field is the
   only list on which both fire here, and the Kernel's order is measured on `Title, InStock, Title`
   ([inbound](../../docs/sources/inbound-handbacks.md#inbound-2026-09-22e-first-filled-gate-order)). -/
example :
    firstFilledDiagnosticDecision [
      fieldAt ["Form", "Boolies"] "Accepted",
      fieldAt ["Form", "Boolies"] "Accepted"] =
        some (.mapped .duplicateParam1) := by
  native_decide

/- The Confirm class is asked over the whole expanded list before the type class, so a Confirm field
   draws it leading, trailing, and beside a group that already mixes text and number — the Kernel's
   `InStock, Title`, `Title, Weight, InStock` and `Specs, InStock` rows
   ([inbound](../../docs/sources/inbound-handbacks.md#inbound-2026-09-23-first-filled-gate-positions)). -/
example :
    firstFilledDiagnosticDecision [
      fieldAt ["Form", "Boolies"] "Accepted", field "Loose"] =
        some (.mapped .noBoolyAllowed) ∧
    firstFilledDiagnosticDecision [field "Loose", field "Other",
      fieldAt ["Form", "Boolies"] "Accepted"] = some (.mapped .noBoolyAllowed) ∧
    firstFilledDiagnosticDecision [group ["Form", "Num"],
      fieldAt ["Form", "Boolies"] "Accepted"] = some (.mapped .noBoolyAllowed) := by
  native_decide

/- Without a Confirm field the type class answers for each measured leader/member split, in lists
   and group expansions alike: text then a group of mixed kinds (`Title, Specs`), text then Boolean
   inside one group, Enumeration then Number, and Boolean then Number
   ([inbound](../../docs/sources/inbound-handbacks.md#inbound-2026-09-22e-first-filled-gate-order)). -/
example :
    firstFilledDiagnosticDecision [field "Loose", group ["Form", "Num"]] =
      some (.mapped .varyingTypesNotAllowed) ∧
    firstFilledDiagnosticDecision [group ["Form", "Bad"]] =
      some (.mapped .varyingTypesNotAllowed) ∧
    firstFilledDiagnosticDecision [fieldAt ["Form", "Mixed"] "Kind",
      fieldAt ["Form", "Num", "Deep"] "Count"] = some (.mapped .varyingTypesNotAllowed) ∧
    firstFilledDiagnosticDecision [fieldAt ["Form", "Bad", "Deep"] "Flag",
      fieldAt ["Form", "Num", "Deep"] "Count"] = some (.mapped .varyingTypesNotAllowed) := by
  native_decide

/- A split no row measures stays a rejected, unmapped source: every measured text/Number and
   Boolean/Number row leads with the text or the Boolean, so the reversed orders claim nothing. -/
example :
    firstFilledDiagnosticDecision [fieldAt ["Form", "Num", "Deep"] "Count", field "Loose"] =
      some .rejectedUnmapped ∧
    firstFilledDiagnosticDecision [fieldAt ["Form", "Num", "Deep"] "Count",
      fieldAt ["Form", "Bad", "Deep"] "Flag"] = some .rejectedUnmapped := by
  native_decide

/- Arity and the nested duplicate also precede the Confirm class: a sole Confirm field and a Confirm
   group beside its own member, in either order, are the Kernel's `InStock` and `Flags, Flags/Fragile`
   rows ([inbound](../../docs/sources/inbound-handbacks.md#inbound-2026-09-23-first-filled-gate-positions)). -/
example :
    firstFilledDiagnosticDecision [fieldAt ["Form", "Boolies"] "Accepted"] =
      some (.mapped .paramSizeInvalidN) ∧
    firstFilledDiagnosticDecision [group ["Form", "Boolies"],
      fieldAt ["Form", "Boolies"] "Accepted"] = some (.mapped .duplicateParam2) ∧
    firstFilledDiagnosticDecision [fieldAt ["Form", "Boolies"] "Accepted",
      group ["Form", "Boolies"]] = some (.mapped .duplicateParam2) := by
  native_decide

/- A nonrepeatable terminal group below an earlier star is admitted, while leaving a repeatable
   level bare below that star reports the measured shared wildcard class. -/
example :
    firstFilledDiagnosticDecision [starredGroup [
      { name := "Form" }, { name := "Outer", starred := true },
      { name := "Fixed" }]] = some .admitted ∧
    firstFilledDiagnosticDecision [starFieldAt [
      { name := "Form" }, { name := "Outer", starred := true },
      { name := "Inner" }] "Value"] = some (.mapped .noWildcard) ∧
    firstFilledDiagnosticDecision [starFieldAt [
      { name := "Form" }, { name := "Outer", starred := true },
      { name := "Inner", starred := true }] "Value"] = some .admitted := by
  native_decide

/-! ## The checked list retains the authored slot and its recursive expansion

A group is one authored slot, never two expanded field slots, and the expansion it carries reaches
into the repeatable subgroup without any authored `*`. -/

private def checkedSlots (operands : List SurfaceFieldEntityOperand) :
    Option (List (Option (GroupPath × Bool × List FieldId))) :=
  match operands with
  | [] => none
  | first :: rest =>
      match elaborateTokenEntitySource probeModel ["Form"] { first, rest } with
      | .error _ => none
      | .ok checked =>
          some (checked.operands.map fun operand =>
            operand.groupSlot?.map fun slot =>
              (slot.groupPath, slot.isStarred, slot.slots.map (·.declaration.id)))

example :
    checkedSlots [group ["Form", "Bag"]] =
      some [some (["Form", "Bag"], false, [1, 2])] := by
  native_decide

example :
    checkedSlots [group ["Form", "Mixed"], field "Loose"] =
      some [some (["Form", "Mixed"], false, [3, 4]), none] := by
  native_decide

example :
    checkedSlots [starredGroup [
      { name := "Form" }, { name := "Outer", starred := true },
      { name := "Fixed" }]] =
        some [some (["Form", "Outer", "Fixed"], true, [15, 16])] := by
  native_decide

/-! ## Each cell is read through the declaration that stored it

`Mixed` declares an Enumeration and then a String, and both cells store the text `A`. Read through
their own declarations both are present. Read through the **first** expanded declaration's operand —
exactly what an accessor returning one operand per slot produces — the String cell becomes UNKNOWN,
because the Enumeration classifier rejects a raw `.str` payload.

The second case is not a hypothetical: it is the same resolved slot, projected the wrong way on
purpose, so the row separates the two accounts instead of merely asserting the right one. -/

private inductive Token where
  | present (value : String)
  | empty
  | unknown
  deriving Repr, DecidableEq

private def token : ValueListCell .token → Token
  | .present value => .present value
  | .empty => .empty
  | .unknown _ => .unknown

private def resolvedGroup? (groups : GroupPath)
    (cells : List ClassifiedCellInput) :
    Option (ResolvedCheckedTokenEntityOperand probeModel) := do
  let source ←
    (elaborateTokenEntitySource probeModel ["Form"]
      { first := group groups, rest := [] }).toOption
  let document ←
    (checkDocument prepared "en_US" { instantiatedRows := rows, cells }).toOption
  (source.first.resolveCheckedValidationOperand document []).toOption

private def perDeclarationTokens (groups : GroupPath)
    (cells : List ClassifiedCellInput) : Option (List (CellAddr × Token)) :=
  (resolvedGroup? groups cells).map fun resolved =>
    (resolved.addressedCells.map (·.address)).zip
      ((resolved.valueListSideAt .validation).cells.map token)

private def firstOperandTokens (groups : GroupPath)
    (cells : List ClassifiedCellInput) : Option (List Token) := do
  let resolved ← resolvedGroup? groups cells
  let leading ← resolved.projectedCells.head?.map Prod.fst
  pure (resolved.addressedCells.map fun (addressed : CheckedAddressedCell) =>
    token (leading.checkedValueListCellAt .validation addressed.cell))

private def mixedCells : List ClassifiedCellInput :=
  [enumCell 3 "A", str 4 [] "A"]

example :
    perDeclarationTokens ["Form", "Mixed"] mixedCells =
      some [({ field := 3, path := [] }, .present "A"),
            ({ field := 4, path := [] }, .present "A")] := by
  native_decide

example :
    firstOperandTokens ["Form", "Mixed"] mixedCells =
      some [.present "A", .unknown] := by
  native_decide

/- The computation arm's raw-`Document` route reads each cell through its own declaration as well, so
   the same two cells reach the value count present. -/
private def readerRouteTokens (cells : List ClassifiedCellInput) : Option (List Token) := do
  let source ←
    (elaborateTokenEntitySource probeModel ["Form"]
      { first := group ["Form", "Mixed"], rest := [] }).toOption
  let document ←
    (checkDocument prepared "en_US" { instantiatedRows := rows, cells }).toOption
  let read : Env → FieldId → CheckedCell := fun _ field =>
    (document.read { field, path := [] }).toOption.getD malformedCheckedCell
  match source.first.resolvedComputationSide document.source.toDocument [] (read [])
      read read with
  | .ok (.inl side) => some (side.cells.map token)
  | _ => none

example : readerRouteTokens mixedCells = some [.present "A", .present "A"] := by
  native_decide

/- A group authors no read form, so its Enumeration members are read stored. The retained
   projections show that directly; `checkedTokenEntityGroup_projections_stored` proves it for every
   model rather than this one. -/
private def projections (groups : GroupPath) :
    Option (List (Option EnumerationProjectionRef)) :=
  match elaborateTokenEntitySource probeModel ["Form"]
      { first := group groups, rest := [] } with
  | .error _ => none
  | .ok checked => some checked.first.projectionRefs

example :
    projections ["Form", "Mixed"] = some [some .stored, none] := by native_decide

/-! ## `FieldValuesNotUnique` compares the group's whole `(row × field)` extent

The compared set spans the group's direct field and every instantiated row of its repeatable
subgroup. The discriminating duplicate sits at **row 2**, so an extent read off the rule's own row,
off a star plan, or pinned to the first repetition misses it. -/

private def bagVerdict? (cells : List ClassifiedCellInput) : Option Verdict := do
  let source ←
    (elaborateTokenValuesNotUniqueSource probeModel ["Form"]
      { first := group ["Form", "Bag"], rest := [] }).toOption
  let document ←
    (checkDocument prepared "en_US" { instantiatedRows := rows, cells }).toOption
  (source.evaluateCheckedDocumentValuesNotUnique document []).toOption

/- The control: all three cells distinct, so every firing below is attributable to its own
   duplicate rather than to the fixture. -/
example :
    bagVerdict? [str 1 [] "Z", str 2 [1] "X", str 2 [2] "Y"] = some .notFired := by
  native_decide

/- Between the group's **nonrepeatable direct field** and a nested row — the pair that fails when
   the direct child and the rows are collected into separate sets. -/
example :
    bagVerdict? [str 1 [] "Z", str 2 [1] "X", str 2 [2] "Z"] =
      some (.fired .value) := by
  native_decide

/- Between the two **rows** of the nested subgroup, in one field, with neither cell being the
   direct one. -/
example :
    bagVerdict? [str 1 [] "Z", str 2 [1] "X", str 2 [2] "X"] =
      some (.fired .value) := by
  native_decide

/-! ## Checked partial validation masks the extent; legacy routes still refuse

An empty stream reads as "the group contributed no values", which is a wrong answer rather than a
missing one. The checked document can enumerate the group and retain partial nonrelevance separately;
the raw routes below still cannot. The direct control matters: both boundaries serve an ordinary
field slot on the same model. -/

private def starRowsScope (wildcard : Bool) : ValidationRelevanceScope :=
  if wildcard then
    .partialSet [
      { path := ["Form", "StarRows"], indices := [.all, .all] },
      { path := ["Form", "Loose"], indices := [.all, .all] },
      { path := ["Form", "Other"], indices := [.all, .all] }]
  else
    .partialSet [
      { path := ["Form", "StarRows"], indices := [.all, .concrete 1] },
      { path := ["Form", "StarRows"], indices := [.all, .concrete 2] },
      { path := ["Form", "Loose"], indices := [.all, .all] },
      { path := ["Form", "Other"], indices := [.all, .all] }]

private def partialGroupSnapshot (scope : ValidationRelevanceScope) :
    Option (Nat × Bool × Verdict) := do
  let groupOperand := starredGroup [
    { name := "Form" }, { name := "StarRows", starred := true }]
  let checked ← (elaborateTokenEntityValueListSource probeModel ["Form"] {
    quantifier := .no
    fields := { first := groupOperand, rest := [] }
    values := { first := field "Loose", rest := [field "Other"] } }).toOption
  let document ← (checkDocument prepared "en_US" {
    instantiatedRows := [
      { group := 40, path := [1] }, { group := 40, path := [2] }]
    cells := [str 22 [1] "A", str 23 [1] "B",
      str 22 [2] "C", str 23 [2] "D",
      str 9 [] "X", str 10 [] "Y"] }).toOption
  let resolved ←
    (checked.fields.first.resolveCheckedPartialValidationOperand
      document [] scope).toOption
  let .evaluated verdict ← (checked.evaluatePartial document [] scope).toOption
    | none
  pure (resolved.addressedCells.length, resolved.hasNonRelevant, verdict)

/-- The same rule over the group's explicit `StarRows*/First, StarRows*/Second` expansion. -/
private def partialExplicitVerdict (scope : ValidationRelevanceScope) : Option Verdict := do
  let star (name : String) : SurfaceFieldEntityOperand := .star {
    base := .absolute, groups := [{ name := "Form" }, { name := "StarRows", starred := true }],
    field := name }
  let checked ← (elaborateTokenEntityValueListSource probeModel ["Form"] {
    quantifier := .no
    fields := { first := star "First", rest := [star "Second"] }
    values := { first := field "Loose", rest := [field "Other"] } }).toOption
  let document ← (checkDocument prepared "en_US" {
    instantiatedRows := [
      { group := 40, path := [1] }, { group := 40, path := [2] }]
    cells := [str 22 [1] "A", str 23 [1] "B",
      str 22 [2] "C", str 23 [2] "D",
      str 9 [] "X", str 10 [] "Y"] }).toOption
  let .evaluated verdict ← (checked.evaluatePartial document [] scope).toOption
    | none
  pure verdict

/- Both relevance shapes select the same instantiated cells, but only the wildcard covers the
   complete starred extent. The group answers exactly as its explicit expansion in each shape; the
   Kernel measures that equivalence on codes only
   ([checkpoint](../../docs/sources/inbound-group-operand-batches.md#src-token-group-partial-runtime)), so the firing's type is
   this account's. The third declared row leaves both operands open, and the group now types the
   firing `OMISSION` as its expansion does, where it fired `VALUE` while its walk reported no tail. -/
example :
    partialGroupSnapshot (starRowsScope true) =
        some (4, false, .fired .omission) ∧
      partialGroupSnapshot (starRowsScope false) =
        some (4, true, .unknown) ∧
      partialExplicitVerdict (starRowsScope true) = some (.fired .omission) ∧
      partialExplicitVerdict (starRowsScope false) = some .unknown := by
  native_decide

/-- Every raw-`Document` arm the token slot reaches, in one list so the claim covers the class
    rather than the one arm that happened to get a case. Order: full validation, partial validation,
    the partial value count, and the value count at computation phase. -/
private def rawRoutesResolve (operand : SurfaceFieldEntityOperand) : List Bool :=
  match elaborateTokenEntitySource probeModel ["Form"]
      { first := operand, rest := [field "Other"] } with
  | .error _ => []
  | .ok checked =>
      let document : Document := { instantiatedRows := [], rawCells := fun _ => none }
      let directRead : FieldId → CheckedCell := fun _ => malformedCheckedCell
      let starRead : Env → FieldId → CheckedCell := fun _ _ => malformedCheckedCell
      [ (checked.first.resolvedValidationSide document [] directRead
          starRead).toOption.isSome,
        (checked.first.resolvedPartialValidationSide document [] .full directRead
          starRead).toOption.isSome,
        (checked.first.resolvedPartialValueCountSide document [] .full directRead
          starRead).toOption.isSome,
        (checked.first.resolvedComputationSide document [] directRead
          starRead starRead).toOption.isSome ]

example :
    rawRoutesResolve (field "Loose") = [true, true, true, true] := by native_decide

/- A group slot reads its rows through the shared group walk on the computation arm, where the
   [row-group grid](../../docs/sources/computation-scheduling-probes.md#src-row-groups) measures it,
   and the three validation arms still refuse it. -/
example :
    rawRoutesResolve (group ["Form", "Bag"]) = [false, false, false, true] := by
  native_decide

/- The [token group contract](../../docs/implementation/group-operands.md#cap-token-group-expansion)
   requires checked-document context for group first-filled reads, so this raw route refuses. -/
private def firstFilledResolves (operand : SurfaceFieldEntityOperand) : Bool :=
  match elaborateFirstFilledTokenSource probeModel ["Form"]
      { first := operand, rest := [field "Other"] } with
  | .error _ => false
  | .ok checked =>
      (checked.evaluatePartialFirstFilledValidation
        { instantiatedRows := [], rawCells := fun _ => none } [] .full
        (fun _ => malformedCheckedCell)
        (fun _ _ => malformedCheckedCell)).toOption.isSome

example : firstFilledResolves (field "Loose") = true := by native_decide

example : firstFilledResolves (group ["Form", "Bag"]) = false := by native_decide

/-! ## Fixed-group `FirstFilledValue` follows declaration encounter order

The real-kernel matrix at clean a12-dmkits `57ddd442` distinguishes declaration order from lexical
path order twice: `ZetaDirect` precedes `AlphaDirect`, and `ZetaNested/Value` precedes
`AlphaNested/Value`. Each second-only control proves the scan can reach the later declaration. The
direct-both case stays VALUE despite the empty nested suffix; the other three cases retain an empty
prefix as validation missingness.
-/

private def groupFirstFilledDecision
    (operand : SurfaceFieldEntityOperand) (cells : List ClassifiedCellInput)
    (declaringGroup : GroupPath := ["Form"])
    (rest : List SurfaceFieldEntityOperand := [])
    (instantiatedRows : List RowAddr := []) (outer : Env := []) (unified : Bool := false) :
    Option (Option FirstFilledTokenResult) := do
  let source ←
    (elaborateFirstFilledTokenSource probeModel declaringGroup
      { first := operand, rest }).toOption
  let document ←
    (checkDocument prepared "en_US" { instantiatedRows, cells }).toOption
  (if unified then source.evaluateCheckedFirstFilledValidation? document outer
   else source.evaluateCheckedGroupFirstFilledValidation? document outer).toOption

private def encounterFirstFilled? (cells : List ClassifiedCellInput) :
    Option FirstFilledTokenResult :=
  match groupFirstFilledDecision (group ["Form", "Encounter"]) cells with
  | some result => result
  | none => none

example :
    encounterFirstFilled? [str 18 [] "zeta", str 19 [] "alpha"] =
      some (.value "zeta" false) := by
  native_decide

example :
    encounterFirstFilled? [str 19 [] "alpha"] =
      some (.value "alpha" true) := by
  native_decide

example :
    encounterFirstFilled? [str 20 [] "zeta", str 21 [] "alpha"] =
      some (.value "zeta" true) := by
  native_decide

example :
    encounterFirstFilled? [str 21 [] "alpha"] =
      some (.value "alpha" true) := by
  native_decide

/- An evaluated empty fixed nonrepeatable group remains distinct from unsupported starred,
   repeatable, and wider-list fragments. -/
example :
    groupFirstFilledDecision (group ["Form", "Encounter"]) [] =
      some (some .noValue) := by
  native_decide

example :
    groupFirstFilledDecision (starredGroup [
      { name := "Form" }, { name := "Outer", starred := true },
      { name := "Fixed" }]) [] = some none := by
  native_decide

example :
    groupFirstFilledDecision (starredGroup [
      { name := "Form" }, { name := "Outer", starred := true }]) [] =
      some none := by
  native_decide

example :
    groupFirstFilledDecision (starredGroup [
      { name := "Form" }, { name := "Outer", starred := true },
      { name := "Inner", starred := true }]) [] = some none := by
  native_decide

example :
    groupFirstFilledDecision (.group (.ruleGroup false)) []
      (declaringGroup := ["Form", "Outer"]) = some none := by
  native_decide

/- A fixed nonrepeatable terminal below a bound repeatable ancestor keeps that ancestor coordinate;
   the repeatable group itself remains outside this capsule. -/
example :
    groupFirstFilledDecision (.group (.ruleGroup false))
      [str 15 [1] "wrong-row", str 15 [2] "bound-row"]
      (declaringGroup := ["Form", "Outer", "Fixed"])
      (instantiatedRows := [
        { group := 30, path := [1] }, { group := 30, path := [2] }])
      (outer := [(30, 2)]) = some (some (.value "bound-row" false)) := by
  native_decide

/-! ## A fixed group reaches recursive repeatable descendants

The maintained kernel matrix reaches nested row 2 and places a direct declaration before all rows
of its later nested declaration. These cases specialize that same recursive extent through the
checked-document evaluator; the empty case separates an evaluated empty group from refusal.
-/

private def bagFirstFilled? (cells : List ClassifiedCellInput) :
    Option (Option FirstFilledTokenResult) :=
  groupFirstFilledDecision (group ["Form", "Bag"]) cells
    (instantiatedRows := rows)

/- The only value is in nested row 2. A direct-child-only or row-1-pinned expansion returns no
   value, while the recursive declaration-major extent reaches it after the empty direct prefix. -/
example :
    bagFirstFilled? [str 2 [2] "nested-row-2"] =
      some (some (.value "nested-row-2" true)) := by
  native_decide

/- A filled direct declaration precedes every row of the later nested declaration. -/
example :
    bagFirstFilled? [str 1 [] "direct", str 2 [1] "nested"] =
      some (some (.value "direct" false)) := by
  native_decide

example : bagFirstFilled? [] = some (some .noValue) := by
  native_decide

example :
    groupFirstFilledDecision (group ["Form", "Encounter"]) []
      (rest := [field "Other"]) = some none := by
  native_decide

/-! ## A terminal single-level group star keeps declaration-major row traversal

The six-row kernel matrix at clean a12-dmkits `57ddd442` adds the missing separator to the existing
group-operand differentials. With `Second` filled in row 1 and `First` filled in row 2,
declaration-major traversal selects `First`; a row-major traversal would select `Second`. The
controls reach the later row and later declaration independently, retain empty-prefix polarity,
and distinguish a no-row group-star prefix from an immediate selected value.
-/

private def starRows : SurfaceFieldEntityOperand :=
  starredGroup [{ name := "Form" }, { name := "StarRows", starred := true }]

private def starRowsFirstFilledDecision
    (cells : List ClassifiedCellInput)
    (instantiatedRows : List RowAddr)
    (withFallback : Bool := false) : Option (Option FirstFilledTokenResult) :=
  groupFirstFilledDecision starRows cells
    (rest := if withFallback then [field "Other"] else [])
    (instantiatedRows := instantiatedRows)

private def starRow (index : Nat) : RowAddr :=
  { group := 40, path := [index] }

example : groupFirstFilledDecision (group ["Form", "Encounter"])
      [str 18 [] "first", str 10 [] "fallback"]
      (rest := [field "Other", group ["Form", "Mixed"]]) (unified := true) =
        some (some (.value "first" false)) ∧
    groupFirstFilledDecision (group ["Form", "Encounter"]) [str 10 [] "fallback"]
      (rest := [field "Other", group ["Form", "Mixed"]]) (unified := true) =
        some (some (.value "fallback" true)) ∧
    groupFirstFilledDecision starRows [str 9 [] "last"]
      (rest := [field "Other", field "Loose"]) (unified := true) =
        some (some (.value "last" true)) := by native_decide

example :
    starRowsFirstFilledDecision [] [] = some (some .noValue) := by
  native_decide

example :
    groupFirstFilledDecision starRows []
      (rest := [field "Other", field "Loose"]) = some none := by
  native_decide

example :
    starRowsFirstFilledDecision
      [str 23 [1] "second", str 22 [2] "first"]
      [starRow 1, starRow 2] = some (some (.value "first" true)) := by
  native_decide

example :
    starRowsFirstFilledDecision
      [str 23 [1] "second"] [starRow 1, starRow 2] =
      some (some (.value "second" true)) := by
  native_decide

example :
    starRowsFirstFilledDecision
      [str 22 [2] "first"] [starRow 1, starRow 2] =
      some (some (.value "first" true)) := by
  native_decide

example :
    starRowsFirstFilledDecision
      [str 22 [1] "first", str 23 [2] "second"]
      [starRow 1, starRow 2] = some (some (.value "first" false)) := by
  native_decide

example :
    starRowsFirstFilledDecision [str 10 [] "fallback"] [] true =
      some (some (.value "fallback" true)) := by
  native_decide

example :
    starRowsFirstFilledDecision [str 10 [] "fallback"] [starRow 1] true =
      some (some (.value "fallback" true)) := by
  native_decide

/-! ## The message reference channel publishes the expansion, never the group

The token operand reaches the same shared group projection the Number carrier uses, so the two
carriers cannot disagree about how far a group reaches. Coordinates follow one depth rule, measured
at a12-dmkits `bffe9cca` on this very carrier: the direct field carries none and the field below the
repeatable subgroup carries a **wildcard**, from an empty environment that a concrete account could
not have satisfied. -/

private def referencedOperand
    (operand : SurfaceFieldEntityOperand) : Option (List MessagePointer) :=
  match elaborateTokenEntitySource probeModel ["Form"]
      { first := operand, rest := [] } with
  | .error _ => none
  | .ok checked => (checked.first.referencePointers []).toOption

private def referenced (groups : GroupPath) : Option (List MessagePointer) :=
  referencedOperand (group groups)

example :
    referenced ["Form", "Bag"] = some [
      { field := 1, coordinates := [] },
      { field := 2, coordinates := [.wildcard] }] := by
  native_decide

/- The nonrepeatable control on the same model: no level to wildcard, so no coordinate at all. -/
example :
    referenced ["Form", "Mixed"] = some [
      { field := 3, coordinates := [] },
      { field := 4, coordinates := [] }] := by
  native_decide

/- A fixed terminal below an earlier star reopens that star for every expanded field. -/
example :
    referencedOperand (starredGroup [
      { name := "Form" }, { name := "Outer", starred := true },
      { name := "Fixed" }]) = some [
        { field := 15, coordinates := [.wildcard] },
        { field := 16, coordinates := [.wildcard] }] := by
  native_decide

end A12Kernel.Conformance.TokenEntityGroupOperand
