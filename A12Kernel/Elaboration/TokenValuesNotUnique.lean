module

public import A12Kernel.Elaboration.TokenDistinctCount
public import A12Kernel.Elaboration.StaticDiagnostic

public section

/-! # Checked String `FieldValuesNotUnique`

This consumer applies the common checked token entity list to `FieldValuesNotUnique`, specializing the shared whole-list gate to one String or Enumeration category. Real-kernel authoring admits two Strings or two stored Enumerations, refuses either mix and any other admissible category with `MVK_VARYING_TYPES_NOT_ALLOWED`, and reports the preempting `MVK_ONLY_STRING_ENUM_NUMBER_DATE_ALLOWED` for BOOLEAN or CONFIRM anywhere in the list. This is stricter than `NumberOfDifferentValues`, which admits the String/Enumeration mix. Slot resolution, authored order, repeated-direct rejection, and the multiple-slots-or-one-star rule stay in the shared entity-list owners; membership stays with the shared distinct scan, which compares canonical tokens exactly and therefore does not case-fold.
-/

namespace A12Kernel

abbrev SurfaceTokenValuesNotUniqueSource := SurfaceTokenEntitySource

inductive TokenValuesNotUniqueElabError where
  | source (cause : TokenEntityElabError)
  | inadmissibleKind (path : List String) (actual : SurfaceScalarKind)
  | mixedCategories (path : List String) (actual : SurfaceScalarKind)
  deriving Repr, DecidableEq

namespace CheckedTokenEntityOperand

/-- Every declared surface kind the slot reads through. Only the uniqueness predicate constrains this; the distinct count deliberately admits a comparable mix, so this stays local to that consumer's need.

    A group contributes one kind per expanded declaration rather than a single answer it does not have, which is what lets the homogeneity obligation below reach **inside** a group instead of only between slots. -/
def declaredKinds : CheckedTokenEntityOperand model → List SurfaceScalarKind
  | .field source => [source.declaration.policy.kind.surfaceKind]
  | .star source => [source.source.declaration.policy.kind.surfaceKind]
  | .selected source => source.slots.map (·.declaration.policy.kind.surfaceKind)
  | .group source => source.declaredKinds

end CheckedTokenEntityOperand

namespace CheckedTokenEntitySource

/-- Every declared surface kind the whole list reads through, in authored slot order. -/
def declaredKinds (checked : CheckedTokenEntitySource model) :
    List SurfaceScalarKind :=
  checked.operands.flatMap CheckedTokenEntityOperand.declaredKinds

end CheckedTokenEntitySource

/-- One checked token `FieldValuesNotUnique` operand list, certified to carry a single declared kind across every declaration it reads, group expansions included. -/
structure CheckedTokenValuesNotUniqueSource (model : FlatModel) where
  private mk ::
  source : CheckedTokenEntitySource model
  oneDeclaredKind :
    ∀ kind ∈ source.declaredKinds, some kind = source.declaredKinds.head?

/-- Admit one token operand list in Kernel order: common shape, whole-list kind refusal, one String
    or Enumeration category, then the existing token certificate. -/
def elaborateTokenValuesNotUniqueSource (model : FlatModel) [FlatModel.Validity model]
    (declaringGroup : GroupPath) (authored : SurfaceTokenValuesNotUniqueSource)
    (writtenGroup : GroupPath := declaringGroup) (targetGroup? : Option GroupPath := none)
    (bindingGroup? : Option GroupPath := none) :
    Except TokenValuesNotUniqueElabError
      (CheckedTokenValuesNotUniqueSource model) := do
  let bindingGroup? := bindingGroup?.or targetGroup?
  let shape ← elaborateFieldEntityShapeIn model declaringGroup
      (bindingGroup?.map model.repeatableScopeForGroupPath |>.getD [])
      authored (fixedTargetGroup? := targetGroup?) (writtenGroup := writtenGroup)
      (categoryGate := .behindRootGate)
      (groupReadScope := if bindingGroup?.isSome && targetGroup?.isNone then .ruleBound else .scalar)
    |>.mapError fun error => .source (.shape error)
  match firstFieldListKindRefusal? shape.operands with
  | some refusal => throw (.inadmissibleKind refusal.path refusal.actual)
  | none => pure ()
  match firstFieldListDeclaration? shape.operands with
  | none => pure ()
  | some declaration =>
      match declaration.policy.kind.surfaceKind.fieldListAdmission with
      | .refusedByKind =>
          throw (.inadmissibleKind declaration.path
            declaration.policy.kind.surfaceKind)
      | .category expected =>
          match firstFieldListCategoryMismatch? expected shape.operands with
          | some mismatch => throw (.mixedCategories mismatch.path mismatch.actual)
          | none => pure ()
  let source ← certifyTokenEntityShape model declaringGroup shape
      (bindingGroup?.getD writtenGroup) |>.mapError .source
  if hKinds : ∀ kind ∈ source.declaredKinds,
      some kind = source.declaredKinds.head? then
    pure { source, oneDeclaredKind := hKinds }
  else
    throw (.source .incoherentCore)

namespace TokenValuesNotUniqueElabError

/-- Project this overload's own two kind classes, and delegate every shape refusal to the shared checker's projection: the star, arity, and duplicate gates are that checker's and do not vary by carrier. -/
def diagnostic? : TokenValuesNotUniqueElabError → Option KernelStaticDiagnostic
  | .source (.shape error) => error.diagnostic?
  | .inadmissibleKind _ _ => some .onlyStringEnumNumberDateAllowed
  | .mixedCategories _ _ => some .varyingTypesNotAllowed
  -- The one remaining form, named rather than caught by a wildcard. The shared token checker's
  -- **kind** classes were measured against a String-literal value list and this is a different
  -- operator with its own message vocabulary, so delegating the rest of that projection here would
  -- read one carrier's table onto another. Its shape half is delegated above, where the gate is
  -- genuinely the shared checker's.
  -- The filter's class is the **filter's own**, measured identical across three structurally
  -- different wrapping carriers ([checkpoint](../../docs/sources/static-admission-and-class-probes.md#src-having-filter-comparison-and-scope-classes)),
  -- so it delegates here rather than being dropped. Only the filter half delegates: the shared
  -- token checker's **kind** classes were measured against a String-literal value list and this is
  -- a different operator with its own message vocabulary.
  | .source (.having error) => error.diagnostic?
  | .source _ => none

end TokenValuesNotUniqueElabError

namespace CheckedTokenValuesNotUniqueSource

/-- Evaluate the uniqueness predicate from one immutable model-certified checked document. Slots resolve in authored order and every reached cell reaches the scan, because this operator skips a formally unavailable cell instead of suppressing on it. The result carries firing polarity because a reached filter retypes the message. -/
def evaluateCheckedDocumentValuesNotUnique
    (checked : CheckedTokenValuesNotUniqueSource model)
    (document : CheckedDocument model) (outer : Env)
    (world : Option World := none)
    (selected : SelectedIndexPreliminaries document := .direct document) : Except CheckedAddressingError Verdict := do
  evaluateValidationUniqueness (fun operand state => do
    match operand with
    | .star source =>
        if let some having := source.filter then
          return ← source.source.scanValidationUniqueness having.condition document outer
            (fun addressed => source.operand.checkedValueListCellAt .validation addressed.cell) state world
    | _ => pure ()
    let side ← operand.checkedValidationSide (world := world) (traversalMode := .dense) document outer
      (selected := selected)
    pure (scanValidationUniquenessCells side.hasHaving side.cells state)) checked.source.operands

end CheckedTokenValuesNotUniqueSource

end A12Kernel
