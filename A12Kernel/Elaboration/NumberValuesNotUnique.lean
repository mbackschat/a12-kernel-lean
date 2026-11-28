module

public import A12Kernel.Elaboration.NumericAggregate.Entities
public import A12Kernel.Elaboration.StaticDiagnostic

@[expose] public section

/-! # Checked Number `FieldValuesNotUnique`

This consumer applies the common checked Number entity list to `FieldValuesNotUnique`. It specializes the shared whole-list kind/category gate to Number before entering the existing Number certificate, projects the measured arity, kind, and mixing diagnostics, and owns the uniqueness verdict. Slot resolution, authored order, repeated-direct-field rejection, the multiple-slots-or-one-star rule, and Number-valued certification stay in the shared entity-list owners, while membership stays with the shared distinct scan.

Real-kernel authoring admits the plain field list over two or three Number fields of differing declared scales, the starred single-field form, and a mixed direct-plus-starred list. A single direct operand reports `MVK_PARAMSIZE_INVALIDN`, another admissible category reports `MVK_VARYING_TYPES_NOT_ALLOWED`, and BOOLEAN or CONFIRM anywhere in the list reports the preempting `MVK_ONLY_STRING_ENUM_NUMBER_DATE_ALLOWED`. The String/stored-Enumeration and date-like overloads remain separate checked consumers.
-/

namespace A12Kernel

abbrev SurfaceNumberValuesNotUniqueOperand := SurfaceNumberEntityOperand
abbrev SurfaceNumberValuesNotUniqueSource := SurfaceNumberEntitySource
abbrev CheckedNumberValuesNotUniqueSource := CheckedNumberEntitySource

inductive NumberValuesNotUniqueElabError where
  | shape (error : FieldEntityShapeElabError)
  | inadmissibleKind (path : List String) (actual : SurfaceScalarKind)
  | mixedCategories (path : List String) (actual : SurfaceScalarKind)
  | source (error : NumberEntityElabError)
  deriving Repr, DecidableEq

/-- Admit one Number `FieldValuesNotUnique` list in Kernel order: common shape, whole-list kind
    refusal, Number-category homogeneity, then the existing Number certificate. -/
def elaborateNumberValuesNotUniqueSource (model : FlatModel) [FlatModel.Validity model]
    (declaringGroup : GroupPath) (authored : SurfaceNumberValuesNotUniqueSource)
    (writtenGroup : GroupPath := declaringGroup) (targetGroup? : Option GroupPath := none)
    (bindingGroup? : Option GroupPath := none) :
    Except NumberValuesNotUniqueElabError
      (CheckedNumberValuesNotUniqueSource model) := do
  let bindingGroup? := bindingGroup?.or targetGroup?
  let shape ← elaborateFieldEntityShapeIn model declaringGroup
      (bindingGroup?.map model.repeatableScopeForGroupPath |>.getD [])
      authored (fixedTargetGroup? := targetGroup?) (writtenGroup := writtenGroup)
      (categoryGate := .behindRootGate)
      (groupReadScope := if bindingGroup?.isSome && targetGroup?.isNone then .ruleBound else .scalar)
    |>.mapError .shape
  match firstFieldListKindRefusal? shape.operands with
  | some refusal => throw (.inadmissibleKind refusal.path refusal.actual)
  | none => pure ()
  match firstFieldListCategoryMismatch? .number shape.operands with
  | some mismatch => throw (.mixedCategories mismatch.path mismatch.actual)
  | none => pure ()
  certifyNumberEntityShape model declaringGroup shape (bindingGroup?.getD writtenGroup)
    |>.mapError .source

namespace NumberValuesNotUniqueElabError

/-- Project this overload's own two kind classes, and delegate every shape refusal to the shared checker's projection: the star, arity, and duplicate gates are that checker's and do not vary by carrier. -/
def diagnostic? : NumberValuesNotUniqueElabError → Option KernelStaticDiagnostic
  | .shape error => error.diagnostic?
  | .inadmissibleKind _ _ => some .onlyStringEnumNumberDateAllowed
  | .mixedCategories _ _ => some .varyingTypesNotAllowed
  -- The filter's class is the **filter's own**, measured identical across three structurally
  -- different wrapping carriers ([checkpoint](../../docs/sources/static-admission-and-class-probes.md#src-having-filter-comparison-and-scope-classes)),
  -- so it delegates here rather than being dropped. Only the filter half delegates: this overload's
  -- kind classes are its own.
  | .source (.star (.having error)) => error.diagnostic?
  | .source _ => none

end NumberValuesNotUniqueElabError

namespace CheckedNumberValuesNotUniqueSource

/-- Evaluate the uniqueness predicate from one immutable model-certified checked document. Slots resolve in authored order and every reached cell reaches the scan, because this operator skips a formally unavailable cell instead of suppressing on it. The result carries firing polarity because a reached filter retypes the message.

Deliberately **not** `resolvedCheckedDocumentValidationAggregateSide`: that resolver converts the first unavailable cell into an operand-level unknown terminal, which is what the aggregates beside this operator need and what this one must not do. -/
def evaluateCheckedDocumentValuesNotUnique
    (checked : CheckedNumberEntitySource model)
    (document : CheckedDocument model) (outer : Env)
    (world : Option World := none)
    (selected : SelectedIndexPreliminaries document := .direct document) : Except CheckedAddressingError Verdict := do
  evaluateValidationUniqueness (fun operand state => do
    match operand with
    | .starHaving source =>
        source.source.source.scanValidationUniqueness source.having document outer
          (fun cell => (observeCell .validation cell.cell).asNumberValueListCell) state world
    | _ =>
        let side ← operand.checkedValidationSide (world := world) (traversalMode := .dense) document outer
          (selected := selected)
        pure (scanValidationUniquenessCells side.hasHaving side.cells state)) checked.operands

end CheckedNumberValuesNotUniqueSource

end A12Kernel
