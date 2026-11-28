module

public import A12Kernel.Elaboration.EnumerationComputation
public import A12Kernel.Elaboration.StringComputationRunApplication

public section

/-! # Repeatable Enumeration computation

This capsule extends the ordinary literal and direct stored/category Enumeration source surface to one exact repeatable target. It enumerates physical target rows, reads each field source at its own bound scope, and retains exact target addresses through the established String-shaped result and cell-state application fold.

Stars, filters, sibling parallel iteration, row reconstruction, and scheduling remain separate.
-/

namespace A12Kernel

/-- The ordinary Enumeration refusal domain plus the three placement-specific boundaries. -/
inductive AddressedEnumerationComputationElabError where
  | ordinary (cause : EnumerationComputationElabError)
  | targetOutsideDeclaringGroup (path declaringGroup : GroupPath)
  | targetNotRepeatable (path : List String)
  | targetIsIndexField (path : List String)
  | scopeMismatch (target source : List String)
  deriving Repr, DecidableEq

namespace AddressedEnumerationComputationElabError

def targetDiagnostic? :
    AddressedEnumerationComputationElabError → Option KernelStaticDiagnostic
  | .ordinary cause => cause.targetDiagnostic?
  | _ => none

def calculationRefusal? : AddressedEnumerationComputationElabError → Option CalculationRefusal
  | .ordinary cause => cause.calculationRefusal?
  | _ => none

end AddressedEnumerationComputationElabError

/-- One repeatable stored-Enumeration target tied to its validated model. -/
structure CheckedAddressedEnumerationTarget (model : FlatModel) where
  private mk ::
  declaringGroup : GroupPath
  targetField : FieldId
  declaration : FlatFieldDecl
  enumeration : EnumerationDeclaration
  checked : CheckedEnumerationDeclaration
  projection : CheckedEnumerationProjection
  modelWellFormed : model.validate.isOk = true
  owned : model.lookupUniqueId targetField = .ok declaration
  targetKind : declaration.policy.kind = .enumeration
  enumerationOwned : declaration.enumeration = some enumeration
  checkedExact : elaborateEnumeration enumeration = .ok checked
  projectionExact : checkEnumerationProjection checked .stored = .ok projection
  declaringGroupValid : GroupPath.isValid declaringGroup = true
  /-- The target lies at or below the declaring group; equality is the common case, not the rule. -/
  targetContained : GroupPath.isPrefixOf declaringGroup declaration.groupPath = true
  repeatable : declaration.repeatableScope ≠ []

namespace CheckedAddressedEnumerationTarget

def field (target : CheckedAddressedEnumerationTarget model) : FieldId :=
  target.targetField

end CheckedAddressedEnumerationTarget

/-- A literal or exact addressed stored/category Enumeration source. -/
inductive CheckedAddressedEnumerationSource (model : FlatModel)
    (targetScope : List RepeatableLevel) where
  | literal (token : String)
  | field (declaringGroup : GroupPath) (reference : SurfaceFieldPath)
      (declaration : FlatFieldDecl) (operand : FlatEnumerationOperand)
      (enumeration : EnumerationDeclaration)
      (checked : CheckedEnumerationDeclaration)
      (projection : CheckedEnumerationProjection)
      (resolved : model.resolveFieldDeclarationUnchecked declaringGroup reference =
        .ok declaration)
      (sourceKind : declaration.policy.kind = .enumeration)
      (enumerationOwned : declaration.enumeration = some enumeration)
      (checkedExact : elaborateEnumeration enumeration = .ok checked)
      (projectionExact :
        checkEnumerationProjection checked operand.projectionRef = .ok projection)
      (scopeBound : declaration.repetitionBoundBy targetScope = true)

namespace CheckedAddressedEnumerationSource

def referencesField (source : CheckedAddressedEnumerationSource model scope)
    (field : FieldId) : Bool :=
  match source with
  | .literal _ => false
  | .field _ _ _ operand _ _ _ _ _ _ _ _ _ => operand.field.id == field

/-- The fields `referencesField` reads. -/
def fieldIds : CheckedAddressedEnumerationSource model scope → List FieldId
  | .literal _ => []
  | .field _ _ _ operand _ _ _ _ _ _ _ _ _ => [operand.field.id]

theorem referencesField_eq_fieldIds (source : CheckedAddressedEnumerationSource model scope) (field : FieldId) :
    source.referencesField field = source.fieldIds.contains field := by
  cases source <;> simp [referencesField, fieldIds, FieldId.beq_eq_decide_symm]

/-- The complete field inventory of this literal-or-single-field source. -/
def fieldDependencies :
    CheckedAddressedEnumerationSource model scope → List FieldId
  | .literal _ => []
  | .field _ _ declaration _ _ _ _ _ _ _ _ _ _ => [declaration.id]

def allowedFor (target : CheckedEnumerationProjection) :
    CheckedAddressedEnumerationSource model scope → Bool
  | .literal token => target.declaration.literalAllowed target.projection token
  | .field _ _ _ _ _ _ projection _ _ _ _ _ _ =>
      projection.compatibleWithTarget target

end CheckedAddressedEnumerationSource

/-- One bounded repeatable Enumeration assignment with target/source scope certificates. -/
structure CheckedAddressedEnumerationComputation (model : FlatModel) where
  private mk ::
  declaringGroup : GroupPath
  target : CheckedAddressedEnumerationTarget model
  source : CheckedAddressedEnumerationSource model target.declaration.repeatableScope
  sourceAllowed : source.allowedFor target.projection = true
  targetNotReferenced : source.referencesField target.field = false

def checkAddressedEnumerationTarget
    (model : FlatModel) [FlatModel.Validity model] (declaringGroup : GroupPath) (targetField : FieldId) :
    Except AddressedEnumerationComputationElabError
      (CheckedAddressedEnumerationTarget model) :=
  match hModelValidated : model.validated with
  | .error cause => .error (.ordinary (.resolve cause))
  | .ok () =>
    match hOwned : model.lookupUniqueId targetField with
    | .error cause => .error (.ordinary (.resolve cause))
    | .ok declaration =>
      if hValid : GroupPath.isValid declaringGroup = true then
        if hContained :
            GroupPath.isPrefixOf declaringGroup declaration.groupPath = true then
          match hKind : declaration.policy.kind, hEnumeration : declaration.enumeration with
          | .enumeration, some source =>
            match hChecked : elaborateEnumeration source with
            | .error _ => .error (.ordinary .incoherentCore)
            | .ok checked =>
              match hProjection : checkEnumerationProjection checked .stored with
              | .error _ => .error (.ordinary .incoherentCore)
              | .ok projection =>
                if hRepeatable : declaration.repeatableScope.isEmpty then
                  .error (.targetNotRepeatable declaration.path)
                else if model.isIndexField targetField then
                  .error (.targetIsIndexField declaration.path)
                else
                  .ok {
                    declaringGroup, targetField, declaration
                    enumeration := source
                    checked
                    projection
                    modelWellFormed := by rw [FlatModel.validate_of_validated hModelValidated]; rfl
                    owned := hOwned
                    targetKind := hKind
                    enumerationOwned := hEnumeration
                    checkedExact := hChecked
                    projectionExact := hProjection
                    declaringGroupValid := hValid
                    targetContained := hContained
                    repeatable := by
                      intro empty
                      simp [empty] at hRepeatable
                  }
          | actual, _ =>
              .error (.ordinary (.targetKindMismatch declaration.path actual.surfaceKind))
        else
          .error (.targetOutsideDeclaringGroup declaration.path declaringGroup)
      else
        .error (.ordinary (.resolve (.invalidRuleGroup declaringGroup)))

private def checkAddressedEnumerationSource
    (model : FlatModel) (declaringGroup : GroupPath)
    (target : CheckedAddressedEnumerationTarget model)
    (authored : SurfaceEnumerationComputationSource) :
    Except AddressedEnumerationComputationElabError
      (CheckedAddressedEnumerationSource model target.declaration.repeatableScope) := do
  match authored with
  | .literal token => pure (.literal token)
  | .field surface =>
    let reference := match surface with
      | .direct field | .category field _ => field
    let projectionRef : EnumerationProjectionRef := match surface with
      | .direct _ => .stored
      | .category _ name => .category name
    match hResolved :
        model.resolveFieldDeclarationUnchecked declaringGroup reference with
    | .error cause =>
        throw (.ordinary (.source (.resolve (displaceGroupMiss cause
          (model.computationGroupRead declaringGroup target.declaration.groupPath reference)))))
    | .ok declaration =>
      if hScope : declaration.repetitionBoundBy
          target.declaration.repeatableScope = true then
        -- The read's own gates answer ahead of the kind: a stored read's value gates, and a category
        -- read's non-Enumeration class
        -- ([checkpoint](../../docs/sources/field-value-read-probes.md#src-field-value-read-predictions)).
        if let some refusal := declaration.projectedReadRefusal? projectionRef then
          throw (.ordinary (.source (.resolve refusal)))
        match hKind : declaration.policy.kind,
            hEnumeration : declaration.enumeration with
        | .enumeration, some source =>
          match hChecked : elaborateEnumeration source with
          | .error _ => throw (.ordinary .incoherentCore)
          | .ok checked =>
            match hProjection : checkEnumerationProjection checked projectionRef with
            | .error cause => throw (.ordinary (.source
                (.enumerationOperand declaration.path cause)))
            | .ok projection =>
              let operand : FlatEnumerationOperand := {
                field := { id := declaration.id }
                projectionRef
                projection := projection.projection
              }
              pure (.field declaringGroup reference declaration operand source checked
                projection hResolved hKind hEnumeration hChecked hProjection hScope)
        | actual, _ =>
            -- The generated comparison admitting a plain String leaves the calculation's own
            -- refusal, as on a fixed target (row `ud5` of the
            -- [row-target batch](../../evidence/kernel-30.8.1/captures/k22-static-s3-2026-10-24/)).
            match target.declaration.copyComparisonRefusal? declaration,
                declaration.toTextFieldComparison? with
            | none, some (.string _) =>
                throw (.ordinary (.stringSource declaration.path target.declaration.path))
            | _, _ =>
                throw (.ordinary (.source
                  (.textFieldOperandKindMismatch declaration.path actual.surfaceKind)))
      else
        throw (.scopeMismatch target.declaration.path declaration.path)

/-- Check one repeatable Enumeration target with the complete ordinary literal/direct/category source surface. -/
def checkAddressedEnumerationComputation
    (model : FlatModel) [FlatModel.Validity model] (declaringGroup : GroupPath) (targetField : FieldId)
    (authored : SurfaceEnumerationComputationSource) :
    Except AddressedEnumerationComputationElabError
      (CheckedAddressedEnumerationComputation model) := do
  let target ← checkAddressedEnumerationTarget model declaringGroup targetField
  let source ← checkAddressedEnumerationSource model declaringGroup target authored
  if hReference : source.referencesField target.field = true then
    match source with
    | .literal _ => throw (.ordinary .incoherentCore)
    | .field _ _ _ operand _ _ _ _ _ _ _ _ _ =>
      match operand.projectionRef with
      | .stored =>
          throw (.ordinary (.targetSelfReferenceAtDirectField target.field))
      | .category _ =>
          if source.allowedFor target.projection then
            throw (.ordinary
              (.targetSelfReferenceAtCompatibleCategory target.field))
          else
            throw (.ordinary (.targetSelfReference target.field))
  else if hAllowed : source.allowedFor target.projection = true then
    pure {
      declaringGroup, target, source
      sourceAllowed := hAllowed
      targetNotReferenced := by
        cases hValue : source.referencesField target.field with
        | false => rfl
        | true => exact False.elim (hReference hValue)
    }
  else
    match source with
    | .literal token =>
        throw (.ordinary (.literalOutsideTarget target.declaration.path token))
    -- A stored or category read that misses the target's domain draws the calculation's own refusal
    -- (rows `ud6` and `ud7` of k22-static-s3-2026-10-24, `va4` and `va13` of k22-static-s4-2026-10-24).
    | .field _ _ declaration _ _ _ _ _ _ _ _ _ _ =>
        throw (.ordinary (.sourceOutsideTargetDomain declaration.path target.declaration.path))

inductive AddressedEnumerationComputationFault where
  | targetRows (cause : ActualRowEnvironmentError)
  | environment (cause : EnvBindingError)
  | sourceRead (cause : CheckedDocumentError)
  deriving Repr, DecidableEq

/-- Enumeration's public name for the shared exact-address token outcome. -/
abbrev AddressedEnumerationComputationOutcome := AddressedTokenComputationOutcome

/-- One checked addressed Enumeration result backed by the common String channels. -/
structure AddressedEnumerationComputationRunView (model : FlatModel)
    (ResidualMessage : Type) where
  private mk ::
  operation : CheckedAddressedEnumerationComputation model
  string : StringComputationRunView ResidualMessage CellAddr

/-- Classify supplied exact-address Enumeration outcomes against immutable source-target state without attaching a checked operation identity. -/
def projectAddressedEnumerationResults
    (input : CheckedDocument model) (residualMessages : List ResidualMessage)
    (outcomes : List AddressedEnumerationComputationOutcome) :
    StringComputationRunView ResidualMessage CellAddr :=
  projectAddressedTokenResults input residualMessages outcomes

namespace CheckedAddressedEnumerationComputation

private def fieldResult (operand : FlatEnumerationOperand) (cell : CheckedCell) :
    TokenComputationResult :=
  match (FlatTextFieldOperand.enumeration operand).checkedValueListCellAt
      .computation cell with
  | .empty => .noValue
  | .present token => .value token
  | .unknown cause => .poison cause

/-- The operation over a read context that has already placed every field, as a joined instance
supplies it: the source field is read where the context places it, not at the target's row. -/
def evaluateIn (operation : CheckedAddressedEnumerationComputation model)
    (read : FieldId → CheckedCell) : TokenComputationResult :=
  match operation.source with
  | .literal token => .value token
  | .field _ _ declaration operand _ _ _ _ _ _ _ _ _ => fieldResult operand (read declaration.id)

/-- The exact row operation shared by the standalone walk and lazy alternative selection. -/
def evaluateAtWithRead
    (operation : CheckedAddressedEnumerationComputation model)
    (read : CellAddr → Except CheckedDocumentError CheckedCell)
    (environment : Env) :
    Except AddressedEnumerationComputationFault
      AddressedEnumerationComputationOutcome := do
  let targetPath ←
    environment.pathForScope operation.target.declaration.repeatableScope
      |>.mapError .environment
  let result ← match operation.source with
    | .literal token => pure (.value token)
    | .field _ _ declaration operand _ _ _ _ _ _ _ _ _ => do
      let sourcePath ← environment.pathForScope declaration.repeatableScope
        |>.mapError .environment
      let cell ← read { field := declaration.id, path := sourcePath }
        |>.mapError .sourceRead
      pure (fieldResult operand cell)
  pure {
    targetField := { field := operation.target.field, path := targetPath }
    result
  }

/-- The no-value outcome an over-limit target row takes instead of a computation, retaining its
exact address so the application projection clears it. -/
def clearedAt (operation : CheckedAddressedEnumerationComputation model)
    (environment : Env) :
    Except AddressedEnumerationComputationFault
      AddressedEnumerationComputationOutcome := do
  let targetPath ←
    environment.pathForScope operation.target.declaration.repeatableScope
      |>.mapError .environment
  pure {
    targetField := { field := operation.target.field, path := targetPath }
    result := .noValue
  }

/-- Execute once per physically instantiated target row while reading through one caller-supplied transient overlay. Target-row ownership remains with the immutable checked input. -/
def executeWithRead (operation : CheckedAddressedEnumerationComputation model)
    (input : CheckedDocument model)
    (read : CellAddr → Except CheckedDocumentError CheckedCell) :
    Except AddressedEnumerationComputationFault
      (List AddressedEnumerationComputationOutcome) := do
  input.computationRowOutcomes operation.target.declaration.repeatableScope .targetRows
    operation.clearedAt (operation.evaluateAtWithRead read)

/-- Execute once per physically instantiated target row in document order against the immutable input. -/
def execute (operation : CheckedAddressedEnumerationComputation model)
    (input : CheckedDocument model) :
    Except AddressedEnumerationComputationFault
      (List AddressedEnumerationComputationOutcome) :=
  operation.executeWithRead input input.read

/-- Execute through one caller-supplied transient read and classify every exact target against the immutable source target state. -/
def executeResultWithRead
    (operation : CheckedAddressedEnumerationComputation model)
    (input : CheckedDocument model)
    (read : CellAddr → Except CheckedDocumentError CheckedCell)
    (residualMessages : List ResidualMessage) :
    Except AddressedEnumerationComputationFault
      (AddressedEnumerationComputationRunView model ResidualMessage) := do
  let outcomes ← operation.executeWithRead input read
  pure {
    operation
    string := projectAddressedEnumerationResults input residualMessages outcomes
  }

/-- Execute and classify each exact target address against the immutable source target state. -/
def executeResult (operation : CheckedAddressedEnumerationComputation model)
    (input : CheckedDocument model) (residualMessages : List ResidualMessage) :
    Except AddressedEnumerationComputationFault
      (AddressedEnumerationComputationRunView model ResidualMessage) :=
  operation.executeResultWithRead input input.read residualMessages

end CheckedAddressedEnumerationComputation

namespace AddressedEnumerationComputationRunView

/-- Apply only retained exact-address actions to a separate same-model destination cell-state projection. -/
def applyToChecked
    (view : AddressedEnumerationComputationRunView model ResidualMessage)
    (destination : CheckedDocument model) :
    Except (StringComputationRunView.StringComputationRunApplicationError CellAddr)
      (StringComputationDestination CellAddr) :=
  view.string.applyTo destination.sourceStringTargetStateAt

end AddressedEnumerationComputationRunView

end A12Kernel
