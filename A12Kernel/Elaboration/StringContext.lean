module

public import A12Kernel.Elaboration.CustomField
public import A12Kernel.Elaboration.StringPattern
public import A12Kernel.Elaboration.Flat.Validity

@[expose] public section

/-! # A12Kernel.Elaboration.StringContext — shared prepared flat String context

Ordinary declared patterns and registered custom validators are mutually exclusive declaration profiles, but both refine the same raw-to-checked String read. This module prepares both model-complete capability sets after one model-validation pass and composes their existing checkers without adding another String classifier.
-/

namespace A12Kernel

/-- Compile the empty source and the regular Java-pattern fragment without a host regex capability.
Every other source is beyond this compiler, not rejected Java syntax. -/
def builtinStringPatternCompiler : StringPatternCompiler := fun source =>
  match locallyExecutableStringPatternMatcher? source with
  | some matcher => .compiled matcher
  | none => .unsupported

inductive FlatStringContextPreparationError where
  | model (error : ResolveError)
  | pattern (error : DeclaredStringPatternElabError)
  | custom (error : CustomFieldTypeElabError)
  deriving Repr, DecidableEq

inductive FlatStringContextEvaluationError where
  | preparation (error : FlatStringContextPreparationError)
  | condition (error : ElabError)
  deriving Repr, DecidableEq

/-- The two mutually exclusive prepared String capabilities for one validated flat model. -/
structure PreparedFlatStringContext (model : FlatModel)
    (compilePattern : StringPatternCompiler) where
  world : World
  patterns : PreparedFlatStringPatterns model compilePattern
  customFields : PreparedFlatCustomFields model

namespace PreparedFlatStringContext

/-- Registered custom checking owns custom declarations; every other declaration falls through to the model-complete ordinary-pattern context. -/
def checkContext
    (prepared : PreparedFlatStringContext model compilePattern)
    (locale : String) (raw : RawFlatContext) : FlatContext :=
  prepared.customFields.checkContextOver locale
    (prepared.patterns.checkContext raw) raw

end PreparedFlatStringContext

/-- Read the model check from the evidence in scope (`FlatModel.Validity`), then prepare every ordinary declared matcher and registered custom validator against that exact model. -/
def prepareFlatStringContext (world : World)
    (compilePattern : StringPatternCompiler) (model : FlatModel) [FlatModel.Validity model] :
    Except FlatStringContextPreparationError
      (PreparedFlatStringContext model compilePattern) :=
  match hModel : model.validated with
  | .error error => .error (.model error)
  | .ok () =>
      match prepareDeclaredStringPatterns compilePattern model.fields with
      | .error error => .error (.pattern error)
      | .ok patterns =>
          match prepareCustomDeclarations world model.fields with
          | .error error => .error (.custom error)
          | .ok customFields =>
              let modelWellFormed : model.validate.isOk = true := by
                rw [FlatModel.validate_of_validated hModel]
                rfl
              .ok {
                world
                patterns := { fields := patterns, modelWellFormed }
                customFields := { fields := customFields }
              }

/-- Prepare both String capability families, elaborate against the same model, and evaluate through their one shared checked context. -/
def elaborateAndEvalFull
    (compilePattern : StringPatternCompiler) (locale : String)
    (model : FlatModel) (world : World) (declaringGroup : GroupPath)
    (raw : RawFlatContext) (hasContent : Bool)
    (condition : SurfaceCondition) :
    Except FlatStringContextEvaluationError Verdict := do
  let prepared ←
    (prepareFlatStringContext world compilePattern model).mapError .preparation
  let checked ←
    (elaborate model declaringGroup condition).mapError .condition
  pure (checked.core.evalFull
    ((prepared.checkContext locale raw).withWorld world) hasContent)

/-- Truth-only leaf projection under the full-validation row gate. Use the effectful convenience boundary or mixed rule runner when runtime failure is observable. -/
def CheckedStringPatternCondition.evalFull (checked : CheckedStringPatternCondition model compilePattern)
    (prepared : PreparedFlatStringContext model compilePattern)
    (raw : RawFlatContext) (hasContent : Bool) (locale : String := "en_US") : Verdict :=
  if hasContent then
    checked.evalSelected (prepared.checkContext locale raw)
  else
    .notFired

inductive PreparedStringPatternEvaluationError where
  | preparation (error : FlatStringContextPreparationError)
  | condition (error : StringPatternConditionElabError)
  | execution (fault : StringPatternRuntimeFault)
  deriving Repr, DecidableEq

/-- Prepare every declared field pattern, elaborate the authored pattern leaf against the same model, and evaluate through that complete checked context. -/
def elaborateAndEvalStringPatternFull
    (compilePattern : StringPatternCompiler) (model : FlatModel)
    (rowGroup : GroupPath) (raw : RawFlatContext) (hasContent : Bool)
    (surface : SurfaceStringPatternCondition) (world : World := { now := { epochMillis := 0 } })
    (locale : String := "en_US") :
    Except PreparedStringPatternEvaluationError Verdict := do
  let prepared ←
    (prepareFlatStringContext world compilePattern model).mapError .preparation
  let checked ←
    (elaborateStringPatternCondition compilePattern model rowGroup surface)
      |>.mapError .condition
  if !hasContent then return .notFired
  (checked.pattern.evalResolved checked.op
    ((prepared.checkContext locale raw).resolveDirectStringComparisonOperand checked.field)).mapError .execution

end A12Kernel
