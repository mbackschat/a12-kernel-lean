module

public import A12Kernel.Elaboration.DateRangeOverlap

public section

/-! # Unconfigured yearless DateRange overlap

A model with no Base Year cannot complete a yearless DATE_RANGE declaration, and the Kernel
compares such ranges as month/day labels rather than refusing them. This capsule owns that
admission and evaluation separately from the Base-Year-completed route, because the two
retain different domains: the completed route yields exact instants, and this one must never
manufacture a year.

Every field an operand reaches must be declared yearless, and a list mixing a year-bearing
operand with a yearless one is refused here because the Kernel refuses it statically: with no
Base Year to complete the yearless side, the format/year agreement gate in
`A12Kernel.Elaboration.DateRangeOverlap` rejects the whole list. A configured model completes the
value instead, so a mixed list there is admitted and belongs to the exact route. The singular
operator refuses every group carrier, while the plural list admits one by its expansion.
-/

namespace A12Kernel

/-- The two yearless component shapes an unconfigured declaration can denote. -/
inductive YearlessOverlapShape where
  | month
  | monthDay
  deriving Repr, DecidableEq

namespace YearlessOverlapShape

/-- Recognize a yearless stored-input profile under either of its declared spellings. -/
def ofInputFormat? : DateRangeInputFormat → Option YearlessOverlapShape
  | .yearlessMonth => some .month
  | .yearlessMonthDay | .yearlessDayMonthDotted => some .monthDay
  | _ => none

end YearlessOverlapShape

/-- Static refusal while checking an unconfigured yearless overlap operand. -/
inductive YearlessDateRangesOverlapElabError where
  | source (cause : DateRangesOverlapElabError)
  | baseYearConfigured (path : List String)
  | notYearless (path : List String) (format separator : String)
  | unsupportedReadForm (path : List String) (form : FieldEntityReadForm)
  | groupsNotAllowed (path : GroupPath)
  /-- A group carrier on the plural list whose expansion is empty or holds a declaration this route
  does not certify. The Kernel admits a group there, so this route-local refusal claims no class. -/
  | groupNotYearless (path : GroupPath)
  /-- A plural scalar slot holding a star, a filtered star or a group. The canonical route's slot draws
  `MVK_INVALID_PARAMETER_FOR_DATE_RANGE_COMPARISON`, but no row places such an operand in this
  route's slot, so no class is claimed. -/
  | pluralScalarNotDirect (path : List String)
  /-- A plural `In` list operand whose base type differs from the scalar's, asked by the same list
  gates as on the canonical route and ahead of the scalar's year interpretation
  ([checkpoint](../../docs/sources/group-list-and-capacity-probes.md#src-overlap-field-walk-order)). -/
  | listVaryingBaseType (path : List String)
  deriving Repr, DecidableEq

/-- One direct stored field whose declaration is yearless in a model with no Base Year. -/
structure CheckedYearlessDateRangeOverlapField (model : FlatModel)
    extends CheckedDateRangeInputField where
  private mk ::
  shape : YearlessOverlapShape
  shapeOwned : YearlessOverlapShape.ofInputFormat? format = some shape
  modelUnconfigured : model.baseYear = none

/-- Certify one operand: the declaration must be a yearless profile and the model must supply no Base Year, because a configured model completes the value instead and belongs to the exact route. -/
def certifyYearlessDateRangeOverlapField (model : FlatModel)
    (declaration : FlatFieldDecl) :
    Except YearlessDateRangesOverlapElabError
      (CheckedYearlessDateRangeOverlapField model) := do
  let checked ← (certifyDateRangeInputField declaration).mapError fun
    | .notDateRange path actual => .source (.sourceNotDateRange path actual.surfaceKind)
    | .unsupportedPolicy path format separator =>
        .source (.unsupportedPolicy path format separator)
    | .incoherentCore => .source .incoherentCore
  (refuseDateRangeOverlapYearInterpretation declaration checked.policy).mapError .source
  match hShape : YearlessOverlapShape.ofInputFormat? checked.format with
  | none =>
      throw (.notYearless declaration.path checked.policy.format
        checked.policy.separator)
  | some shape =>
      if hModel : model.baseYear = none then
        pure { checked with shape, shapeOwned := hShape, modelUnconfigured := hModel }
      else
        throw (.baseYearConfigured declaration.path)

/-- Runtime refusal while resolving an admitted unconfigured yearless operand. -/
inductive YearlessDateRangesOverlapEvaluationError where
  | addressing (cause : CheckedAddressingError)
  | incoherentDirectOperand (count : Nat)
  | sourceValueProfile (address : CellAddr) (value : DateRangeCellValue)
  | sourceValueKind (address : CellAddr)
  deriving Repr, DecidableEq

/-- Project this route's evaluation failure into the shared addressing channel a condition leaf
carries. The two payload classes name a stored value that contradicts its own certificate, which no
checked source can produce, and the incoherent-extent class names a direct operand that resolved to
other than one cell; all three report at the offending address rather than being dropped. -/
def YearlessDateRangesOverlapEvaluationError.toAddressing (fallback : CellAddr) :
    YearlessDateRangesOverlapEvaluationError → CheckedAddressingError
  | .addressing error => error
  | .sourceValueProfile address _ | .sourceValueKind address =>
      CheckedAddressingError.operandPayload address
  | .incoherentDirectOperand _ =>
      CheckedAddressingError.operandPayload fallback

/-- The Kernel classes this route reports. The yearless certification failures are local ingestion
insufficiency with no established class; a shape or group refusal keeps the exact owner's class. -/
def YearlessDateRangesOverlapElabError.diagnostic? :
    YearlessDateRangesOverlapElabError → Option KernelStaticDiagnostic
  | .source cause => cause.diagnostic?
  | .groupsNotAllowed _ => some KernelStaticDiagnostic.noGroupsAllowed
  | .listVaryingBaseType _ => some KernelStaticDiagnostic.varyingTypesNotAllowed
  | .baseYearConfigured _ | .notYearless _ _ _ | .groupNotYearless _
  | .unsupportedReadForm _ _ | .pluralScalarNotDirect _ => none

namespace CheckedYearlessDateRangeOverlapField

/-- Project one addressed cell into a yearless slot. An empty, unavailable, or poisoned cell is skipped exactly as on the exact route; an exact cell is refused here rather than compared, because it belongs to the completed route. Shared by the direct and starred operand shapes. -/
def slotFor (addressed : CheckedAddressedCell) :
    Except YearlessDateRangesOverlapEvaluationError
      (OverlapSlot YearlessInterval) :=
  match observeCell .validation addressed.cell with
  | .empty | .unknown _ | .poison _ => pure .skipped
  | .value (Value.dateRange (.yearlessMonth start finish)) =>
      pure (.kept (YearlessInterval.ofMonthPair start finish))
  | .value (Value.dateRange (.yearlessMonthDay start finish)) =>
      pure (.kept (YearlessInterval.ofMonthDayPair start finish))
  | .value (Value.dateRange value) =>
      throw (.sourceValueProfile addressed.address value)
  | .value _ => throw (.sourceValueKind addressed.address)

/-- Selected absence and failure skip without inventing an address; successful selection uses the
same addressed slot projection as a direct field (spec/07 §3, spec/08 §4.2). -/
def operandOfCore (core : ResolvedDateRangeOverlapCore) :
    Except YearlessDateRangesOverlapEvaluationError
      (OverlapOperand YearlessInterval) := do
  match core with
  | .addressed core =>
      pure { slots := ← core.addressedCells.mapM slotFor, hasFilter := core.hasHaving }
  | .selected (.value cells) =>
      pure { slots := ← cells.mapM slotFor, hasFilter := false }
  | .selected .empty | .selected (.unknown _) | .selected (.poison _) =>
      pure { slots := [.skipped], hasFilter := false }

/-- Resolve one admitted operand's single addressed cell into its yearless slot. -/
def resolveCheckedSlotAt
    (source : CheckedYearlessDateRangeOverlapField model)
    (document : CheckedDocument model) (outer : Env) :
    Except YearlessDateRangesOverlapEvaluationError
      (OverlapSlot YearlessInterval) := do
  let core ←
    (document.resolveCheckedDirectEntityOperandCoreAt outer
      source.declaration.id) |>.mapError .addressing
  match core.addressedCells with
  | [addressed] => slotFor addressed
  | addressed => throw (.incoherentDirectOperand addressed.length)

/-- Resolve one admitted operand at the reading row, retaining its single concrete address. A direct
yearless field carries no filter. A declaration crossing no repeatable level addresses identically at
every environment, so the scalar route is this function at the empty one. -/
def resolveCheckedValidationAt
    (source : CheckedYearlessDateRangeOverlapField model)
    (document : CheckedDocument model) (outer : Env) :
    Except YearlessDateRangesOverlapEvaluationError
      (OverlapOperand YearlessInterval) := do
  let slot ← source.resolveCheckedSlotAt document outer
  pure { slots := [slot], hasFilter := false }

/-- The scalar instance: a direct operand read at the document root. -/
def resolveCheckedValidation
    (source : CheckedYearlessDateRangeOverlapField model)
    (document : CheckedDocument model) :
    Except YearlessDateRangesOverlapEvaluationError
      (OverlapOperand YearlessInterval) :=
  source.resolveCheckedValidationAt document []

end CheckedYearlessDateRangeOverlapField

/-- One group carrier whose complete recursive expansion is nonempty and entirely yearless. -/
structure CheckedYearlessDateRangeEntityGroup (model : FlatModel) where
  source : CheckedEntityGroupSource model
  first : CheckedYearlessDateRangeOverlapField model
  rest : List (CheckedYearlessDateRangeOverlapField model)
  expansionAllYearless :
    (model.groupSubtreeFields source.groupPath).all
      (fun declaration =>
        (certifyYearlessDateRangeOverlapField model declaration).toOption.isSome)
      = true

/-- One admitted unconfigured yearless operand: a stored or selected field, or a starred field whose declaration is yearless. A filter makes a firing that reaches the operand an omission. A group carrier contributes every yearless declaration in its recursive expansion. -/
inductive CheckedYearlessDateRangeOverlapOperand (model : FlatModel) where
  | direct (source : CheckedYearlessDateRangeOverlapField model)
  | indexed (selection : CheckedSemanticIndexSource model)
      (source : CheckedYearlessDateRangeOverlapField model)
  | star (path : CheckedStarFieldPath model)
      (source : CheckedYearlessDateRangeOverlapField model)
      (filter : Option CorrelatedHaving)
  | group (source : CheckedYearlessDateRangeEntityGroup model)
  | keyed (selection : CheckedKeyedEntityExtent model)
      (first : CheckedYearlessDateRangeOverlapField model)
      (rest : List (CheckedYearlessDateRangeOverlapField model))

namespace CheckedYearlessDateRangeOverlapOperand

/-- The certified yearless declaration behind either shape. -/
def source? : CheckedYearlessDateRangeOverlapOperand model →
    Option (CheckedYearlessDateRangeOverlapField model)
  | .direct source | .indexed _ source | .star _ source _ => some source
  | .group _ => none
  | .keyed selection first _ => match selection.target with
      | .star _ => some first
      | .group _ | .starredGroup _ => none

/-- Whether this operand carries an authored filter, which is what makes a firing that reaches it an omission. -/
def hasFilter : CheckedYearlessDateRangeOverlapOperand model → Bool
  | .direct _ | .indexed .. | .keyed .. | .star _ _ none | .group _ => false
  | .star _ _ (some _) => true

/-- Resolve the operand's addressed cells into yearless slots. A direct field contributes exactly one; a star contributes one per instantiated row in canonical address order, so an empty row becomes a skipped slot rather than disappearing. -/
def resolveCheckedValidation
    (operand : CheckedYearlessDateRangeOverlapOperand model)
    (document : CheckedDocument model) (outer : Env)
    (world : Option World := none) (traversalMode : FilterTraversalMode := .dense)
    (selected : SelectedIndexPreliminaries document := .direct document) :
    Except YearlessDateRangesOverlapEvaluationError
      (OverlapOperand YearlessInterval) :=
  match operand with
  | .direct source => source.resolveCheckedValidationAt document outer
  | .indexed selection _ => do
      let core ← resolveSelectedOverlapCore selection document outer selected |>.mapError .addressing
      CheckedYearlessDateRangeOverlapField.operandOfCore core
  | .keyed selection _ _ => do
      let core ← resolveKeyedOverlapCore selection document outer selected |>.mapError .addressing
      CheckedYearlessDateRangeOverlapField.operandOfCore core
  | .star path _ filter => do
      let core ←
        (path.resolveCheckedValidationEntityOperandCore (world := world) (traversalMode := traversalMode) document outer filter)
          |>.mapError .addressing
      let slots ← core.addressedCells.mapM
        CheckedYearlessDateRangeOverlapField.slotFor
      pure { slots, hasFilter := filter.isSome }
  | .group source => do
      let declarations :=
        (source.first :: source.rest).map (·.declaration)
      let core ← document.resolveCheckedGroupEntityOperandCore outer
        source.source.boundLevelCount declarations
        |>.mapError .addressing
      let slots ← core.addressedCells.mapM
        CheckedYearlessDateRangeOverlapField.slotFor
      pure { slots, hasFilter := false }

end CheckedYearlessDateRangeOverlapOperand

/-- Certify one group carrier: every declaration in its complete recursive expansion must be yearless, and the expansion must be nonempty. A subtree carrying any other kind or an exact profile is refused rather than silently narrowed. -/
def certifyYearlessDateRangeEntityGroup (model : FlatModel)
    (source : CheckedEntityGroupSource model) :
    Except YearlessDateRangesOverlapElabError
      (CheckedYearlessDateRangeEntityGroup model) :=
  if hAll : (model.groupSubtreeFields source.groupPath).all
      (fun declaration =>
        (certifyYearlessDateRangeOverlapField model declaration).toOption.isSome)
      = true then
    match (model.groupSubtreeFields source.groupPath).filterMap
        (fun declaration =>
          (certifyYearlessDateRangeOverlapField model declaration).toOption) with
    | [] => throw (.groupNotYearless source.groupPath)
    | first :: rest =>
        pure { source, first, rest, expansionAllYearless := hAll }
  else
    throw (.groupNotYearless source.groupPath)

/-- Certify one authored operand for the unconfigured yearless route. Non-stored read forms are refused here rather than guessed, and a group carrier is certified by its whole expansion. -/
def certifyYearlessDateRangeOverlapOperand (model : FlatModel) [FlatModel.Validity model]
    (declaringGroup : GroupPath) (operand : ResolvedFieldEntityOperand model)
    (bindingGroup : GroupPath := declaringGroup) :
      Except YearlessDateRangesOverlapElabError
        (CheckedYearlessDateRangeOverlapOperand model) := match operand with
  | .indexed source _ => .indexed source <$>
      certifyYearlessDateRangeOverlapField model source.targetDeclaration
  | .keyed source _ => do
      let fields ← source.declarations.mapM (certifyYearlessDateRangeOverlapField model)
      match fields with
      | [] => throw (.groupNotYearless source.entityPath)
      | first :: rest => pure (.keyed source first rest)
  | .field declaration .stored =>
      .direct <$> certifyYearlessDateRangeOverlapField model declaration
  | .field declaration form =>
      throw (.unsupportedReadForm declaration.path form)
  | .star path .stored => do
      pure (.star path
        (← certifyYearlessDateRangeOverlapField model path.declaration) none)
  | .starHaving path authored .stored => do
      let source ← certifyYearlessDateRangeOverlapField model path.declaration
      let filter ← elaborateStarHavingCore model declaringGroup path authored bindingGroup
        |>.mapError fun error => .source (.having error)
      pure (.star path source (some filter.condition))
  | .star source form | .starHaving source _ form =>
      throw (.unsupportedReadForm source.declaration.path form)
  | .group reference =>
      .group <$> certifyYearlessDateRangeEntityGroup model (.fixed reference)
  | .starredGroup source =>
      .group <$> certifyYearlessDateRangeEntityGroup model (.starred source)
  | .starredGroupPresence source =>
      .group <$>
        certifyYearlessDateRangeEntityGroup model (.starredPresence source)

/-- One admitted unconfigured yearless overlap source: the shared entity-list shape beside its
certified operands in authored order. The shape carries model validity, the multiple-slots-or-one-star
cardinality rule, exact duplicates, and ancestor overlap; this structure adds only that every operand
was certified yearless. -/
structure CheckedYearlessDateRangesOverlapSource (model : FlatModel) where
  private mk ::
  shape : CheckedFieldEntityShape model
  first : CheckedYearlessDateRangeOverlapOperand model
  rest : List (CheckedYearlessDateRangeOverlapOperand model)

namespace CheckedYearlessDateRangesOverlapSource

/-- Every certified operand in authored order. -/
def operands (checked : CheckedYearlessDateRangesOverlapSource model) :
    List (CheckedYearlessDateRangeOverlapOperand model) :=
  checked.first :: checked.rest

end CheckedYearlessDateRangesOverlapSource

/-- Apply the shared shape gates first, then the singular operator's group refusal and the shared field
walk, then certify every operand as unconfigured yearless. `scope` is the reading rule's iteration
scope, so an unstarred operand inside a level the rule iterates is admitted; every other gate is the
shared checker's and is unaware of the scope. The agreement gate remains necessary before yearless certification: one expanded
reference can contain different spellings even when all of them omit the year. -/
def elaborateYearlessDateRangesOverlapSourceIn (model : FlatModel) [FlatModel.Validity model]
    (declaringGroup : GroupPath) (scope : List RepeatableLevel)
    (authored : SurfaceFieldEntitySource) (writtenGroup : GroupPath := declaringGroup)
    (fixedTargetGroup? : Option GroupPath := none) :
    Except YearlessDateRangesOverlapElabError
      (CheckedYearlessDateRangesOverlapSource model) := do
  let shape ← elaborateFieldEntityShapeIn model declaringGroup scope authored
      (fixedTargetGroup? := fixedTargetGroup?) (writtenGroup := writtenGroup) (categoryGate := .behindRootGate)
    |>.mapError fun error => .source (.shape error)
  if let some path := firstDateRangesOverlapGroup? (shape.first :: shape.rest) then
    throw (.groupsNotAllowed path)
  (walkDateRangeOverlapFields (shape.first :: shape.rest)).mapError .source
  if !dateRangeOverlapFormatAgreement model (shape.first :: shape.rest) then
    throw (.source .dateWithAndWithoutYear)
  let first ← certifyYearlessDateRangeOverlapOperand model declaringGroup
    shape.first (fixedTargetGroup?.getD declaringGroup)
  let rest ← shape.rest.mapM
    (fun operand => certifyYearlessDateRangeOverlapOperand model declaringGroup operand (fixedTargetGroup?.getD declaringGroup))
  pure { shape, first, rest }

/-- The scalar instance: a source read where the reading rule iterates no level. -/
def elaborateYearlessDateRangesOverlapSource (model : FlatModel)
    (declaringGroup : GroupPath) (authored : SurfaceFieldEntitySource) :
    Except YearlessDateRangesOverlapElabError
      (CheckedYearlessDateRangesOverlapSource model) :=
  elaborateYearlessDateRangesOverlapSourceIn model declaringGroup [] authored

/-- Evaluate the any-pair scan over admitted unconfigured yearless operands of any admitted shape, in authored order. -/
def evaluateYearlessDateRangeOverlapOperands
    (operands : List (CheckedYearlessDateRangeOverlapOperand model))
    (document : CheckedDocument model) (outer : Env)
    (world : Option World := none)
    (selected : SelectedIndexPreliminaries document := .direct document) :
    Except YearlessDateRangesOverlapEvaluationError Verdict := do
  let resolved ← operands.mapM fun operand =>
    operand.resolveCheckedValidation (world := world) document outer (selected := selected)
  pure (evalYearlessRangesOverlap resolved)

/-- Evaluate the scalar-versus-list scan where each list entry may be any admitted operand shape, including a group carrier. The scalar is a stored or selected field. -/
def evaluateYearlessAtLeastOneDateRangeOverlapsOperands
    (scalar : CheckedYearlessDateRangeOverlapOperand model)
    (list : List (CheckedYearlessDateRangeOverlapOperand model))
    (document : CheckedDocument model) (outer : Env)
    (world : Option World := none)
    (selected : SelectedIndexPreliminaries document := .direct document) :
    Except YearlessDateRangesOverlapEvaluationError Verdict := do
  let scalarOperand ← scalar.resolveCheckedValidation (world := world) document outer (selected := selected)
  match scalarOperand.slots with
  | [slot] =>
      match slot with
      | .skipped => pure Verdict.notFired
      | .kept _ => do
          let operands ← list.mapM fun operand =>
            operand.resolveCheckedValidation (world := world) (traversalMode := .sparse) document outer
              (selected := selected)
          pure (evalAtLeastOneYearlessRangeOverlaps slot operands)
  | slots => throw (.incoherentDirectOperand slots.length)

/-- Evaluate the any-pair scan over admitted unconfigured yearless operands in authored order. -/
def evaluateYearlessDateRangesOverlap
    (sources : List (CheckedYearlessDateRangeOverlapField model))
    (document : CheckedDocument model) :
    Except YearlessDateRangesOverlapEvaluationError Verdict := do
  let operands ← sources.mapM fun source =>
    source.resolveCheckedValidation document
  pure (evalYearlessRangesOverlap operands)

end A12Kernel
