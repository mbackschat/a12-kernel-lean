module

public import A12Kernel.Reference.Dm.LowerString
public import A12Kernel.Reference.Dm.Validate
public import A12Kernel.Reference.Dm.GeneratedComputationRule
public import A12Kernel.Reference.Dm.LowerNumeric
public import A12Kernel.Reference.Dm.LowerDocument
public import A12Kernel.Reference.Dm.LowerRows
public import A12Kernel.Elaboration.RepeatableNumberPlan
public import A12Kernel.Elaboration.MixedComputationExecution
public import A12Kernel.Elaboration.ComputationNumericGuard
public import A12Kernel.Elaboration.MixedComputationKernelOrder
public import A12Kernel.Elaboration.GuardedDocumentStep

@[expose] public section

/-! # Lowering a computation's target and guards

A computation's target is resolved from its path relative to the computation element, and each guard text,
its common precondition and every alternative's own, is parsed, syntax-checked and lowered onto the checked
condition its target's carriers take (`Compute` lowers the whole computation).
-/

namespace A12Kernel.Dm

private def scalarMembershipOp? : String → Option ValueListMembershipOp
  | "FieldValueIncludedInValueList" => some .included
  | "FieldValueNotIncludedInValueList" => some .notIncluded
  | _ => none

private def scalarMembershipSubject? : Expr → Option SurfaceTextFieldOperand
  | .entity { path, index := none, category, filter := none } => do
      let field ← path.toFieldPath?
      pure (match category with | none => .direct field | some name => .category field name)
  | _ => none

private def lowerScalarMembership (operator : ValueListMembershipOp)
    (arguments : List Argument) : Lowering SurfaceComputationPredicate := do
  let .mk subject none :: members := arguments | refuse "Guard/Membership" "subject"
  let some subject := scalarMembershipSubject? subject | refuse "Guard/Membership" "bare subject"
  let some members := members.mapM (fun | .mk expr none => some expr | _ => none)
    | refuse "Guard/Membership" "members"
  let numbers := members.mapM fun
    | .number text => (decodeNumber? text).bind fun literal =>
        if literal.authoredScale == 0 then some literal.value.num else none
    | _ => none
  let tokens := members.mapM fun | .string text => some text | _ => none
  match numbers, tokens with
  | some values, _ => pure (.scalarMembership operator subject (.numbers values))
  | _, some values => pure (.scalarMembership operator subject (.tokens values))
  | _, _ =>
      let some fields := members.mapM Expr.textFieldValue? | refuse "Guard/Membership" "bracketed members"
      pure (.scalarMembership operator subject (.fields fields))

private def lowerPatternGuard (model : FlatModel) [FlatModel.Validity model] (group : GroupPath)
    (op : StringPatternOp) (left right : Expr) :
    Lowering (SurfaceComputationConditionOf SurfaceNumericComputationAtom SurfaceComputationPredicate) := do
  let .value { path, index, category := none, filter := none } := left | refuse "Guard/Pattern" "field value"
  let some source := right.patternConstant? | refuse "Guard/Pattern" "constant source"
  match index with
  | some key => do
      let field ← lowerIndexedSource model group path key
      pure (.predicate (.indexedPattern { op, field, source }))
  | none =>
      let some field := path.toFieldPath? | refuse "Guard/Pattern" "field path"
      pure (.predicate (.pattern { op, field, source }))

/-- Lower typed guards into the shared computation condition tree. Unsupported atoms remain explicit refusals during model resolution. -/
@[no_expose] partial def lowerGuard (model : FlatModel) [FlatModel.Validity model] (group : GroupPath) (suppress : Bool := false)
    (expression : Expr) (targetGroup? : Option GroupPath := none) :
    Lowering (SurfaceComputationConditionOf SurfaceNumericComputationAtom SurfaceComputationPredicate) :=
  let filterBinding? := if expression.hasHaving then some (targetGroup?.getD group) else none
  let split? := match expression with
    | .call id arguments none none => starredGroupPairSplit? model group id arguments
    | _ => none
  if let some split := split? then lowerGuard model group suppress split targetGroup? else
  match expression with
  | .custom _ _ => refuse "CustomCondition" CalculationRefusal.invalidLanguageFeature.catalogKey
  | .call "RepetitionNotUnique" _ none _ =>
      refuse "RepetitionNotUnique" CalculationRefusal.invalidLanguageFeature.catalogKey
  | .compare .patternMatched left right => lowerPatternGuard model group .matched left right
  | .compare .patternViolated left right => lowerPatternGuard model group .violated left right
  | .parens body => lowerGuard model group suppress body targetGroup?
  | .logic op (first :: rest) => do
      let join := match op with
        | .and => SurfaceComputationConditionOf.and
        | .or => SurfaceComputationConditionOf.or
      let mut result ← lowerGuard model group suppress first targetGroup?
      for part in rest do result := join result (← lowerGuard model group suppress part targetGroup?)
      pure result
  | .call "FieldFilled" [.mk (.entity { path, index := some key, category := none, filter := none }) none] none none =>
      (.predicate ∘ .indexedFieldPresence .filled) <$> lowerIndexedSource model group path key
  | .call "FieldNotFilled" [.mk (.entity { path, index := some key, category := none, filter := none }) none] none none =>
      (.predicate ∘ .indexedFieldPresence .notFilled) <$> lowerIndexedSource model group path key
  | .call "FieldFilled" [.mk field none] none none => match field.fieldEntity? with
      | some path => pure (.fieldFilled path)
      | none => refuse "Guard" "FieldFilled operand"
  | .call "FieldNotFilled" [.mk field none] none none => match field.fieldEntity? with
      | some path => pure (.fieldNotFilled path)
      | none => refuse "Guard" "FieldNotFilled operand"
  | .call "GroupFilled" [argument@(.mk (.entity { index := some _, filter := none, .. }) none)] none none => do
      let .keyed source .stored ← lowerEntityOperand model group argument | refuse "Guard/GroupFilled" "group operand"
      pure (.predicate (.keyedGroupPresence .filled source))
  | .call "GroupNotFilled" [argument@(.mk (.entity { index := some _, filter := none, .. }) none)] none none => do
      let .keyed source .stored ← lowerEntityOperand model group argument | refuse "Guard/GroupNotFilled" "group operand"
      pure (.predicate (.keyedGroupPresence .notFilled source))
  | .call "GroupFilled" [.mk group none] none none => match group.groupReference? with
      | some reference => pure (.groupPresence .filled reference)
      | none => refuse "Guard/GroupFilled" "group operand"
  | .call "GroupNotFilled" [.mk group none] none none => match group.groupReference? with
      | some reference => pure (.groupPresence .notFilled reference)
      | none => refuse "Guard/GroupNotFilled" "group operand"
  | .call "Valid" [.mk (.call "Date" arguments none none) none] none none =>
      (.predicate ∘ .dateValidity .valid) <$> lowerScalarDateComponents model group arguments suppress
  | .call "Invalid" [.mk (.call "Date" arguments none none) none] none none =>
      (.predicate ∘ .dateValidity .invalid) <$> lowerScalarDateComponents model group arguments suppress
  | .call "Valid" [.mk (.entity { path, index := some key, category := none, filter := none }) none, .mk (.string name) none] none none => do
      pure (.predicate (.indexedTypeValidity .valid (← lowerIndexedSource model group path key) name))
  | .call "Invalid" [.mk (.entity { path, index := some key, category := none, filter := none }) none, .mk (.string name) none] none none => do
      pure (.predicate (.indexedTypeValidity .invalid (← lowerIndexedSource model group path key) name))
  | .call "Valid" [.mk field none, .mk (.string name) none] none none => do
      let some path := field.fieldEntity? | refuse "ValidType" "field operand"
      pure (.predicate (.typeValidity .valid path name))
  | .call "Invalid" [.mk field none, .mk (.string name) none] none none => do
      let some path := field.fieldEntity? | refuse "InvalidType" "field operand"
      pure (.predicate (.typeValidity .invalid path name))
  | .call "FieldValuesNotUnique" arguments none none =>
      (.predicate ∘ .uniqueness) <$> lowerEntitySource model group arguments filterBinding? suppress
  | .call "DateRangesOverlap" arguments none none =>
      (.predicate ∘ .overlap) <$> lowerEntitySource model group arguments filterBinding? suppress
  | .call "AtLeastOneDateRangeOverlaps" [scalar] (some values) none => do
      pure (.predicate (.scalarOverlap {
        scalar := ← lowerEntityOperand model group scalar (suppress := suppress)
        list := ← lowerEntitySource model group values filterBinding? suppress }))
  | .call id arguments (some values) none => do
      let some quantifier := valueListQuantifier? id | refuse ("Guard/" ++ id)
      let fields ← lowerEntitySource model group arguments filterBinding? suppress
      match values.mapM (fun | .mk (.string value) none => some value | _ => none) with
      | some literals => pure (.predicate (.tokenLiteralValueList { quantifier, fields, values := literals }))
      | none => pure (.predicate (.entityValueList {
          quantifier, fields, values := ← lowerEntitySource model group values filterBinding? suppress }))
  | .call id arguments none none => match scalarMembershipOp? id with
      | some operator => .predicate <$> lowerScalarMembership operator arguments
      | none => match fieldFillOp? id <|> starredFieldFillTwin? model group id arguments with
          | some operator => .fieldFill operator <$> lowerEntitySource model group arguments filterBinding? suppress
          | none => match groupQuantifier? id with
              | some operator => .groupFill operator <$> lowerEntitySource model group arguments filterBinding? suppress
              | none => refuse ("Guard/" ++ id)
  | expression@(.compare op left right) => do
      if let some lowered := lowerDateRangeComparison? model group op left right then
        let (operator, source) ← lowered
        return .predicate (.dateRangeComparison operator source)
      let scalarPair : Option (SurfaceComputationConditionOf SurfaceNumericComputationAtom SurfaceComputationPredicate) := do
        let left ← left.fieldValue?
        let right ← right.fieldValue?
        let declaration ← (model.resolveFieldDeclarationUnchecked group left).toOption
        let op ← op.toSurface?
        match declaration.policy.kind with
        | .boolean | .confirm | .dateRange => some (SurfaceComputationConditionOf.predicate
            (.fieldComparison op left right))
        | _ => none
      let textPair := do
        let left ← Expr.textFieldValue? left
        let right ← Expr.textFieldValue? right
        let op ← op.toSurface?
        let declaration ← (model.resolveFieldDeclarationUnchecked group left.reference).toOption
        if declaration.toTextFieldComparison?.isSome || left.projectionRef != EnumerationProjectionRef.stored then
          some (SurfaceComputationConditionOf.text op left (.inl right))
        else none
      let textSurface := (scalarPair.orElse (fun _ => textPair)).orElse fun _ => (lowerFlat model group expression).bind fun
        | .compare op field (.string expected) => some (.text op (.direct field) (.inr expected))
        | .compare op field (.boolean expected) => some (.boolean op field expected)
        | .compareEnumeration op field projection expected =>
            let source := match projection with
              | .stored => SurfaceTextFieldOperand.direct field
              | .category name => .category field name
            some (.text op source (.inr expected))
        | .compareTextFields op left right => some (.text op left (.inl right))
        | .compareFields op left right =>
            if ((model.resolveFieldDeclarationUnchecked group left).toOption.bind
                FlatFieldDecl.toTextFieldComparison?).isSome then
              some (.text op (.direct left) (.inl (.direct right)))
            else none
        | _ => none
      let stringSurface : Option (SurfaceComputationConditionOf SurfaceNumericComputationAtom SurfaceComputationPredicate) := do
        let operator ← match op with | .eq => some EqualityOp.equal | .ne => some EqualityOp.notEqual | _ => none
        let left ← (lowerSelectedStringExpr model group left).toOption
        let right ← (lowerSelectedStringExpr model group right).toOption
        if isStringExpressionComparisonOperand left || isStringExpressionComparisonOperand right then
          some (SurfaceComputationConditionOf.predicate (.selectedStringExpression operator left right))
        else none
      let tokenSurface := do
        let selected : Expr → Bool
          | .call "FirstFilledValue" _ none none => true
          | .value { index := some _, category := none, .. } => true
          | _ => false
        if !selected left && !selected right then none else do
          let operator ← match op with | .eq => some EqualityOp.equal | .ne => some .notEqual | _ => none
          let left ← (lowerTokenComparisonOperand model group filterBinding? left suppress).toOption
          let right ← (lowerTokenComparisonOperand model group filterBinding? right suppress).toOption
          let _ ← (elaborateTokenComparison model group operator left right (targetGroup?.getD group)).toOption
          some (SurfaceComputationConditionOf.predicate (.tokenComparison operator left right))
      let selectedSurface := do
        let operator ← match op with | .eq => some EqualityOp.equal | .ne => some .notEqual | _ => none
        let left ← (lowerFirstFilledComparisonOperand model group filterBinding? left suppress).toOption
        let right ← (lowerFirstFilledComparisonOperand model group filterBinding? right suppress).toOption
        let _ ← (elaborateFirstFilledComparison model group (targetGroup?.getD group)
          (if operator == .equal then .equal else .notEqual) left right).toOption
        some (SurfaceComputationConditionOf.predicate (.selectedComparison operator left right))
      let temporalSurface := do
        let operator ← op.toSurface?
        let left ← (lowerScalarTemporalExpression model group left suppress).toOption
        let right ← (lowerScalarTemporalExpression model group right suppress).toOption
        match elaborateScalarTemporalComparison model group operator.toTemporal left right targetGroup? with
        | .error (.nonTemporal _) | .error (.extremum (.firstNotTemporal _ _)) => none
        | _ => some (SurfaceComputationConditionOf.predicate
            (SurfaceComputationPredicate.temporal operator.toTemporal left right))
      match (((textSurface.orElse (fun _ => stringSurface)).orElse (fun _ => tokenSurface)).orElse
          (fun _ => selectedSurface)).orElse (fun _ => temporalSurface) with
      | some surface => pure surface
      | none => do
          let some operator := op.toNumeric? | refuse "Comparison" "operator"
          let atom := fun expression => lowerCompleteComputationNumericAtom model group expression filterBinding? suppress
          pure (.numeric {
            op := operator
            left := ← lowerNumericExpr atom (lowerNumericFieldAtom model group atom) left
            right := ← lowerNumericExpr atom (lowerNumericFieldAtom model group atom) right
            suppressExactScaleWarning := suppress })
  | other => refuse ("Guard/" ++ other.construct)


def parsedComputationText (language : Language) (text : String) : Lowering Text :=
  match parseText language text with
  | .ok text => pure text
  | .error error => refuse "Syntax" error.errorClass.code

/-- An alternative's precondition text, which is refused when empty. See `alternativeGuard`. -/
def alternativeGuardText (resolve : String → Lowering α) (text : String) : Lowering α :=
  if text.isEmpty then refuse "Syntax" SyntaxErrorClass.unexpectedToken.code else resolve text

/-- An alternative's own precondition, none when the member is absent. A member written empty is no absent
one: it draws the unexpected-token class on kernel 31.1.1, where the parser's empty-text class is the common
precondition's and the operation's (spec/01 §1.2, a12-dmkits `CheckerEmptyMemberAgreementTest` at
`1124b523f`). -/
def alternativeGuard (resolve : String → Lowering α) : Option String → Lowering (Option α)
  | none => pure none
  | some text => some <$> alternativeGuardText resolve text

/-- The declaration a computation targets. Its path is relative to the computation element. -/
def targetOf (language : Language) (model : FlatModel) (computation : DmComputation) :
    Lowering FlatFieldDecl := do
  -- A target naming a group, its own included, is one naming no field: the converter drops such a
  -- computation with its not-found sentence on kernel 31.3.1 (`convertModel`; 31.3.1 Letter J §8), so this
  -- arm answers only a caller that lowers a computation the reader never keeps.
  if (lexicalErrorPath computation.group computation.targetRelPath).any model.hasGroupPath then
    refuse "GroupTarget" computation.targetRelPath
  let parsedPath := parseModelPath language computation.targetRelPath
  -- A computed field whose own name holds a dot or a colon is still the target: its path draws the
  -- invalid-field-name class later, not the parser's (2026-10-21 §2.11).
  if let .error error := parsedPath then
    if error.errorClass != .lexer then
      if let some named := lexicalErrorPath computation.group computation.targetRelPath then
        if let some field := model.fields.find? fun field => field.groupPath ++ [field.name] == named &&
            (field.name.contains '.' || field.name.contains ':') then
          return field
  let path ← match parsedPath with
    | .ok path => pure path
    | .error error => refuse "Target" error.errorClass.code
  -- The path is written from the element, one step below its group; a relative path without that
  -- step is outside every retained model, so it is refused rather than read at the group.
  if !path.absolute && path.ups == 0 then refuse "Target" computation.targetRelPath
  let relative := if path.absolute then path else { path with ups := path.ups - 1 }
  let some field := relative.toFieldPath? | refuse "Target" computation.targetRelPath
  elaborated "Target" (model.resolveFieldDeclarationUnchecked computation.group field)

/-- A refused computation leaves its whole target's alternative table incomplete, even when
another computation for that target lowers. Resolve identity rather than comparing final names;
the split-target rows in `src-group-conditional-profiles` expose both false matches and divergence. -/
def hasRefusedComputationTarget (language : Language) (model : FlatModel)
    (refused : List DmComputation) (target : FieldId) : Bool :=
  refused.any fun computation =>
    (targetOf language model computation).toOption.any (·.id == target)

/-- Keep the ordinary refusal unless the joined route reached its guard's target ban: the ordinary
reader cannot bind the joined operand, so only the joined route sees that reference. -/
def Refusal.orGuardBan (ordinary joined : Refusal) : Refusal :=
  if joined.construct == "ParallelGuard" then joined else ordinary

/-- Parse, syntax-check and lower one guard text against `model`. -/
def guardSurface (language : Language) (model : FlatModel) [FlatModel.Validity model] (computation : DmComputation)
    (target : FlatFieldDecl) (suppress : Bool) (text : String) :
    Lowering (SurfaceComputationConditionOf SurfaceNumericComputationAtom SurfaceComputationPredicate) := do
  let guard := (← parsedComputationText language text).body
  if !guard.parensLegal true then refuse "Syntax" SyntaxErrorClass.unexpectedToken.code
  lowerGuard model computation.group suppress guard (some target.groupPath)

def computationGuardRefusal (error : CheckedComputationConditionElabError) : Refusal := {
  construct := "Guard"
  detail := (match error with
    | .predicate (.overlap cause) => cause.diagnostic?
    | _ => none).map KernelStaticDiagnostic.kernelCode |>.getD (oneLine ((repr error).pretty 100000)) }

/-- The resolved common precondition and every alternative's own guard, kept apart because the
tables judge an alternative's guardedness by its own guard alone. -/
def computationGuards (language : Language) (model : FlatModel) [FlatModel.Validity model] (computation : DmComputation)
    (target : FlatFieldDecl) (suppress : Bool) :
    Lowering (Option (CheckedComputationCondition model) × List (Option (CheckedComputationCondition model))) := do
  let resolve (text : String) : Lowering (CheckedComputationCondition model) := do
    let surface ← guardSurface language model computation target suppress text
    (model.elaborateCheckedComputationCondition computation.group target.groupPath surface).mapError computationGuardRefusal
  let common ← computation.commonPrecondition.mapM resolve
  let own ← computation.alternatives.mapM (alternativeGuard resolve ·.precondition)
  pure (common, own)

end A12Kernel.Dm
