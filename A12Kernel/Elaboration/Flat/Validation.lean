module

public import A12Kernel.Elaboration.Flat.Types
public import A12Kernel.Elaboration.Flat.Lookup
public import A12Kernel.Elaboration.Flat.RepeatedKeys

@[expose] public section

/-! # The flat model's well-formedness check

`FlatModel.validate` and the passes it runs, with the law that an instance view of a valid model is valid
(`FlatModel.validate_ok_of_joined`), which lets a view take its check from its model's. The law unfolds
`validate`, which is `@[no_expose]`, so it lives beside it; other modules read the body through `import all`. -/

namespace A12Kernel

/-- A path segment or field name is valid when it is not empty. -/
def validName (name : String) : Bool := !name.isEmpty

@[no_expose] def GroupPath.isValid (path : GroupPath) : Bool :=
  !path.isEmpty && path.all validName

private def FlatFieldDecl.hasValidPath (declaration : FlatFieldDecl) : Bool :=
  GroupPath.isValid declaration.groupPath && validName declaration.name

private def invalidDeclPath? : List FlatFieldDecl → Option (List String)
  | [] => none
  | declaration :: rest =>
      if declaration.hasValidPath then invalidDeclPath? rest else some declaration.path

private def customTypeKindMismatch? : List FlatFieldDecl → Option (List String)
  | [] => none
  | declaration :: rest =>
      match declaration.customType, declaration.policy.kind with
      | none, _ => customTypeKindMismatch? rest
      | some _, .string => customTypeKindMismatch? rest
      | some _, _ => some declaration.path

private def rawValueModeError? : List FlatFieldDecl → Option ResolveError
  | [] => none
  | declaration :: rest =>
      match declaration.stringValueMode, declaration.policy.kind,
          declaration.customType with
      | .evaluated, _, _ => rawValueModeError? rest
      | .raw, .string, none => rawValueModeError? rest
      | .raw, .string, some _ =>
          some (.rawValueModeForbidsCustomType declaration.path)
      | .raw, _, _ => some (.rawValueModeRequiresString declaration.path)

private def stringPolicyError? : List FlatFieldDecl → Option ResolveError
  | [] => none
  | declaration :: rest =>
      let policy := declaration.stringPolicy
      match declaration.policy.kind, declaration.customType with
      | .string, some _ =>
          if policy == {} then stringPolicyError? rest
          else some (.stringPolicyForbidsCustomType declaration.path)
      | .string, none =>
          if declaration.stringValueMode == .raw && !policy.lineBreaksPermitted then
            some (.rawStringRequiresLineBreakPermission declaration.path)
          else if declaration.stringValueMode == .raw && policy.minLength.any StringFieldPolicy.lengthMemberInRange then
            some (.rawStringForbidsMinimumLength declaration.path)
          else if policy.minimumExceedsMaximum then
            some (.stringMinimumExceedsMaximum declaration.path)
          else if policy.lineBreakMaximumInvalid then
            some (.lineBreakWithSingleCharacterMaximum declaration.path)
          else
            stringPolicyError? rest
      | _, _ =>
          if policy == {} then stringPolicyError? rest
          else some (.stringPolicyRequiresString declaration.path)

private def stringPatternError? : List FlatFieldDecl → Option ResolveError
  | [] => none
  | declaration :: rest =>
      match declaration.stringPatternSource, declaration.policy.kind,
          declaration.stringValueMode, declaration.customType with
      | none, _, _, _ => stringPatternError? rest
      | some _, .string, .raw, _ =>
          some (.rawStringForbidsPattern declaration.path)
      | some _, .string, .evaluated, some _ =>
          some (.stringPatternForbidsCustomType declaration.path)
      | some _, .string, .evaluated, none => stringPatternError? rest
      | some _, _, _, _ => some (.stringPatternRequiresString declaration.path)

/-- The largest `maxFractionalDigits` a Number field may declare. Measured at a12-dmkits
`ee2f5d84`: 14 is accepted and 15 refused by a plain MVK-less model check. This is the
`fieldScaleCap` of `spec/04`, not the `maxRoundingPlaces` bound on a rounding argument. -/
def declaredNumericScaleCap : Nat := 14

private def numericTargetConstraintsError? :
    List FlatFieldDecl → Option ResolveError
  | [] => none
  | declaration :: rest =>
      let constraints := declaration.numericTargetConstraints
      match declaration.policy.kind with
      | .number info =>
          -- `fieldScaleCap` before `fieldScaleOrdering`. The ordering gate refuses exactly
          -- `max >= 0 && min > max`, where an absent member reads as `0` and a *negative*
          -- maximum takes the pair out of the comparison rather than failing it (`spec/04`).
          -- Both members are `Nat` here, so the `max >= 0` conjunct is vacuous and the test
          -- below is the whole gate for every declaration this model can express. The negative
          -- maximum is therefore outside the represented universe rather than wrongly refused
          -- — do not read this arm as deciding it. An earlier comment justified the order by
          -- `0 <= min <= max <= 14`; that reading over-rejects in two directions and was
          -- corrected from a12-dmkits' measurement ([inbound](../../../docs/SOURCES.md)).
          if declaredNumericScaleCap < info.scale then
            some (.numericFractionalDigitsAboveCap declaration.path
              info.scale declaredNumericScaleCap)
          else if info.scale < constraints.minFractionalDigits then
            some (.numericMinimumFractionalDigitsExceedMaximum declaration.path
              constraints.minFractionalDigits info.scale)
          else
            match constraints.maxIntegerDigits with
            | some 0 => some (.numericMaximumIntegerDigitsZero declaration.path)
            | some _ | none => numericTargetConstraintsError? rest
      | .boolean | .confirm | .string | .enumeration | .temporal _ _ | .dateRange =>
          if constraints == NumericTargetConstraints.unconstrained then
            numericTargetConstraintsError? rest
          else some (.numericTargetConstraintsRequireNumber declaration.path)

private def temporalTargetPolicyError? :
    List FlatFieldDecl → Option ResolveError
  | [] => none
  | declaration :: rest =>
      match declaration.policy.kind, declaration.temporalTargetPolicy with
      | _, none => temporalTargetPolicyError? rest
      | .temporal kind components, some policy =>
          match policy.errorFor? kind components with
          | some error => some (.invalidTemporalTargetPolicy declaration.path error)
          | none => temporalTargetPolicyError? rest
      | _, some _ => some (.temporalTargetPolicyRequiresTemporal declaration.path)

private def dateRangeDeclarationPolicyError? :
    List FlatFieldDecl → Option ResolveError
  | [] => none
  | declaration :: rest =>
      match declaration.policy.kind, declaration.dateRangePolicy with
      | .dateRange, none =>
          some (.dateRangeDeclarationPolicyRequired declaration.path)
      | .dateRange, some policy =>
          match policy.error? with
          | some error =>
              some (.invalidDateRangeDeclarationPolicy declaration.path error)
          | none => dateRangeDeclarationPolicyError? rest
      | _, some _ =>
          some (.dateRangeDeclarationPolicyRequiresDateRange declaration.path)
      | _, none => dateRangeDeclarationPolicyError? rest

private def enumerationDeclarationError? :
    List FlatFieldDecl → Option ResolveError
  | [] => none
  | declaration :: rest =>
      match declaration.policy.kind, declaration.enumeration with
      | .enumeration, none => some (.enumerationDeclarationRequired declaration.path)
      | .enumeration, some source =>
          if source.consistencyFindings then enumerationDeclarationError? rest else
          match source.validate with
          | .error error => some (.invalidEnumerationDeclaration declaration.path error)
          | .ok () => enumerationDeclarationError? rest
      | _, some _ => some (.enumerationMetadataRequiresEnumeration declaration.path)
      | _, none => enumerationDeclarationError? rest

private def invalidRepeatableGroupPath? : List RepeatableGroupDecl → Option GroupPath
  | [] => none
  | group :: rest =>
      if GroupPath.isValid group.path then invalidRepeatableGroupPath? rest else some group.path

/-- Derive the canonical outer-to-inner repeatable ancestry from declared group paths. -/
def FlatModel.repeatableScopeForGroupPath (model : FlatModel) (groupPath : GroupPath) :
    List RepeatableLevel :=
  (List.range groupPath.length).filterMap fun offset =>
    (model.repeatableGroups.find? fun group =>
      group.path == groupPath.take (offset + 1)).map (·.level)

-- Compiled through the model's tables (`A12Kernel.Elaboration.Flat.Lookup`), placed beside the
-- definition so every later use in this module compiles to the fast form.
@[csimp] theorem FlatModel.repeatableScopeForGroupPath_eq_fast :
    @repeatableScopeForGroupPath = @repeatableScopeForGroupPathFast := by
  funext model groupPath; unfold repeatableScopeForGroupPath repeatableScopeForGroupPathFast
  simp only [repeatableGroupsAtPath_eq, List.head?_filter]

private def repeatableScopeMismatch? (model : FlatModel) :
    List FlatFieldDecl →
      Option (List String × List RepeatableLevel × List RepeatableLevel)
  | [] => none
  | declaration :: rest =>
      let expected := model.repeatableScopeForGroupPath declaration.groupPath
      if declaration.repeatableScope == expected then
        repeatableScopeMismatch? model rest
      else
        some (declaration.path, expected, declaration.repeatableScope)

/-- The reserved name matched case-insensitively, spelled character-wise rather than through
    `String.toLower`: the checked-model structures carry `validate.isOk = true` as a proof field that
    callers discharge definitionally, and `toLower` does not reduce cheaply enough for that. -/
private def isReservedRootName (name : String) : Bool :=
  match name.toList with
  | [first, second] =>
      (first == 'I' || first == 'i') && (second == 'D' || second == 'd')
  | _ => false

/-- Every declared path's first segment names the root group, so this reads them all rather than
    assuming a single-root model that `FlatModel` does not enforce elsewhere. -/
private def reservedRootGroupName? (model : FlatModel) : Option String :=
  (model.fields.map (·.groupPath) ++ model.repeatableGroups.map (·.path)).findSome? fun path =>
    match path.head? with
    | some name => if isReservedRootName name then some name else none
    | none => none

/-- The declared maximum row count A12 still admits, which depends on the declaring carrier: a root
    group stops an order of magnitude below a nested one. Both bounds are measured
    ([`kf365`](../../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf365)). -/
def repeatabilityCap (path : GroupPath) : Nat :=
  if path.length ≤ 1 then 999999999 else 1999999999

private def repeatabilityAboveCap? (groups : List RepeatableGroupDecl) :
    Option (List String × Nat × Nat) :=
  groups.findSome? fun group =>
    match group.repeatability with
    | some declared =>
        let cap := repeatabilityCap group.path
        if cap < declared then some (group.path, declared, cap) else none
    | none => none

@[no_expose] def FlatModel.validate (model : FlatModel) : Except ResolveError Unit := do
  match reservedRootGroupName? model with
  | some name => throw (.reservedRootGroupName name)
  | none => pure ()
  match repeatabilityAboveCap? model.repeatableGroups with
  | some (path, declared, cap) => throw (.repeatabilityAboveCap path declared cap)
  | none => pure ()
  match invalidDeclPath? model.fields with
  | some path => throw (.invalidModelPath path)
  | none => pure ()
  match customTypeKindMismatch? model.fields with
  | some path => throw (.customTypeRequiresString path)
  | none => pure ()
  match rawValueModeError? model.fields with
  | some error => throw error
  | none => pure ()
  match stringPolicyError? model.fields with
  | some error => throw error
  | none => pure ()
  match stringPatternError? model.fields with
  | some error => throw error
  | none => pure ()
  match numericTargetConstraintsError? model.fields with
  | some error => throw error
  | none => pure ()
  match temporalTargetPolicyError? model.fields with
  | some error => throw error
  | none => pure ()
  match dateRangeDeclarationPolicyError? model.fields with
  | some error => throw error
  | none => pure ()
  match enumerationDeclarationError? model.fields with
  | some error => throw error
  | none => pure ()
  match duplicateId? model.fields with
  | some id => throw (.duplicateFieldId id)
  | none => pure ()
  match duplicatePath? model.fields with
  | some path => throw (.duplicateEntityPath path)
  | none => pure ()
  match invalidRepeatableGroupPath? model.repeatableGroups with
  | some path => throw (.invalidRepeatableGroupPath path)
  | none => pure ()
  match duplicateRepeatableGroupPath? model.repeatableGroups with
  | some path => throw (.duplicateRepeatableGroupPath path)
  | none => pure ()
  match duplicateRepeatableLevel? model.repeatableGroups with
  | some level => throw (.duplicateRepeatableLevel level)
  | none => pure ()
  let groupPaths := model.fields.map (·.groupPath) ++ model.repeatableGroups.map (·.path)
  match entityHierarchyCollision? groupPaths model.fields with
  | some (fieldPath, groupPath) =>
      throw (.entityHierarchyCollision fieldPath groupPath)
  | none => pure ()
  match repeatableScopeMismatch? model model.fields with
  | some (path, expected, actual) =>
      throw (.repeatableScopeMismatch path expected actual)
  | none => pure ()
  match invalidIndexFieldIn? model with
  | some (groupPath, field) => throw (.invalidIndexField groupPath field)
  | none => pure ()

private theorem validate_eq_ok_iff (model : FlatModel) : model.validate = .ok () ↔
    reservedRootGroupName? model = none ∧ repeatabilityAboveCap? model.repeatableGroups = none ∧
    invalidDeclPath? model.fields = none ∧ customTypeKindMismatch? model.fields = none ∧
    rawValueModeError? model.fields = none ∧ stringPolicyError? model.fields = none ∧
    stringPatternError? model.fields = none ∧ numericTargetConstraintsError? model.fields = none ∧
    temporalTargetPolicyError? model.fields = none ∧ dateRangeDeclarationPolicyError? model.fields = none ∧
    enumerationDeclarationError? model.fields = none ∧ duplicateId? model.fields = none ∧
    duplicatePath? model.fields = none ∧ invalidRepeatableGroupPath? model.repeatableGroups = none ∧
    duplicateRepeatableGroupPath? model.repeatableGroups = none ∧
    duplicateRepeatableLevel? model.repeatableGroups = none ∧
    entityHierarchyCollision? (model.fields.map (·.groupPath) ++ model.repeatableGroups.map (·.path))
      model.fields = none ∧
    repeatableScopeMismatch? model model.fields = none ∧ invalidIndexFieldIn? model = none := by
  unfold FlatModel.validate
  cases reservedRootGroupName? model <;> simp only [reduceCtorEq, false_and, true_and]
  cases repeatabilityAboveCap? model.repeatableGroups <;> simp only [reduceCtorEq, false_and, true_and]
  cases invalidDeclPath? model.fields <;> simp only [reduceCtorEq, false_and, true_and]
  cases customTypeKindMismatch? model.fields <;> simp only [reduceCtorEq, false_and, true_and]
  cases rawValueModeError? model.fields <;> simp only [reduceCtorEq, false_and, true_and]
  cases stringPolicyError? model.fields <;> simp only [reduceCtorEq, false_and, true_and]
  cases stringPatternError? model.fields <;> simp only [reduceCtorEq, false_and, true_and]
  cases numericTargetConstraintsError? model.fields <;> simp only [reduceCtorEq, false_and, true_and]
  cases temporalTargetPolicyError? model.fields <;> simp only [reduceCtorEq, false_and, true_and]
  cases dateRangeDeclarationPolicyError? model.fields <;> simp only [reduceCtorEq, false_and, true_and]
  cases enumerationDeclarationError? model.fields <;> simp only [reduceCtorEq, false_and, true_and]
  cases duplicateId? model.fields <;> simp only [reduceCtorEq, false_and, true_and]
  cases duplicatePath? model.fields <;> simp only [reduceCtorEq, false_and, true_and]
  cases invalidRepeatableGroupPath? model.repeatableGroups <;> simp only [reduceCtorEq, false_and, true_and]
  cases duplicateRepeatableGroupPath? model.repeatableGroups <;> simp only [reduceCtorEq, false_and, true_and]
  cases duplicateRepeatableLevel? model.repeatableGroups <;> simp only [reduceCtorEq, false_and, true_and]
  cases entityHierarchyCollision? (model.fields.map (·.groupPath) ++ model.repeatableGroups.map (·.path)) model.fields <;> simp only [reduceCtorEq, false_and, true_and]
  cases repeatableScopeMismatch? model model.fields <;> simp only [reduceCtorEq, false_and, true_and]
  cases invalidIndexFieldIn? model <;> simp only [reduceCtorEq]
  all_goals simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw, pure, Except.pure]


/-- A field list's scopes replaced. -/
private abbrev rescoped (scope : FlatFieldDecl → List RepeatableLevel) (fields : List FlatFieldDecl) :
    List FlatFieldDecl :=
  fields.map fun field => { field with repeatableScope := scope field }

private theorem invalidDeclPath_rescoped (scope : FlatFieldDecl → List RepeatableLevel) :
    ∀ fields, invalidDeclPath? (rescoped scope fields) = invalidDeclPath? fields
  | [] => rfl
  | field :: rest => by
      simp only [rescoped, List.map_cons, invalidDeclPath?]
      rw [← rescoped, invalidDeclPath_rescoped scope rest]
      rfl

private theorem customTypeKindMismatch_rescoped (scope : FlatFieldDecl → List RepeatableLevel) :
    ∀ fields, customTypeKindMismatch? (rescoped scope fields) = customTypeKindMismatch? fields
  | [] => rfl
  | field :: rest => by
      simp only [rescoped, List.map_cons, customTypeKindMismatch?]
      rw [← rescoped, customTypeKindMismatch_rescoped scope rest]
      rfl

private theorem rawValueModeError_rescoped (scope : FlatFieldDecl → List RepeatableLevel) :
    ∀ fields, rawValueModeError? (rescoped scope fields) = rawValueModeError? fields
  | [] => rfl
  | field :: rest => by
      simp only [rescoped, List.map_cons, rawValueModeError?]
      rw [← rescoped, rawValueModeError_rescoped scope rest]
      rfl

private theorem stringPolicyError_rescoped (scope : FlatFieldDecl → List RepeatableLevel) :
    ∀ fields, stringPolicyError? (rescoped scope fields) = stringPolicyError? fields
  | [] => rfl
  | field :: rest => by
      simp only [rescoped, List.map_cons, stringPolicyError?]
      rw [← rescoped, stringPolicyError_rescoped scope rest]
      rfl

private theorem stringPatternError_rescoped (scope : FlatFieldDecl → List RepeatableLevel) :
    ∀ fields, stringPatternError? (rescoped scope fields) = stringPatternError? fields
  | [] => rfl
  | field :: rest => by
      simp only [rescoped, List.map_cons, stringPatternError?]
      rw [← rescoped, stringPatternError_rescoped scope rest]
      rfl

private theorem numericTargetConstraintsError_rescoped (scope : FlatFieldDecl → List RepeatableLevel) :
    ∀ fields, numericTargetConstraintsError? (rescoped scope fields) = numericTargetConstraintsError? fields
  | [] => rfl
  | field :: rest => by
      simp only [rescoped, List.map_cons, numericTargetConstraintsError?]
      rw [← rescoped, numericTargetConstraintsError_rescoped scope rest]
      rfl

private theorem temporalTargetPolicyError_rescoped (scope : FlatFieldDecl → List RepeatableLevel) :
    ∀ fields, temporalTargetPolicyError? (rescoped scope fields) = temporalTargetPolicyError? fields
  | [] => rfl
  | field :: rest => by
      simp only [rescoped, List.map_cons, temporalTargetPolicyError?]
      rw [← rescoped, temporalTargetPolicyError_rescoped scope rest]
      rfl

private theorem dateRangeDeclarationPolicyError_rescoped (scope : FlatFieldDecl → List RepeatableLevel) :
    ∀ fields, dateRangeDeclarationPolicyError? (rescoped scope fields) = dateRangeDeclarationPolicyError? fields
  | [] => rfl
  | field :: rest => by
      simp only [rescoped, List.map_cons, dateRangeDeclarationPolicyError?]
      rw [← rescoped, dateRangeDeclarationPolicyError_rescoped scope rest]
      rfl

private theorem enumerationDeclarationError_rescoped (scope : FlatFieldDecl → List RepeatableLevel) :
    ∀ fields, enumerationDeclarationError? (rescoped scope fields) = enumerationDeclarationError? fields
  | [] => rfl
  | field :: rest => by
      simp only [rescoped, List.map_cons, enumerationDeclarationError?]
      rw [← rescoped, enumerationDeclarationError_rescoped scope rest]
      rfl

private theorem duplicateId_rescoped (scope : FlatFieldDecl → List RepeatableLevel) :
    ∀ fields, duplicateId? (rescoped scope fields) = duplicateId? fields
  | [] => rfl
  | field :: rest => by
      simp only [rescoped, List.map_cons, duplicateId?, List.any_map]
      rw [← rescoped, duplicateId_rescoped scope rest]
      rfl

private theorem duplicatePath_rescoped (scope : FlatFieldDecl → List RepeatableLevel) :
    ∀ fields, duplicatePath? (rescoped scope fields) = duplicatePath? fields
  | [] => rfl
  | field :: rest => by
      simp only [rescoped, List.map_cons, duplicatePath?, List.any_map]
      rw [← rescoped, duplicatePath_rescoped scope rest]
      rfl


private theorem findSome?_none_of_sublist {f : α → Option β} {small large : List α} (sub : small.Sublist large)
    (absent : large.findSome? f = none) : small.findSome? f = none := by
  rw [List.findSome?_eq_none_iff] at absent ⊢
  exact fun x member => absent x (sub.subset member)

private theorem invalidRepeatableGroupPath?_eq : ∀ groups, invalidRepeatableGroupPath? groups =
    groups.findSome? fun group => if GroupPath.isValid group.path then none else some group.path
  | [] => rfl
  | group :: rest => by
      rw [invalidRepeatableGroupPath?, List.findSome?_cons, invalidRepeatableGroupPath?_eq rest]
      split <;> rfl

private theorem duplicateRepeatableGroupPath?_eq_none : ∀ groups,
    duplicateRepeatableGroupPath? groups = none ↔ (groups.map (·.path)).Nodup
  | [] => by simp [duplicateRepeatableGroupPath?]
  | group :: rest => by
      rw [duplicateRepeatableGroupPath?, List.map_cons, List.nodup_cons,
        ← duplicateRepeatableGroupPath?_eq_none rest]
      split <;> simp_all

private theorem duplicateRepeatableLevel?_eq_none : ∀ groups,
    duplicateRepeatableLevel? groups = none ↔ (groups.map (·.level)).Nodup
  | [] => by simp [duplicateRepeatableLevel?]
  | group :: rest => by
      rw [duplicateRepeatableLevel?, List.map_cons, List.nodup_cons,
        ← duplicateRepeatableLevel?_eq_none rest]
      split <;> simp_all

private theorem eq_of_level_eq {groups : List RepeatableGroupDecl} (distinct : (groups.map (·.level)).Nodup)
    {first second : RepeatableGroupDecl} (firstMember : first ∈ groups) (secondMember : second ∈ groups)
    (same : first.level = second.level) : first = second := by
  induction groups with
  | nil => cases firstMember
  | cons head rest ih =>
      rw [List.map_cons, List.nodup_cons] at distinct
      rcases List.mem_cons.mp firstMember with isHead | firstMember <;>
        rcases List.mem_cons.mp secondMember with isHead' | secondMember
      · rw [isHead, isHead']
      · exact absurd (List.mem_map.mpr ⟨second, secondMember, by rw [← same, isHead]⟩) distinct.1
      · exact absurd (List.mem_map.mpr ⟨first, firstMember, by rw [same, isHead']⟩) distinct.1
      · exact ih distinct.2 firstMember secondMember

private theorem prefixedGroupPath?_eq_none (fieldPath : GroupPath) : ∀ groupPaths,
    prefixedGroupPath? fieldPath groupPaths = none ↔ ∀ groupPath ∈ groupPaths, fieldPath.isPrefixOf groupPath = false
  | [] => by simp [prefixedGroupPath?]
  | groupPath :: rest => by
      rw [prefixedGroupPath?]
      split <;> simp_all [prefixedGroupPath?_eq_none fieldPath rest]

private theorem entityHierarchyCollision?_eq_none (groupPaths : List GroupPath) : ∀ fields,
    entityHierarchyCollision? groupPaths fields = none ↔
      ∀ field ∈ fields, prefixedGroupPath? field.path groupPaths = none
  | [] => by simp [entityHierarchyCollision?]
  | field :: rest => by
      rw [entityHierarchyCollision?]
      split <;> simp_all [entityHierarchyCollision?_eq_none groupPaths rest]

private theorem repeatableScopeMismatch?_eq_none (model : FlatModel) : ∀ fields,
    repeatableScopeMismatch? model fields = none ↔
      ∀ field ∈ fields, field.repeatableScope = model.repeatableScopeForGroupPath field.groupPath
  | [] => by simp [repeatableScopeMismatch?]
  | field :: rest => by
      rw [repeatableScopeMismatch?]
      split <;> simp_all [repeatableScopeMismatch?_eq_none model rest]

/-- One indexed group's check in `invalidIndexField?`. -/
private def indexFieldError? (fields : List FlatFieldDecl) (group : RepeatableGroupDecl) :
    Option (GroupPath × FieldId) :=
  match group.indexField with
  | none => none
  | some field =>
      match fields.filter (fun declaration => declaration.id == field) with
      | [declaration] =>
          if declaration.groupPath == group.path && !declaration.isRawString then none
          else some (group.path, field)
      | _ => some (group.path, field)

private theorem invalidIndexField?_eq (fields : List FlatFieldDecl) : ∀ groups,
    invalidIndexField? fields groups = groups.findSome? (indexFieldError? fields)
  | [] => rfl
  | group :: rest => by
      rw [invalidIndexField?, List.findSome?_cons, invalidIndexField?_eq fields rest, indexFieldError?]
      cases group.indexField with
      | none => rfl
      | some field =>
          simp only
          generalize fields.filter (fun declaration => declaration.id == field) = kept
          rcases kept with _ | ⟨declaration, _ | ⟨_, _⟩⟩
          · rfl
          · by_cases ok : (declaration.groupPath == group.path && !declaration.isRawString) = true <;> simp [ok]
          · rfl

private theorem indexFieldError?_rescoped (scope : FlatFieldDecl → List RepeatableLevel)
    (fields : List FlatFieldDecl) (group : RepeatableGroupDecl) :
    indexFieldError? (rescoped scope fields) group = indexFieldError? fields group := by
  unfold indexFieldError?
  cases group.indexField with
  | none => rfl
  | some field =>
      have kept : (rescoped scope fields).filter (fun declaration => declaration.id == field) =
          rescoped scope (fields.filter fun declaration => declaration.id == field) := by
        rw [rescoped, rescoped, List.filter_map]; rfl
      simp only [kept]
      generalize fields.filter (fun declaration => declaration.id == field) = kept
      rcases kept with _ | ⟨declaration, _ | ⟨_, _⟩⟩ <;> rfl


private theorem find?_filter_and (p q : α → Bool) (xs : List α) :
    (xs.filter p).find? q = xs.find? fun x => p x && q x := by
  rw [List.find?_filter]
  congr 1
  funext x
  cases p x <;> cases q x <;> rfl

private theorem find?_and_of_imp {p q : α → Bool} (imp : ∀ x, p x = true → q x = true) :
    ∀ xs : List α, xs.find? (fun x => q x && p x) = xs.find? p
  | [] => rfl
  | x :: rest => by
      simp only [List.find?_cons]
      cases holds : p x
      · simp [find?_and_of_imp imp rest]
      · simp [imp x holds]

/-- Dropping the joined groups' levels from a scope derived over all groups is deriving it over the other
groups, since no two groups share a level. -/
private theorem scope_without_joined (groups : List RepeatableGroupDecl) (joined : List GroupPath)
    (distinct : (groups.map (·.level)).Nodup) (groupPath : GroupPath) :
    ((List.range groupPath.length).filterMap fun offset =>
        (groups.find? fun group => group.path == groupPath.take (offset + 1)).map (·.level)).filter
      (!((groups.filter (joined.contains ·.path)).map (·.level)).contains ·) =
    (List.range groupPath.length).filterMap fun offset =>
      ((groups.filter (!joined.contains ·.path)).find? fun group =>
        group.path == groupPath.take (offset + 1)).map (·.level) := by
  rw [List.filter_filterMap]
  congr 1
  funext offset
  generalize groupPath.take (offset + 1) = leading
  rw [find?_filter_and]
  cases found : groups.find? (fun group => group.path == leading) with
  | none =>
      have absent : groups.find? (fun group => !joined.contains group.path && group.path == leading) = none := by
        rw [List.find?_eq_none] at found ⊢
        intro group member
        simp [found group member]
      rw [absent]
      rfl
  | some group =>
      have member := List.mem_of_find?_eq_some found
      have atLeading : group.path = leading := by simpa using List.find?_some found
      by_cases isJoined : joined.contains leading = true
      · have absent : groups.find? (fun group => !joined.contains group.path && group.path == leading) = none := by
          rw [List.find?_eq_none]
          intro other _
          by_cases same : other.path = leading <;> simp_all
        have dropped : ((groups.filter (joined.contains ·.path)).map (·.level)).contains group.level = true := by
          simp only [List.contains_iff_mem, List.mem_map, List.mem_filter]
          exact ⟨group, ⟨member, by rw [atLeading]; exact List.contains_iff_mem.mp isJoined⟩, rfl⟩
        rw [absent]
        simp only [Option.map_some, Option.map_none, Option.filter, dropped, Bool.not_true]
        rfl
      · have kept : groups.find? (fun group => !joined.contains group.path && group.path == leading) = some group := by
          rw [find?_and_of_imp (fun other same => by simp_all [beq_iff_eq.mp same]), found]
        have notDropped : ((groups.filter (joined.contains ·.path)).map (·.level)).contains group.level = false := by
          rw [Bool.eq_false_iff]
          intro contained
          simp only [List.contains_iff_mem, List.mem_map, List.mem_filter] at contained
          obtain ⟨other, ⟨otherMember, otherJoined⟩, sameLevel⟩ := contained
          rw [eq_of_level_eq distinct otherMember member sameLevel, atLeading] at otherJoined
          exact isJoined (List.contains_iff_mem.mpr otherJoined)
        rw [kept]
        simp only [Option.map_some, Option.filter, notDropped, Bool.not_false]
        rfl

/-- A parallel instance view of a well-formed model is well formed: dropping repeatable groups and their
levels from every scope keeps each of `validate`'s passes clean. A joined view then needs no check of its
own, which ran once per parallel rule and made checking a model with one such rule per block grow with its
size squared (scaling guard, 2026-11-29). -/
theorem FlatModel.validate_ok_of_joined (model view : FlatModel) (joined : List GroupPath)
    (fieldsEq : view.fields = model.fields.map fun field =>
      { field with repeatableScope := (field.repeatableScope.filter
          (!((model.repeatableGroups.filter (joined.contains ·.path)).map (·.level)).contains ·)) })
    (groupsEq : view.repeatableGroups = model.repeatableGroups.filter (!joined.contains ·.path))
    (valid : model.validate = .ok ()) : view.validate = .ok () := by
  rw [validate_eq_ok_iff] at valid ⊢
  obtain ⟨root, cap, declPath, customType, rawMode, stringPolicy, stringPattern, numeric, temporal, dateRange,
    enumeration, duplicateIds, duplicatePaths, groupPaths, duplicateGroupPaths, duplicateLevels, collision,
    scopes, indexFields⟩ := valid
  have sub : view.repeatableGroups.Sublist model.repeatableGroups := groupsEq ▸ List.filter_sublist
  have rescopedEq : view.fields = rescoped (fun field => field.repeatableScope.filter
      (!((model.repeatableGroups.filter (joined.contains ·.path)).map (·.level)).contains ·)) model.fields :=
    fieldsEq
  have groupPathsEq : view.fields.map (·.groupPath) = model.fields.map (·.groupPath) := by
    rw [rescopedEq, rescoped, List.map_map]; rfl
  have pathsSub : (view.fields.map (·.groupPath) ++ view.repeatableGroups.map (·.path)).Sublist
      (model.fields.map (·.groupPath) ++ model.repeatableGroups.map (·.path)) := by
    rw [groupPathsEq]; exact (List.Sublist.refl _).append (sub.map _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold reservedRootGroupName? at root ⊢
    exact findSome?_none_of_sublist pathsSub root
  · exact findSome?_none_of_sublist sub cap
  · rw [rescopedEq, invalidDeclPath_rescoped]; exact declPath
  · rw [rescopedEq, customTypeKindMismatch_rescoped]; exact customType
  · rw [rescopedEq, rawValueModeError_rescoped]; exact rawMode
  · rw [rescopedEq, stringPolicyError_rescoped]; exact stringPolicy
  · rw [rescopedEq, stringPatternError_rescoped]; exact stringPattern
  · rw [rescopedEq, numericTargetConstraintsError_rescoped]; exact numeric
  · rw [rescopedEq, temporalTargetPolicyError_rescoped]; exact temporal
  · rw [rescopedEq, dateRangeDeclarationPolicyError_rescoped]; exact dateRange
  · rw [rescopedEq, enumerationDeclarationError_rescoped]; exact enumeration
  · rw [rescopedEq, duplicateId_rescoped]; exact duplicateIds
  · rw [rescopedEq, duplicatePath_rescoped]; exact duplicatePaths
  · rw [invalidRepeatableGroupPath?_eq] at groupPaths ⊢; exact findSome?_none_of_sublist sub groupPaths
  · rw [duplicateRepeatableGroupPath?_eq_none] at duplicateGroupPaths ⊢
    exact duplicateGroupPaths.sublist (sub.map _)
  · rw [duplicateRepeatableLevel?_eq_none] at duplicateLevels ⊢
    exact duplicateLevels.sublist (sub.map _)
  · rw [entityHierarchyCollision?_eq_none] at collision ⊢
    intro field member
    rw [rescopedEq] at member
    simp only [rescoped, List.mem_map] at member
    obtain ⟨original, originalMember, rfl⟩ := member
    have absent := collision original originalMember
    rw [prefixedGroupPath?_eq_none] at absent ⊢
    exact fun groupPath inPaths => absent groupPath (pathsSub.subset inPaths)
  · rw [repeatableScopeMismatch?_eq_none] at scopes ⊢
    intro field member
    rw [rescopedEq] at member
    simp only [rescoped, List.mem_map] at member
    obtain ⟨original, originalMember, rfl⟩ := member
    show original.repeatableScope.filter _ = view.repeatableScopeForGroupPath original.groupPath
    rw [scopes original originalMember]
    unfold FlatModel.repeatableScopeForGroupPath
    rw [groupsEq]
    exact scope_without_joined _ _ ((duplicateRepeatableLevel?_eq_none _).mp duplicateLevels) _
  · unfold invalidIndexFieldIn? at indexFields ⊢
    rw [invalidIndexField?_eq] at indexFields ⊢
    rw [rescopedEq, funext (indexFieldError?_rescoped _ model.fields)]
    exact findSome?_none_of_sublist sub indexFields

end A12Kernel
