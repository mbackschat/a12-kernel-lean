module

public import A12Kernel.Elaboration.Flat.Condition
public import A12Kernel.Elaboration.JavaPatternParse

@[expose] public section

/-! # Checked flat runtime context construction -/

namespace A12Kernel

structure RawFlatContext where
  read : FieldId → RawCell

def malformedCheckedCell : CheckedCell :=
  { rawPresent := true, parsed := none, findings := [.malformed] }

/-- Recognize the empty source and every source in the Java-pattern fragment; a source outside
the fragment requires an injected host compiler. -/
def locallyExecutableStringPatternMatcher? (source : String) :
    Option (String → Bool) :=
  if source.isEmpty then
    some String.isEmpty
  else
    (JavaPattern.parse? source).map JavaPattern.matchesWhole

/-- Resolve a declaration through the fragment. Admitted sources outside it remain available only through the prepared pattern capability. -/
def FlatFieldDecl.executableStringPatternMatcher?
    (declaration : FlatFieldDecl) : Option (String → Bool) :=
  declaration.stringPatternSource.bind locallyExecutableStringPatternMatcher?

/-- Compile one raw cell through declaration-owned scalar, ordinary String-policy, locally executable declared-pattern, or closed-Enumeration admission. Registered custom Strings require their prepared overlay and fail closed here. -/
def FlatFieldDecl.checkRaw (declaration : FlatFieldDecl) (raw : RawCell) : CheckedCell :=
  match declaration.customType, declaration.policy.kind, declaration.enumeration with
  | some _, _, _ => malformedCheckedCell
  | none, .enumeration, some source =>
      match elaborateEnumeration source with
      | .ok checked => checked.checkRaw raw
      | .error _ => malformedCheckedCell
  | none, .enumeration, none => malformedCheckedCell
  | none, .string, none =>
      if declaration.stringValueMode == .raw then
        formalCheck declaration.policy raw
      else
        match declaration.stringPatternSource with
        | none =>
            declaration.stringPolicy.checkRawWithPattern none raw
        | some source =>
            if source.isEmpty then
              declaration.stringPolicy.checkRawWithPattern none raw
            else
              match declaration.executableStringPatternMatcher? with
              | some matcher =>
                  declaration.stringPolicy.checkRawWithPattern
                    (some matcher) raw
              | none => malformedCheckedCell
  | none, _, some _ => malformedCheckedCell
  | none, _, none => formalCheck declaration.policy raw

/-- A plan's check of one raw cell. -/
def FieldCheckPlan.run : FieldCheckPlan → RawCell → CheckedCell
  | .malformed, _ => malformedCheckedCell
  | .enumeration checked, raw => checked.checkRaw raw
  | .formal policy, raw => formalCheck policy raw
  | .string policy matcher, raw => policy.checkRawWithPattern matcher raw

/-- The parts of a declaration its raw-cell check reads. -/
def FlatFieldDecl.checkParts (declaration : FlatFieldDecl) : FieldCheckParts :=
  { customType := declaration.customType, policy := declaration.policy,
    stringValueMode := declaration.stringValueMode, stringPolicy := declaration.stringPolicy,
    stringPatternSource := declaration.stringPatternSource, enumeration := declaration.enumeration }

/-- The declaration with its check memo rebuilt from its current parts. A structure update keeps the memo of
the value it updates, so a reader that finishes a declaration by updates calls this once at the end; without
it every read compares the parts and falls back to `checkRaw`. -/
def FlatFieldDecl.withFreshCheck (declaration : FlatFieldDecl) : FlatFieldDecl :=
  { declaration with checkMemo := Squash.mk (Thunk.mk fun _ => FieldCheckMemo.of declaration.checkParts) }

theorem FieldCheckPlan.of_run (declaration : FlatFieldDecl) (raw : RawCell) :
    (FieldCheckPlan.of declaration.checkParts).run raw = declaration.checkRaw raw := by
  unfold FieldCheckPlan.of FlatFieldDecl.checkRaw FlatFieldDecl.checkParts FlatFieldDecl.executableStringPatternMatcher?
  dsimp only
  generalize declaration.customType = custom
  generalize declaration.enumeration = enumeration
  generalize declaration.stringPatternSource = source
  cases custom with
  | some _ => rfl
  | none =>
    cases enumeration with
    | some declared =>
        cases declaration.policy.kind <;> try rfl
        cases elaborated : elaborateEnumeration declared <;> simp [elaborated, FieldCheckPlan.run]
    | none =>
        cases declaration.policy.kind <;> try rfl
        by_cases rawMode : (declaration.stringValueMode == .raw) = true
        · simp only [rawMode, ↓reduceIte, FieldCheckPlan.run]
        · simp only [rawMode, Bool.false_eq_true, ↓reduceIte]
          cases source with
          | none => rfl
          | some text =>
              by_cases empty : text.isEmpty = true
              · simp only [empty, ↓reduceIte, FieldCheckPlan.run]
              · simp only [empty, Bool.false_eq_true, ↓reduceIte, Option.bind_some,
                  locallyExecutableStringPatternMatcher?]
                cases JavaPattern.parse? text <;> rfl

/-- The memo was built from `declaration`'s current parts. -/
def FieldCheckMemo.BuiltFrom (memo : FieldCheckMemo) (declaration : FlatFieldDecl) : Prop :=
  memo.parts.customType = declaration.customType ∧ memo.parts.policy = declaration.policy ∧
    memo.parts.stringValueMode = declaration.stringValueMode ∧ memo.parts.stringPolicy = declaration.stringPolicy ∧
    memo.parts.stringPatternSource = declaration.stringPatternSource ∧ memo.parts.enumeration = declaration.enumeration

/-- The pointer test answers at once for the memo a declaration built itself; after a structure update
replaced a part, the parts are compared. -/
instance (memo : FieldCheckMemo) (declaration : FlatFieldDecl) : Decidable (memo.BuiltFrom declaration) :=
  @instDecidableAnd _ _ (withPtrEqDecEq _ _ fun _ => inferInstance) <|
  @instDecidableAnd _ _ (withPtrEqDecEq _ _ fun _ => inferInstance) <|
  @instDecidableAnd _ _ (withPtrEqDecEq _ _ fun _ => inferInstance) <|
  @instDecidableAnd _ _ (withPtrEqDecEq _ _ fun _ => inferInstance) <|
  @instDecidableAnd _ _ (withPtrEqDecEq _ _ fun _ => inferInstance) (withPtrEqDecEq _ _ fun _ => inferInstance)

theorem FieldCheckMemo.run_of_builtFrom (memo : FieldCheckMemo) (declaration : FlatFieldDecl)
    (built : memo.BuiltFrom declaration) (raw : RawCell) : memo.plan.run raw = declaration.checkRaw raw := by
  have parts : memo.parts = declaration.checkParts := by
    obtain ⟨customType, policy, mode, stringPolicy, source, enumeration⟩ := built
    cases same : memo.parts
    simp_all [FlatFieldDecl.checkParts]
  rw [memo.plan_eq, parts, FieldCheckPlan.of_run]

/-- `checkRaw` through the declaration's memo: its plan when built from the declaration's current parts,
otherwise `checkRaw` itself. -/
def FlatFieldDecl.checkRawFast (declaration : FlatFieldDecl) (raw : RawCell) : CheckedCell :=
  Quot.lift (fun (cached : Thunk FieldCheckMemo) =>
      if cached.get.BuiltFrom declaration then cached.get.plan.run raw else declaration.checkRaw raw)
    (fun first second _ => by
      have settle : ∀ cached : Thunk FieldCheckMemo,
          (if cached.get.BuiltFrom declaration then cached.get.plan.run raw else declaration.checkRaw raw) =
            declaration.checkRaw raw := by
        intro cached
        split
        · next built => exact cached.get.run_of_builtFrom declaration built raw
        · rfl
      rw [settle first, settle second])
    declaration.checkMemo

/-- `checkRaw` stays the definition proofs reduce; its compiled form reads the memo, so a declaration's
Enumeration is checked and its pattern read once, not per cell. -/
@[csimp] theorem FlatFieldDecl.checkRaw_eq_fast : @FlatFieldDecl.checkRaw = @FlatFieldDecl.checkRawFast := by
  funext declaration raw
  unfold FlatFieldDecl.checkRawFast
  induction declaration.checkMemo using Quot.ind with
  | mk cached =>
      show _ = (if cached.get.BuiltFrom declaration then cached.get.plan.run raw else declaration.checkRaw raw)
      split
      · next built => exact (cached.get.run_of_builtFrom declaration built raw).symm
      · rfl

/-- Compile raw cells with the same unique declaration and policy used by elaboration.
    An invalid/unresolved identifier becomes malformed rather than acquiring a guessed
    default policy. -/
def FlatModel.checkContext (model : FlatModel) (raw : RawFlatContext) : FlatContext where
  read id :=
    match model.lookupUniqueId id with
    | .ok declaration => declaration.checkRaw (raw.read id)
    | .error _ => malformedCheckedCell

def elaborateAndEvalUnpreparedFull (model : FlatModel) (world : World)
    (declaringGroup : GroupPath)
    (raw : RawFlatContext) (hasContent : Bool) (condition : SurfaceCondition) :
    Except ElabError Verdict := do
  let checked ← elaborate model declaringGroup condition
  pure (checked.core.evalFull ((model.checkContext raw).withWorld world) hasContent)

/-- Full model coordinates retain fixed groups as coordinate one; repetition names only locate their bindings. -/
def FlatModel.groupCoordinates (model : FlatModel)
    (path : GroupPath) (environment : Env) : List Nat :=
  (List.range path.length).map fun depth =>
    match model.repeatableGroups.find? (·.path == path.take (depth + 1)) with
    | none => 1
    | some group => (environment.lookup group.level).getD 1

/-- `groupCoordinates` through the model's tables: occupancy asks it for every row and cell of a
document, and the scan of the repeatable groups per depth made that cost cells × groups (scaling guard,
2026-11-16). -/
def FlatModel.groupCoordinatesFast (model : FlatModel) (path : GroupPath) (environment : Env) : List Nat :=
  (List.range path.length).map fun depth =>
    match (model.repeatableGroupsAtPath (path.take (depth + 1))).head? with
    | none => 1
    | some group => (environment.lookup group.level).getD 1

@[csimp] theorem FlatModel.groupCoordinates_eq_fast : @FlatModel.groupCoordinates = @FlatModel.groupCoordinatesFast := by
  funext model path environment
  simp only [groupCoordinates, groupCoordinatesFast, repeatableGroupsAtPath_eq, List.head?_filter]

end A12Kernel
