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

/-- Recognize the empty source and every source in the regular Java-pattern fragment; a source outside
the fragment requires an injected host compiler. -/
def locallyExecutableStringPatternMatcher? (source : String) :
    Option (String → Bool) :=
  if source.isEmpty then
    some String.isEmpty
  else
    (JavaPattern.parse? source).map JavaPattern.matchesWhole

/-- Resolve a declaration through the regular fragment. Admitted sources outside it remain available only through the prepared pattern capability. -/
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
