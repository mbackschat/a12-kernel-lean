module

public import Lean.Data.Json
public import A12Kernel.Elaboration.CustomValidationInvocation
public import A12Kernel.Elaboration.Flat.Context

@[expose] public section

/-! # The host callbacks a kernel-probe request declares

A probe request may declare the host's custom conditions and custom field validators in a declarative
vocabulary, so that every input of a Kernel run is reproducible from the request's bytes (a12-dmkits
`KERNEL-PROBE-SPEC.md` and its `DeclarativeCustomConditions` and `DeclarativeCustomFieldTypes` at the
measurement pin, [sources](../../../docs/SOURCES.md)). These readers give the same declarations their Lean
meaning, for the replay and for sample acceptance alike.

A name the request does not declare stays unregistered on both sides: a reached condition then fails its
rule, and a filled custom cell of that type fails the whole full validation, as spec/11 §14 and spec/06 A.3
state. -/

namespace A12Kernel.Dm.DeclaredCallbacks

open Lean

/-- One concrete cell in A12's `DocumentPointer` spelling, `Form/Rows[2]/Label` with each omitted
repetition `[1]`, as the probe's `whenFilled` names it. An index stands only on a repeatable group and is
closed by its bracket; a wildcard `[0]` names no cell. An index beyond the group's capacity still names its
cell, since the callback's view reads such a row (spec/11 B.3). -/
def pointerCell (model : FlatModel) (pointer : String) : Option CellAddr := do
  let parts ← (pointer.splitOn "/").mapM fun segment =>
    match segment.splitOn "[" with
    | [name] => some (name, none)
    | [name, index] => do
        if !index.endsWith "]" then none
        let n ← (index.dropEnd 1).toString.toNat?
        if n == 0 then none else some (name, some n)
    | _ => none
  let field ← model.fields.find? fun declaration =>
    declaration.groupPath ++ [declaration.name] == parts.map (·.1)
  let repeatableDepths ← field.repeatableScope.mapM fun level =>
    (model.repeatableGroups.find? (·.level == level)).map (·.path.length)
  if parts.zipIdx.any fun ((_, index), position) => index.isSome && !repeatableDepths.contains (position + 1) then
    none
  let path ← repeatableDepths.mapM fun depth => (parts[depth - 1]?).map (·.2.getD 1)
  pure { field := field.id, path }

/-- The request's declared custom conditions as the host's one factory: `returns` answers a constant,
`whenFilled` whether the named cell holds a stored text, and any other name is unregistered. A placed empty
or blank text counts as filled, since the callback's data view hands it over where only an absent cell reads
as none (k22-static-s6-2026-10-24, `when-filled`); a repeatable cell reads the same way whatever the call's
relevant set (k22-runtime-r7-2026-10-24, `rB`). -/
def conditions (model : FlatModel) (request : Json) : Except String (CustomValidationRegistry model) := do
  let .ok declared := request.getObjVal? "customConditions" | pure {}
  let .obj entries := declared | throw "customConditions is no object"
  let answers ← entries.toList.mapM fun (name, spec) => do
    -- An answer key this reader does not know would otherwise be read as one it does.
    let .obj members := spec | throw s!"{name} is no object"
    if let some key := members.toList.find? (!["returns", "whenFilled"].contains ·.1) then
      throw s!"{name} declares an unknown key {key.1}"
    match spec.getObjValAs? Bool "returns", spec.getObjValAs? String "whenFilled" with
    | .ok value, .error _ => pure (name, fun (_ : CustomValidationInvocation model) => value)
    | .error _, .ok pointer =>
        match pointerCell model pointer with
        | some cell => pure (name, fun (input : CustomValidationInvocation model) =>
            (input.data.storedTextAt cell).isSome)
        | none => throw s!"whenFilled {pointer} names no cell"
    | _, _ => throw s!"{name} must declare exactly one of returns and whenFilled"
  pure { configured := some fun name => (answers.find? (·.1 == name)).map (·.2) }

/-- One declared type's check, in the probe's order: the whole value against the type's pattern, then the
type's length bounds, then the field's effective bounds the Kernel hands the call, its declared ones or 1
and 999 (spec/06 A.3), which a `Valid` or `Invalid` call leaves absent. Lengths count UTF-16 code units, as `String.length` does on the JVM. A rejection's project code names
the failed gate, `customFieldType.pattern` through `field.maxLength`. -/
private def typeCheck (matcher : Option (String → Bool)) (typeMin typeMax : Option Nat) :
    RegisteredCustomFieldValidator := fun value context =>
  let length := utf16CodeUnitLength value
  let bound (source : String) (min max : Option Nat) : Option RegisteredCustomRejection :=
    if min.any (length < ·) then some { projectCode := s!"{source}.minLength" }
    else if max.any (length > ·) then some { projectCode := s!"{source}.maxLength" }
    else none
  if matcher.any (! · value) then some { projectCode := "customFieldType.pattern" }
  else (bound "customFieldType" typeMin typeMax).orElse fun _ =>
    bound "field" context.minLength context.maxLength

/-- The request's declared custom field types as the host's validator lookup; any other name is
unregistered. A declared pattern must lie in the regular Java fragment this repository executes, and a type
whose minimum exceeds its maximum is refused, as the probe refuses it. -/
@[no_expose] def fieldTypes (request : Json) : Except String (String → Option RegisteredCustomFieldValidator) := do
  let .ok declared := request.getObjVal? "customFieldTypes" | pure fun _ => none
  let .obj entries := declared | throw "customFieldTypes is no object"
  let types ← entries.toList.mapM fun (name, spec) => do
    let .obj members := spec | throw s!"{name} is no object"
    if let some key := members.toList.find? (!["minLength", "maxLength", "pattern"].contains ·.1) then
      throw s!"{name} declares an unknown key {key.1}"
    let bound (key : String) : Except String (Option Nat) := match spec.getObjVal? key with
      | .error _ => pure none
      | .ok value => match value.getNat? with
        | .ok n => pure (some n)
        | .error _ => throw s!"{name}.{key} is no natural number"
    let min ← bound "minLength"
    let max ← bound "maxLength"
    if let (some low, some high) := (min, max) then
      if low > high then throw s!"{name}: minLength {low} exceeds maxLength {high}"
    let matcher ← match spec.getObjVal? "pattern" with
      | .error _ => pure none
      | .ok (.str source) => match locallyExecutableStringPatternMatcher? source with
        | some matcher => pure (some matcher)
        | none => throw s!"{name}: pattern {source} lies outside the executable fragment"
      | .ok _ => throw s!"{name}.pattern is no string"
    pure (name, typeCheck matcher min max)
  pure fun name => (types.find? (·.1 == name)).map (·.2)

end A12Kernel.Dm.DeclaredCallbacks
