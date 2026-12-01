module

public import A12Kernel.Semantics.CustomFieldType
public import A12Kernel.Semantics.CheckedEnumeration
public import A12Kernel.Semantics.StringFieldPolicy
public import A12Kernel.Elaboration.Flat.SurfaceSyntax
public import A12Kernel.Elaboration.JavaPatternParse

@[expose] public section

/-! # A12Kernel.Elaboration.Flat.FieldCheck — a declaration's raw-cell check, prepared once

`FlatFieldDecl.checkRaw` checks one raw cell against its declaration. Part of that work depends only on the
declaration: checking an Enumeration declaration, pairwise over its stored tokens, and reading a declared
pattern's source. Done on every read, it made a cell read grow with the declaration's size, an Enumeration's
with its domain squared (scaling guard `domain`, 2026-12-01). A `FieldCheckPlan` is that work done, and a
declaration caches its plan in a `FieldCheckMemo`, built on first use. -/

namespace A12Kernel

/-- A squashed value is one value, so a cache held in a squash never makes two values unequal. -/
instance : DecidableEq (Squash α) := fun a b => isTrue (Subsingleton.elim a b)

instance : Repr (Squash α) := ⟨fun _ _ => "_"⟩

/-- What a raw-cell check reads of its declaration. -/
structure FieldCheckParts where
  customType : Option CustomFieldTypeDeclaration
  policy : FieldPolicy
  stringValueMode : StringValueMode
  stringPolicy : StringFieldPolicy
  stringPatternSource : Option String
  enumeration : Option EnumerationDeclaration

/-- A raw-cell check with its declaration-only work done: a checked Enumeration declaration, or a String
policy with its declared pattern's matcher. -/
inductive FieldCheckPlan where
  | malformed
  | enumeration (checked : CheckedEnumerationDeclaration)
  | formal (policy : FieldPolicy)
  | string (policy : StringFieldPolicy) (matcher : Option (String → Bool))

/-- The plan for a declaration's parts, choosing as `FlatFieldDecl.checkRaw` does. -/
def FieldCheckPlan.of (parts : FieldCheckParts) : FieldCheckPlan :=
  match parts.customType, parts.policy.kind, parts.enumeration with
  | some _, _, _ => .malformed
  | none, .enumeration, some source =>
      match elaborateEnumeration source with
      | .ok checked => .enumeration checked
      | .error _ => .malformed
  | none, .enumeration, none => .malformed
  | none, .string, none =>
      if parts.stringValueMode == .raw then .formal parts.policy
      else
        match parts.stringPatternSource with
        | none => .string parts.stringPolicy none
        | some source =>
            if source.isEmpty then .string parts.stringPolicy none
            else
              match JavaPattern.parse? source with
              | some pattern => .string parts.stringPolicy (some pattern.matchesWhole)
              | none => .malformed
  | none, _, some _ => .malformed
  | none, _, none => .formal parts.policy

/-- A plan with the parts it was made from. -/
structure FieldCheckMemo where
  parts : FieldCheckParts
  plan : FieldCheckPlan
  plan_eq : plan = FieldCheckPlan.of parts

def FieldCheckMemo.of (parts : FieldCheckParts) : FieldCheckMemo :=
  { parts, plan := FieldCheckPlan.of parts, plan_eq := rfl }

end A12Kernel
