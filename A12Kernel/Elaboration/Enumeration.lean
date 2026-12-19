module

public import A12Kernel.Semantics.Enumeration
public import A12Kernel.Semantics.String
public import Std.Data.HashSet.Lemmas

@[expose] public section

/-! # A12Kernel.Elaboration.Enumeration — checked ordinary closed declarations

This capsule checks the shared declaration facts needed by stored-token comparison, localized display texts, and positional category projection. It admits only ordinary closed Enumerations. Table-backed, open, dynamic, partial, and extensible forms remain outside.
-/

namespace A12Kernel

/-- One resolved localized stored/display association from a legal ordinary Enumeration declaration. Display texts are rendered in messages and checked as declarations, but decide no comparison, computation source or concatenation on kernel 31.1.1. -/
structure EnumerationDisplayFact where
  locale : String
  stored : String
  display : String
  deriving Repr, DecidableEq

/-- One named category vector in the same declaration order as the stored-token domain. -/
structure EnumerationCategoryDeclaration where
  name : String
  tokens : List String
  /-- The positions written as `null`, whose `tokens` entry is empty. The declaration check reports them as it
  reports an empty or blank value, but a rule's checks read them as the `null` member of the category's values,
  which fails Number conversion as an internal error where an empty text fails it as a conversion (a12-dmkits
  `wd6i` rows `t3`, `t4`, `t8` and `t9`, kernel 31.3.1). -/
  absentPositions : List Nat := []
  deriving Repr, DecidableEq

/-- The category's values as a rule's checks read them, `none` at a position written as `null`. -/
def EnumerationCategoryDeclaration.declaredValues (category : EnumerationCategoryDeclaration) :
    List (Option String) :=
  category.tokens.zipIdx.map fun (token, position) =>
    if category.absentPositions.contains position then none else some token

/-- The normalized ordinary closed declaration. -/
structure EnumerationDeclaration where
  /-- The stored tokens of the value entries that declare one, in declaration order. -/
  storedTokens : List String
  /-- The positions, counted over every value entry, of the entries that declare no token. Kernel 31.1.1 reads past
  a misspelled `value` member, so such an entry keeps its position in the category pairing (a12-dmkits
  `CheckerReaderBindingAgreementTest` at 1124b523f, KF655). Such an entry adds no stored value, so the domain stays
  `storedTokens` (derived-row capture of 2026-11-04, `request-e.json`). `validate` admits one such entry in a
  declaration without categories, the one shape measured at runtime; two draw the repeated-value notification. -/
  tokenlessPositions : List Nat := []
  displayFacts : List EnumerationDisplayFact := []
  categories : List EnumerationCategoryDeclaration := []
  /-- The optional model-owned default text used by eligible index-default staging, as written: a padded
  or blank one is admitted by its trim yet staged untrimmed, so it need not be a stored token (peer KF574). -/
  defaultStoredToken : Option String := none
  /-- The model's consistency check reports this declaration. Kernel 31.3.1 still builds the model and checks
  its rules against the declared values, so the model admits the declaration without `validate`, for those
  checks only: the DM reader also records the field as refused, which keeps every runtime entry point from
  evaluating the model (a12-dmkits `eseb` rows `cardinality/*`, `wd6i`). -/
  consistencyFindings : Bool := false
  deriving Repr, DecidableEq

inductive EnumerationDeclarationError where
  | emptyStoredDomain
  /-- A value entry declares no token beside a category, whose positional pairing with that entry is unmeasured at
  runtime, or beside another such entry; one alone without categories kernel 31.1.1 admits, adding no stored
  value. -/
  | tokenlessEntry (position : Nat)
  | duplicateStoredToken (token : String)
  | unknownDefaultStoredToken (token : String)
  | emptyDisplayLocale (stored : String)
  | emptyDisplayText (locale stored : String)
  | unknownDisplayStoredToken (locale stored : String)
  | duplicateDisplayStoredToken (locale stored : String)
  | duplicateDisplayText (locale display : String)
  | incompleteDisplayLocale (locale stored : String)
  | emptyCategoryName (index : Nat)
  | duplicateCategoryName (name : String)
  | categoryArityMismatch (name : String) (expected actual : Nat)
  | emptyCategoryToken (name : String) (index : Nat)
  deriving Repr, DecidableEq

private def firstEmptyIndex? : List String → Nat → Option Nat
  | [], _ => none
  | value :: remaining, index =>
      if value.isEmpty then some index else firstEmptyIndex? remaining (index + 1)

def firstDuplicate? : List String → Option String
  | [] => none
  | value :: remaining =>
      if remaining.contains value then some value else firstDuplicate? remaining

/-- `firstDuplicate?` with the values after each position held in a hash set: the scan compares every
value with every later one, so checking a declaration grew with its stored tokens squared (scaling guard
`domain`, 2026-12-01). `foldr` compiles stack-safe. -/
def firstDuplicateFast? (values : List String) : Option String :=
  (values.foldr (fun value (found, later) =>
    (if later.contains value then some value else found, later.insert value))
    ((none : Option String), (∅ : Std.HashSet String))).1

theorem firstDuplicate?_eq_fast_go (values : List String) :
    (values.foldr (fun value (found, later) =>
      (if later.contains value then some value else found, later.insert value))
      ((none : Option String), (∅ : Std.HashSet String))).1 = firstDuplicate? values ∧
    ∀ candidate, (values.foldr (fun value (found, later) =>
      (if later.contains value then some value else found, later.insert value))
      ((none : Option String), (∅ : Std.HashSet String))).2.contains candidate = values.contains candidate := by
  induction values with
  | nil => simp [firstDuplicate?]
  | cons value remaining ih =>
      obtain ⟨found, later⟩ := ih
      simp only [List.foldr_cons]
      refine ⟨?_, fun candidate => ?_⟩
      · rw [firstDuplicate?, later value, found]
      · rw [Std.HashSet.contains_insert, later candidate, List.contains_cons]
        by_cases same : value = candidate
        · subst same; simp
        · rw [beq_false_of_ne same, beq_false_of_ne (Ne.symm same)]

@[csimp] theorem firstDuplicate?_eq_fast : @firstDuplicate? = @firstDuplicateFast? := by
  funext values
  exact (firstDuplicate?_eq_fast_go values).1.symm

/-- The S-value law reads the default and the tokens after Java's `String.trim`, and asks nothing of a
default that trims to nothing (spec/01 §1.3). -/
private def invalidDefaultStoredToken? (storedTokens : List String) :
    Option String → Option EnumerationDeclarationError
  | none => none
  | some token =>
      if (javaTrim token).isEmpty || (storedTokens.map javaTrim).contains (javaTrim token) then none
      else some (.unknownDefaultStoredToken token)

private def invalidDisplayFact? (storedTokens : List String) :
    List EnumerationDisplayFact → Option EnumerationDeclarationError
  | [] => none
  | fact :: remaining =>
      if fact.locale.isEmpty then
        some (.emptyDisplayLocale fact.stored)
      else if fact.display.isEmpty then
        some (.emptyDisplayText fact.locale fact.stored)
      else if !storedTokens.contains fact.stored then
        some (.unknownDisplayStoredToken fact.locale fact.stored)
      else if remaining.any (fun candidate =>
          candidate.locale == fact.locale && candidate.stored == fact.stored) then
        some (.duplicateDisplayStoredToken fact.locale fact.stored)
      else if remaining.any (fun candidate =>
          candidate.locale == fact.locale && candidate.display == fact.display) then
        some (.duplicateDisplayText fact.locale fact.display)
      else
        invalidDisplayFact? storedTokens remaining

private def incompleteDisplay? (facts : List EnumerationDisplayFact)
    (storedTokens : List String) : List String → Option EnumerationDeclarationError
  | [] => none
  | locale :: remaining =>
      match storedTokens.find? (fun stored =>
          !facts.any (fun fact => fact.locale == locale && fact.stored == stored)) with
      | some stored => some (.incompleteDisplayLocale locale stored)
      | none => incompleteDisplay? facts storedTokens remaining

private def invalidCategory? (expectedArity : Nat) :
    List EnumerationCategoryDeclaration → Nat → Option EnumerationDeclarationError
  | [], _ => none
  | category :: remaining, index =>
      if category.name.isEmpty then
        some (.emptyCategoryName index)
      else if remaining.any (fun candidate => candidate.name == category.name) then
        some (.duplicateCategoryName category.name)
      else if category.tokens.length != expectedArity then
        some (.categoryArityMismatch category.name expectedArity category.tokens.length)
      else
        match firstEmptyIndex? category.tokens 0 with
        | some tokenIndex => some (.emptyCategoryToken category.name tokenIndex)
        | none => invalidCategory? expectedArity remaining (index + 1)

/-- Validate the shared ordinary closed declaration invariants in deterministic source order. Identity displays are legal, and category tokens may repeat because category projection is many-to-one. An empty stored token is legal here, and a stored empty cell stays empty, so no cell ever holds it (empty-token capture, 2026-10-14); the kernel 31.1.1 DM reader never builds one, because the Kernel's model copy reads a declared `""` as no token, so it is no literal. A value entry with no token is refused after every other check unless it is the only one and no category is declared: kernel 31.1.1 builds that model and reads the entry as no stored value (derived-row capture of 2026-11-04, `E31_DM`), while a second such entry draws the repeated-value notification and one beside a category has no measured runtime reading. The labels of a token-less entry are judged by the label notifications before this check, so the declaration does not carry them. -/
@[no_expose] def EnumerationDeclaration.validate (declaration : EnumerationDeclaration) :
    Except EnumerationDeclarationError Unit :=
  if declaration.storedTokens.isEmpty then
    .error .emptyStoredDomain
  else
    -- Stored values are distinct after Java's `trim`, so `BASIC` beside a padded `BASIC` is refused
    -- (2026-10-21 §2.4).
    match firstDuplicate? (declaration.storedTokens.map javaTrim) with
    | some token => .error (.duplicateStoredToken token)
    | none =>
        match invalidDefaultStoredToken? declaration.storedTokens
            declaration.defaultStoredToken with
        | some error => .error error
        | none =>
            match invalidDisplayFact? declaration.storedTokens declaration.displayFacts with
            | some error => .error error
            | none =>
                let locales := declaration.displayFacts.map (·.locale) |>.eraseDups
                match incompleteDisplay? declaration.displayFacts declaration.storedTokens locales with
                | some error => .error error
                | none =>
                    match invalidCategory? declaration.storedTokens.length declaration.categories 0 with
                    | some error => .error error
                    | none =>
                        match declaration.tokenlessPositions, declaration.categories with
                        | [], _ | [_], [] => .ok ()
                        | position :: _, _ => .error (.tokenlessEntry position)

private theorem firstDuplicate?_eq_none_nodup :
    ∀ tokens : List String, firstDuplicate? tokens = none → tokens.Nodup
  | [], _ => List.nodup_nil
  | value :: remaining, none_ => by
      unfold firstDuplicate? at none_
      split at none_
      · contradiction
      · exact List.nodup_cons.mpr
          ⟨by simpa using ‹¬remaining.contains value = true›,
            firstDuplicate?_eq_none_nodup remaining none_⟩

private theorem invalidCategory?_eq_none_arity (expectedArity : Nat) :
    ∀ (categories : List EnumerationCategoryDeclaration) (index : Nat),
      invalidCategory? expectedArity categories index = none →
        ∀ category ∈ categories, category.tokens.length = expectedArity
  | [], _, _ => by simp
  | category :: remaining, index, none_ => by
      unfold invalidCategory? at none_
      split at none_
      · contradiction
      · split at none_
        · contradiction
        · split at none_
          · contradiction
          · have sameArity : category.tokens.length = expectedArity := by
              simpa using ‹¬(category.tokens.length != expectedArity) = true›
            split at none_
            · contradiction
            · intro candidate member
              cases List.mem_cons.mp member with
              | inl same => subst same; exact sameArity
              | inr later =>
                  exact invalidCategory?_eq_none_arity expectedArity remaining (index + 1)
                    none_ candidate later

/-- A validated declaration has a token at every value entry but at most one in a declaration without categories,
holds a stored token, lists each stored token once even after Java's `trim` and gives every category exactly one
token per stored token. Declaration-notification laws consume this shape instead of re-deriving it from the
ordered refusal chain. -/
theorem EnumerationDeclaration.validate_ok_shape (declaration : EnumerationDeclaration)
    (valid : declaration.validate = .ok ()) :
    (declaration.tokenlessPositions = [] ∨
      declaration.tokenlessPositions.length = 1 ∧ declaration.categories = []) ∧
    declaration.storedTokens ≠ [] ∧
    (declaration.storedTokens.map javaTrim).Nodup ∧
      ∀ category ∈ declaration.categories,
        category.tokens.length = declaration.storedTokens.length := by
  unfold EnumerationDeclaration.validate at valid
  dsimp only at valid
  repeat' split at valid
  all_goals first
    | contradiction
    | refine ⟨?_, by simpa using ‹¬declaration.storedTokens.isEmpty = true›,
        firstDuplicate?_eq_none_nodup _ ‹firstDuplicate? (declaration.storedTokens.map javaTrim) = none›,
        invalidCategory?_eq_none_arity _ _ _
          ‹invalidCategory? declaration.storedTokens.length declaration.categories 0 = none›⟩
      first
        | exact .inl ‹declaration.tokenlessPositions = []›
        | exact .inr ⟨by simp [‹declaration.tokenlessPositions = [_]›], ‹declaration.categories = []›⟩

/-- The proof-bearing declaration consumed by the existing resolved Enumeration boundaries. -/
structure CheckedEnumerationDeclaration where
  declaration : EnumerationDeclaration
  wellFormed : declaration.validate = .ok ()

def elaborateEnumeration (declaration : EnumerationDeclaration) :
    Except EnumerationDeclarationError CheckedEnumerationDeclaration :=
  match valid : declaration.validate with
  | .ok () => .ok { declaration, wellFormed := valid }
  | .error error => .error error

/-- Successful declaration checking preserves the exact authored declaration. This small bridge is shared by every model-owned consumer that attaches the checked Enumeration to a resolved field. -/
theorem elaborateEnumeration_declaration_eq
    (source : EnumerationDeclaration) (checked : CheckedEnumerationDeclaration)
    (elaborated : elaborateEnumeration source = .ok checked) :
    checked.declaration = source := by
  unfold elaborateEnumeration at elaborated
  split at elaborated
  · cases elaborated
    rfl
  · contradiction

/-- A checked S-value trims to nothing or to the trim of a stored token. It need not be a stored token
itself, since staging keeps the text as written. -/
theorem CheckedEnumerationDeclaration.defaultStoredToken_admitted
    (checked : CheckedEnumerationDeclaration) (token : String)
    (selected : checked.declaration.defaultStoredToken = some token) :
    (javaTrim token).isEmpty ∨ javaTrim token ∈ checked.declaration.storedTokens.map javaTrim := by
  have valid := checked.wellFormed
  unfold EnumerationDeclaration.validate at valid
  rw [selected] at valid
  cases named : ((javaTrim token).isEmpty ||
      (checked.declaration.storedTokens.map javaTrim).contains (javaTrim token))
  · simp only [invalidDefaultStoredToken?, named, Bool.false_eq_true, ↓reduceIte] at valid
    repeat' split at valid
    all_goals contradiction
  · simpa using named

/-- The ordinary runtime projection reads the exact checked stored token. -/
def CheckedEnumerationDeclaration.storedProjection
    (_checked : CheckedEnumerationDeclaration) : ResolvedEnumerationProjection :=
  .stored

/-- Resolve one exact category name to the positional runtime projection over the checked stored-token domain. -/
def CheckedEnumerationDeclaration.categoryProjection?
    (checked : CheckedEnumerationDeclaration) (name : String) :
    Option ResolvedEnumerationProjection :=
  match checked.declaration.categories.find? (fun category => category.name == name) with
  | none => none
  | some category =>
      some (.category {
        storedTokens := checked.declaration.storedTokens
        categoryTokens := category.tokens })

/-- Resolve one stored token through an exact checked category name. -/
def CheckedEnumerationDeclaration.categoryTokenFor?
    (checked : CheckedEnumerationDeclaration) (name stored : String) : Option String :=
  checked.categoryProjection? name >>= fun projection => projection.tokenFor? stored

end A12Kernel
