module

public import A12Kernel.Document

@[expose] public section

/-! # Enumerating the fields a reader reads

A reader's `referencesField` answers for one field at a time, so a plan asking which of a model's fields
its steps read tested every field against every step, and grew with the model's size squared (scaling
guard, 2026-11-16). An enumerator lists the fields a reader reads where it can, `none` where it does not
yet, and `FieldIdsAgree` ties a listed answer to the reader's `referencesField`, so a caller reads the
lists and falls back to the per-field test only for a reader answering `none`. -/

namespace A12Kernel

/-- A reference test compares a read's field with the asked one, `List.contains` the asked one with
each listed field: this turns the first orientation into the second. -/
theorem FieldId.beq_eq_decide_symm (read asked : FieldId) : (read == asked) = decide (asked = read) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]; exact eq_comm

/-- A reference test over readers each naming one field answers as the list of their fields. -/
theorem any_beq_eq_contains_map (xs : List α) (id : α → FieldId) (field : FieldId) :
    xs.any (fun x => id x == field) = (xs.map id).contains field := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.any_cons, List.map_cons, List.contains_cons, ih]
      simp [FieldId.beq_eq_decide_symm, eq_comm]

/-- An enumerator agrees with a reference test: every list it returns holds exactly the fields the test
accepts. -/
def FieldIdsAgree (references : α → FieldId → Bool) (fieldIds? : α → Option (List FieldId)) : Prop :=
  ∀ x ids, fieldIds? x = some ids → ∀ field, references x field = ids.contains field

/-- The fields a list of readers reads, when every one of them lists its own. -/
def fieldIdsOfAll? (fieldIds? : α → Option (List FieldId)) (xs : List α) : Option (List FieldId) :=
  (xs.mapM fieldIds?).map List.flatten

/-- At one field: a list of readers each answering as its listed fields do answers as their
concatenation. -/
theorem any_eq_of_fieldIdsOfAll?_at {references : α → Bool} {fieldIds? : α → Option (List FieldId)}
    (field : FieldId) (agree : ∀ x ids, fieldIds? x = some ids → references x = ids.contains field) :
    ∀ {xs : List α} {ids : List FieldId}, fieldIdsOfAll? fieldIds? xs = some ids →
      xs.any references = ids.contains field
  | [], ids, listed => by
      simp [fieldIdsOfAll?] at listed
      subst listed; rfl
  | x :: rest, ids, listed => by
      unfold fieldIdsOfAll? at listed
      cases first : fieldIds? x with
      | none => simp [List.mapM_cons, first] at listed
      | some head =>
          cases others : rest.mapM fieldIds? with
          | none => simp [List.mapM_cons, first, others] at listed
          | some tail =>
              simp [List.mapM_cons, first, others] at listed
              subst listed
              rw [List.any_cons, agree x head first, List.contains_append,
                any_eq_of_fieldIdsOfAll?_at field agree (xs := rest) (ids := tail.flatten)
                  (by simp [fieldIdsOfAll?, others])]

theorem any_eq_of_fieldIdsOfAll? {references : α → FieldId → Bool} {fieldIds? : α → Option (List FieldId)}
    (agree : FieldIdsAgree references fieldIds?) {xs : List α} {ids : List FieldId}
    (listed : fieldIdsOfAll? fieldIds? xs = some ids) (field : FieldId) :
    xs.any (references · field) = ids.contains field :=
  any_eq_of_fieldIdsOfAll?_at field (fun x ids listed => agree x ids listed field) listed

/-- Readers some of which list their fields: the listed ones answer through the concatenation of
their lists, the rest through their own test. -/
theorem any_eq_listed_or_unlisted {references : α → FieldId → Bool} {fieldIds? : α → Option (List FieldId)}
    (agree : FieldIdsAgree references fieldIds?) (field : FieldId) :
    ∀ xs : List α, xs.any (references · field) =
      ((xs.filterMap fieldIds?).flatten.contains field || (xs.filter (fieldIds? · |>.isNone)).any (references · field))
  | [] => rfl
  | x :: rest => by
      have rest' := any_eq_listed_or_unlisted agree field rest
      cases listed : fieldIds? x with
      | none => simp only [List.any_cons, List.filterMap_cons, listed, List.filter_cons, Option.isNone_none,
          ↓reduceIte, rest']; cases references x field <;> simp
      | some ids => simp only [List.any_cons, List.filterMap_cons, listed, List.filter_cons, Option.isNone_some,
          Bool.false_eq_true, ↓reduceIte, List.flatten_cons, List.contains_append, agree x ids listed field, rest',
          Bool.or_assoc]

end A12Kernel
