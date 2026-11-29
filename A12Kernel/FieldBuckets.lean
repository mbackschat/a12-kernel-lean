module

@[expose] public section

/-! # Buckets keyed by a small natural number

A fold of keyed entries into one array slot per key below a bound, so a membership question about one key
reads one slot instead of scanning the whole list. `mem_bucketsOf` relates a slot back to the list, which
lets a hot path read the buckets while proofs and kernel-reduced cases keep the list form
([LF228](../docs/LEAN-FINDINGS.md)). -/

namespace A12Kernel

/-- The values of `entries` filed under each key below `bound`; an entry whose key is not below it is
dropped. -/
def bucketsOf (bound : Nat) (entries : List (Nat × β)) : Array (List β) :=
  entries.foldl (fun buckets entry => buckets.modify entry.1 (entry.2 :: ·)) (Array.replicate bound [])

/-- One more than the largest key, so every key of `keys` lies below it. -/
def keyBound (keys : List Nat) : Nat :=
  keys.foldr (fun key bound => max (key + 1) bound) 0

theorem lt_keyBound {keys : List Nat} {key : Nat} (member : key ∈ keys) : key < keyBound keys := by
  induction keys with
  | nil => cases member
  | cons head rest ih =>
      simp only [keyBound, List.foldr_cons] at ih ⊢
      cases member with
      | head => omega
      | tail _ member => have := ih member; omega

private theorem getD_of_lt (buckets : Array α) (key : Nat) (inBounds : key < buckets.size) (fallback : α) :
    buckets.getD key fallback = buckets[key] := by
  simp [Array.getD, inBounds]

private theorem mem_modify (acc : Array (List β)) (entryKey key : Nat) (entryValue value : β)
    (inBounds : key < acc.size) :
    value ∈ (acc.modify entryKey (entryValue :: ·)).getD key [] ↔
      value ∈ acc.getD key [] ∨ (entryKey = key ∧ entryValue = value) := by
  rw [getD_of_lt _ _ (by simpa using inBounds), getD_of_lt _ _ inBounds, Array.getElem_modify]
  by_cases same : entryKey = key
  · subst same; simp [eq_comm, or_comm]
  · simp [same]

private theorem mem_foldl_modify (entries : List (Nat × β)) (acc : Array (List β)) (key : Nat)
    (value : β) (inBounds : key < acc.size) :
    value ∈ (entries.foldl (fun buckets entry => buckets.modify entry.1 (entry.2 :: ·)) acc).getD key [] ↔
      value ∈ acc.getD key [] ∨ (key, value) ∈ entries := by
  induction entries generalizing acc with
  | nil => simp
  | cons entry rest ih =>
      obtain ⟨entryKey, entryValue⟩ := entry
      rw [List.foldl_cons, ih _ (by simpa using inBounds), mem_modify _ _ _ _ _ inBounds]
      simp only [List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro ((h | ⟨rfl, rfl⟩) | h) <;> simp_all
      · rintro (h | ⟨rfl, rfl⟩ | h) <;> simp_all

/-- A slot below the bound holds exactly the values `entries` files under its key. -/
theorem mem_bucketsOf {bound key : Nat} {entries : List (Nat × β)} {value : β} (inBounds : key < bound) :
    value ∈ (bucketsOf bound entries).getD key [] ↔ (key, value) ∈ entries := by
  unfold bucketsOf
  rw [mem_foldl_modify _ _ _ _ (by simpa using inBounds)]
  simp [Array.getD, inBounds]

/-- A slot at or above the bound is empty. -/
theorem bucketsOf_getD_of_le {bound key : Nat} {entries : List (Nat × β)} (outside : bound ≤ key) :
    (bucketsOf bound entries).getD key [] = [] := by
  have size : (bucketsOf bound entries).size = bound := by
    unfold bucketsOf
    suffices ∀ (acc : Array (List β)), (entries.foldl
        (fun buckets entry => buckets.modify entry.1 (entry.2 :: ·)) acc).size = acc.size by simp [this]
    intro acc
    induction entries generalizing acc with
    | nil => rfl
    | cons entry rest ih => rw [List.foldl_cons, ih]; simp
  simp [Array.getD, size, Nat.not_lt.mpr outside]

private theorem getD_modify (acc : Array (List β)) (entryKey key : Nat) (value : β) (inBounds : key < acc.size) :
    (acc.modify entryKey (value :: ·)).getD key [] = (if entryKey = key then [value] else []) ++ acc.getD key [] := by
  rw [getD_of_lt _ _ (by simpa using inBounds), getD_of_lt _ _ inBounds, Array.getElem_modify]
  by_cases same : entryKey = key <;> simp [same]

private theorem getD_foldl_modify (entries : List (Nat × β)) (acc : Array (List β)) (key : Nat)
    (inBounds : key < acc.size) :
    (entries.foldl (fun buckets entry => buckets.modify entry.1 (entry.2 :: ·)) acc).getD key [] =
      ((entries.filter (·.1 == key)).map (·.2)).reverse ++ acc.getD key [] := by
  induction entries generalizing acc with
  | nil => simp
  | cons entry rest ih =>
      obtain ⟨entryKey, value⟩ := entry
      rw [List.foldl_cons, ih _ (by simpa using inBounds), getD_modify _ _ _ _ inBounds]
      by_cases same : entryKey = key <;> simp [same]

/-- A slot below the bound holds the values `entries` files under its key, latest first. -/
theorem getD_bucketsOf {bound key : Nat} (entries : List (Nat × β)) (inBounds : key < bound) :
    (bucketsOf bound entries).getD key [] = ((entries.filter (·.1 == key)).map (·.2)).reverse := by
  unfold bucketsOf
  rw [getD_foldl_modify _ _ _ (by simpa using inBounds)]
  simp [Array.getD, inBounds]

/-- `xs` filed under `key x % slots`, each slot keeping the list's order: a table for questions whose
answer is a filter of `xs` by a predicate that fixes the key. -/
def slotted (slots : Nat) (key : α → Nat) (xs : List α) : Array (List α) :=
  bucketsOf slots (xs.reverse.map fun x => (key x % slots, x))

/-- Filtering the slot of `target` by a predicate that holds only where the key is `target` is filtering
the whole list, in its order. -/
theorem slotted_filter {slots : Nat} (key : α → Nat) (p : α → Bool) (target : Nat) (positive : 0 < slots)
    (agrees : ∀ x, p x = true → key x = target) (xs : List α) :
    ((slotted slots key xs).getD (target % slots) []).filter p = xs.filter p := by
  unfold slotted
  rw [getD_bucketsOf _ (Nat.mod_lt _ positive), List.filter_map, List.map_map]
  simp only [Function.comp_def, List.map_id', List.filter_reverse, List.reverse_reverse, List.filter_filter]
  apply List.filter_congr
  intro x _
  by_cases holds : p x = true
  · simp [holds, agrees x holds]
  · simp [Bool.eq_false_iff.mpr holds]

/-- The slot of `target` holds the elements whose key falls in it, in order. -/
theorem getD_slotted {slots : Nat} (key : α → Nat) (target : Nat) (positive : 0 < slots) (xs : List α) :
    (slotted slots key xs).getD (target % slots) [] = xs.filter fun x => key x % slots == target % slots := by
  unfold slotted
  rw [getD_bucketsOf _ (Nat.mod_lt _ positive), List.filter_map, List.map_map]
  simp [Function.comp_def, List.filter_reverse]

private theorem contains_eq_filter [BEq α] [LawfulBEq α] (xs : List α) (x : α) :
    xs.contains x = !(xs.filter (· == x)).isEmpty := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem]
  simp [List.filter_eq_nil_iff]

/-- Testing the slot of `x` for `x` is testing the whole list. -/
theorem slotted_contains [BEq α] [LawfulBEq α] {slots : Nat} (key : α → Nat) (positive : 0 < slots)
    (xs : List α) (x : α) :
    ((slotted slots key xs).getD (key x % slots) []).contains x = xs.contains x := by
  rw [contains_eq_filter, contains_eq_filter,
    slotted_filter _ _ _ positive (fun _ same => by rw [beq_iff_eq.mp same])]

/-- Mapping a slot by a function that keeps each value's key is reading the slot of the mapped list. -/
theorem getD_slotted_map {slots : Nat} (key : α → Nat) (keyOf : β → Nat) (f : α → β)
    (same : ∀ x, keyOf (f x) = key x) (xs : List α) (slot : Nat) :
    ((slotted slots key xs).getD slot []).map f = (slotted slots keyOf (xs.map f)).getD slot [] := by
  by_cases inside : slot < slots
  · have positive : 0 < slots := Nat.lt_of_le_of_lt (Nat.zero_le _) inside
    rw [← Nat.mod_eq_of_lt inside, getD_slotted _ _ positive, getD_slotted _ _ positive, List.filter_map]
    congr 1
    apply List.filter_congr
    intro x _
    simp [same]
  · unfold slotted
    rw [bucketsOf_getD_of_le (Nat.le_of_not_lt inside), bucketsOf_getD_of_le (Nat.le_of_not_lt inside)]
    rfl

/-- Filtering a slot is reading the slot of the filtered list. -/
theorem getD_slotted_filter {slots : Nat} (key : α → Nat) (p : α → Bool) (xs : List α) (slot : Nat) :
    ((slotted slots key xs).getD slot []).filter p = (slotted slots key (xs.filter p)).getD slot [] := by
  by_cases inside : slot < slots
  · have positive : 0 < slots := Nat.lt_of_le_of_lt (Nat.zero_le _) inside
    rw [← Nat.mod_eq_of_lt inside, getD_slotted _ _ positive, getD_slotted _ _ positive, List.filter_filter,
      List.filter_filter]
    apply List.filter_congr
    intro x _
    exact Bool.and_comm _ _
  · unfold slotted
    rw [bucketsOf_getD_of_le (Nat.le_of_not_lt inside), bucketsOf_getD_of_le (Nat.le_of_not_lt inside)]
    rfl

/-- Every value in a slot is one of the list's values. -/
theorem mem_of_mem_slotted {slots : Nat} {key : α → Nat} {xs : List α} {slot : Nat} {x : α}
    (member : x ∈ (slotted slots key xs).getD slot []) : x ∈ xs := by
  unfold slotted at member
  by_cases inside : slot < slots
  · rw [mem_bucketsOf inside] at member
    simp only [List.mem_map, List.mem_reverse, Prod.mk.injEq] at member
    obtain ⟨found, foundMember, _, rfl⟩ := member
    exact foundMember
  · rw [bucketsOf_getD_of_le (Nat.le_of_not_lt inside)] at member
    cases member

/-- A set of keys filed by `key % slots` with one slot per key and one more, so a caller testing many keys
pays one slot read per test rather than a scan of the list. Its size follows the number of keys, not their
largest value: a set holding one slot per key value up to the largest cost the model's whole id range to
build, which grew planning with the model's size squared when every computation step built one for the few
fields it produces (scaling guard, 2026-11-16). It is a value, not a closure: a predicate defined as
`let set := ...; fun key => ...` is eta-expanded by the compiler and rebuilds the set on every call (scaling
guard, 2026-11-16), so callers build the set once with `KeySet.of` and test it with `contains`. -/
structure KeySet where
  slots : Nat
  buckets : Array (List Nat)

def KeySet.of (keys : List Nat) : KeySet :=
  let slots := keys.length + 1
  ⟨slots, slotted slots id keys⟩

def KeySet.contains (set : KeySet) (key : Nat) : Bool :=
  (set.buckets.getD (key % set.slots) []).contains key

theorem KeySet.contains_of (keys : List Nat) : (KeySet.of keys).contains = keys.contains :=
  funext fun key => slotted_contains id (Nat.succ_pos keys.length) keys key

/-- A set of hashable values filed by hash, one slot per value and one more, for a caller testing many values
against one list: `List.contains` per test scans the list, which made a test per row of a group cost the
group's rows squared (2026-11-16). A value, not a closure, for the reason `KeySet` gives. -/
structure SlotSet (α : Type) where
  slots : Nat
  buckets : Array (List α)

def SlotSet.of [Hashable α] (xs : List α) : SlotSet α :=
  let slots := xs.length + 1
  ⟨slots, slotted slots (fun x => (hash x).toNat) xs⟩

def SlotSet.contains [BEq α] [Hashable α] (set : SlotSet α) (x : α) : Bool :=
  (set.buckets.getD ((hash x).toNat % set.slots) []).contains x

theorem SlotSet.contains_of [BEq α] [LawfulBEq α] [Hashable α] (xs : List α) :
    (SlotSet.of xs).contains = xs.contains :=
  funext fun x => slotted_contains (fun x => (hash x).toNat) (Nat.succ_pos xs.length) xs x

/-- A set tested as its list while it is short and through a `SlotSet` once it is long: a validation pair's
instance view drops two groups, where hashing every group path costs more than comparing it with two, and a
joined computation's view drops every indexed group, where comparing with each costs the model's size per
group (scaling guard, 2026-11-29). -/
structure ShortSet (α : Type) where
  items : List α
  hashed : Option (SlotSet α)

def ShortSet.of [Hashable α] (xs : List α) : ShortSet α :=
  ⟨xs, if xs.length ≤ 8 then none else some (SlotSet.of xs)⟩

def ShortSet.contains [BEq α] [Hashable α] (set : ShortSet α) (x : α) : Bool :=
  match set.hashed with
  | some hashed => hashed.contains x
  | none => set.items.contains x

theorem ShortSet.contains_of [BEq α] [LawfulBEq α] [Hashable α] (xs : List α) :
    (ShortSet.of xs).contains = xs.contains := by
  funext x
  unfold ShortSet.of ShortSet.contains
  by_cases short : xs.length ≤ 8
  · simp only [short, ite_true]
  · simp only [short, ite_false, SlotSet.contains_of]

/-- `xs` without repeats, first occurrences kept, skipping what `seen` marks; each key marks its slot as it
is kept, so the pass reads one slot per key rather than scanning the keys kept before it. -/
def dedupMarked (seen : Array Bool) : List Nat → List Nat
  | [] => []
  | x :: rest =>
      if seen.getD x false then dedupMarked seen rest else x :: dedupMarked (seen.setIfInBounds x true) rest

theorem dedupMarked_eq : ∀ (seen : Array Bool) (xs : List Nat), (∀ x ∈ xs, x < seen.size) →
    dedupMarked seen xs = (xs.filter fun x => !seen.getD x false).eraseDups
  | _, [], _ => rfl
  | seen, x :: rest, bounded => by
      have restBounded : ∀ y ∈ rest, y < seen.size := fun y member => bounded y (List.mem_cons_of_mem _ member)
      rw [dedupMarked, List.filter_cons]
      by_cases marked : seen.getD x false = true
      · simp only [marked, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
        exact dedupMarked_eq seen rest restBounded
      · simp only [marked, ↓reduceIte, Bool.not_false, Bool.false_eq_true]
        rw [List.eraseDups_cons, dedupMarked_eq _ rest (by simpa using restBounded), List.filter_filter]
        congr 2
        apply List.filter_congr
        intro y _
        by_cases same : y = x
        · subst same
          have inside := bounded y List.mem_cons_self
          simp [Array.getD_eq_getD_getElem?, inside]
        · simp [Array.getD_eq_getD_getElem?, Ne.symm same, same]

/-- `List.eraseDups` over keys, marking each kept key in an array: `eraseDups` compares every key with
every key kept before it, so deduplicating a plan's operands grew with their number squared (scaling
guard, 2026-11-16). -/
def eraseDupsFast (xs : List Nat) : List Nat := dedupMarked (Array.replicate (keyBound xs) false) xs

theorem eraseDupsFast_eq (xs : List Nat) : eraseDupsFast xs = xs.eraseDups := by
  rw [eraseDupsFast, dedupMarked_eq _ _ (fun x member => by simpa using lt_keyBound member)]
  congr 1
  rw [List.filter_eq_self]
  intro x _
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

/-- `xs` without repeats, first occurrences kept, skipping what the slots of `seen` hold; each value kept
files itself in its slot, so the pass reads one slot per value rather than scanning the values kept before
it. -/
def dedupSlotted [BEq α] (slots : Nat) (slotKey : α → Nat) (seen : Array (List α)) : List α → List α
  | [] => []
  | x :: rest =>
      if (seen.getD (slotKey x % slots) []).contains x then dedupSlotted slots slotKey seen rest
      else x :: dedupSlotted slots slotKey (seen.modify (slotKey x % slots) (x :: ·)) rest

theorem dedupSlotted_eq [BEq α] [LawfulBEq α] {slots : Nat} (slotKey : α → Nat) (positive : 0 < slots) :
    ∀ (seen : Array (List α)) (xs : List α), seen.size = slots →
      dedupSlotted slots slotKey seen xs =
        (xs.filter fun x => !(seen.getD (slotKey x % slots) []).contains x).eraseDups
  | _, [], _ => rfl
  | seen, x :: rest, sized => by
      rw [dedupSlotted, List.filter_cons]
      by_cases held : (seen.getD (slotKey x % slots) []).contains x = true
      · simp only [held, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
        exact dedupSlotted_eq slotKey positive seen rest sized
      · simp only [held, ↓reduceIte, Bool.not_false, Bool.false_eq_true]
        rw [List.eraseDups_cons, dedupSlotted_eq slotKey positive _ rest (by simpa using sized),
          List.filter_filter]
        congr 2
        apply List.filter_congr
        intro y _
        have inBounds : slotKey y % slots < seen.size := by rw [sized]; exact Nat.mod_lt _ positive
        rw [getD_modify _ _ _ _ inBounds]
        by_cases same : y = x
        · subst same
          simp
        · by_cases slot : slotKey x % slots = slotKey y % slots
          · simp [slot, same]
          · simp [slot, same]

/-- `List.eraseDups` filing each kept value in a slot by `slotKey`: `eraseDups` compares every value with
every value kept before it, so deduplicating a join's keys per outer row grew with their number squared
(found by the FC14 cold review's reading, 2026-11-25). -/
def eraseDupsSlotted [BEq α] (slotKey : α → Nat) (xs : List α) : List α :=
  dedupSlotted (xs.length + 1) slotKey (Array.replicate (xs.length + 1) []) xs

theorem eraseDupsSlotted_eq [BEq α] [LawfulBEq α] (slotKey : α → Nat) (xs : List α) :
    eraseDupsSlotted slotKey xs = xs.eraseDups := by
  rw [eraseDupsSlotted, dedupSlotted_eq slotKey (Nat.succ_pos _) _ _ (by simp)]
  congr 1
  rw [List.filter_eq_self]
  intro x _
  simp [Array.getD_eq_getD_getElem?, Nat.mod_lt _ (Nat.succ_pos xs.length)]


/-- `xs` filed by `slotKey` of `key`, for a caller asking many keys for their first element. -/
structure FirstByKey (κ α : Type) where
  key : α → κ
  slotKey : κ → Nat
  slots : Nat
  table : Array (List α)

def FirstByKey.of (slotKey : κ → Nat) (key : α → κ) (xs : List α) : FirstByKey κ α :=
  ⟨key, slotKey, xs.length + 1, slotted (xs.length + 1) (fun x => slotKey (key x)) xs⟩

/-- The first element whose key is `wanted`, searched in its slot only. -/
def FirstByKey.find? [BEq κ] (filed : FirstByKey κ α) (wanted : κ) : Option α :=
  (filed.table.getD (filed.slotKey wanted % filed.slots) []).find? (filed.key · == wanted)

theorem FirstByKey.find?_of [BEq κ] [LawfulBEq κ] (slotKey : κ → Nat) (key : α → κ) (xs : List α) (wanted : κ) :
    (FirstByKey.of slotKey key xs).find? wanted = xs.find? (key · == wanted) := by
  unfold FirstByKey.of FirstByKey.find?
  dsimp only
  rw [← List.head?_filter, slotted_filter _ _ _ (Nat.succ_pos _)
    (fun _ same => by rw [beq_iff_eq.mp same]), List.head?_filter]

end A12Kernel
