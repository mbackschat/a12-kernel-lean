module

@[expose] public section

/-! # Buckets keyed by a small natural number

A fold of keyed entries into one array slot per key below a bound, so a membership question about one key
reads one slot instead of scanning the whole list. `mem_bucketsOf` relates a slot back to the list, which
lets a hot path read the buckets while proofs and kernel-reduced cases keep the list form
([LF228](../../docs/LEAN-FINDINGS.md)). -/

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

/-- A set of keys held as one bucket per key, so a caller testing many keys pays one slot read per test
rather than a scan of the list. It is a value, not a closure: a predicate defined as `let buckets := ...;
fun key => ...` is eta-expanded by the compiler and rebuilds the buckets on every call (scaling guard,
2026-11-16), so callers build the set once with `KeySet.of` and test it with `contains`. -/
structure KeySet where
  buckets : Array (List Unit)

def KeySet.of (keys : List Nat) : KeySet :=
  ⟨bucketsOf (keyBound keys) (keys.map ((·, ())))⟩

def KeySet.contains (set : KeySet) (key : Nat) : Bool :=
  !(set.buckets.getD key []).isEmpty

theorem KeySet.contains_of (keys : List Nat) : (KeySet.of keys).contains = keys.contains := by
  funext key
  unfold KeySet.of KeySet.contains
  by_cases inside : key < keyBound keys
  · have member : () ∈ (bucketsOf (keyBound keys) (keys.map ((·, ())))).getD key [] ↔ key ∈ keys := by
      rw [mem_bucketsOf inside]; simp
    rw [Bool.eq_iff_iff, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem, List.contains_iff_mem,
      ← member]
    exact ⟨fun ⟨value, h⟩ => by cases value; exact h, fun h => ⟨(), h⟩⟩
  · rw [bucketsOf_getD_of_le (Nat.le_of_not_lt inside)]
    have absent : keys.contains key = false := by
      rw [Bool.eq_false_iff]; intro member
      exact inside (lt_keyBound (List.contains_iff_mem.mp member))
    rw [absent]; rfl

end A12Kernel
