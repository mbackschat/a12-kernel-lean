module

public import A12Kernel.Elaboration.Flat.Lookup

@[expose] public section

/-! # The fields declaring one of a few ids, in declaration order

A flat condition's iteration scope merges the scopes of the fields it reads in the model's declaration
order, and found them by testing every field of the model against the condition: a model whose every rule
did so grew its rule check with its size squared (scaling guard, 2026-11-16). `FlatModel.fieldsAmong` reads
each id's fields from the model's tables with their positions and orders them by position, and
`FlatModel.fieldsAmong_eq` makes it the filter it replaces, the merge's order and so its error payload included
([LF228](../../../docs/LEAN-FINDINGS.md)). -/

namespace A12Kernel

/-- The fields declaring `id`, each with its position in the model's fields, in declaration order. -/
def FlatModel.fieldsWithIdAt (model : FlatModel) (id : FieldId) : List (FlatFieldDecl × Nat) :=
  model.viaLookup (fun tables => (tables.byIdAt.getD (id % tables.slots) []).filter (·.1.id == id))
    (fun _ => model.fields.zipIdx.filter (·.1.id == id)) (by
      intro tables fields _
      rw [tables.byIdAt_eq, slotted_filter _ _ id tables.slots_pos (fun _ same => by simpa using same), fields])

theorem FlatModel.fieldsWithIdAt_eq (model : FlatModel) (id : FieldId) :
    model.fieldsWithIdAt id = model.fields.zipIdx.filter (·.1.id == id) :=
  model.viaLookup_eq _ _ _

/-- `ids` without repeats, each kept at its last occurrence. -/
def distinctIds : List FieldId → List FieldId
  | [] => []
  | id :: rest => if rest.contains id then distinctIds rest else id :: distinctIds rest

theorem mem_distinctIds {id : FieldId} : ∀ {ids : List FieldId}, id ∈ distinctIds ids ↔ id ∈ ids
  | [] => Iff.rfl
  | head :: rest => by
      unfold distinctIds
      by_cases repeated : rest.contains head = true
      · simp only [repeated, ↓reduceIte]
        rw [mem_distinctIds, List.mem_cons]
        constructor
        · exact Or.inr
        · rintro (same | member)
          · subst same; exact List.contains_iff_mem.mp repeated
          · exact member
      · simp only [repeated, Bool.false_eq_true, ↓reduceIte]
        rw [List.mem_cons, List.mem_cons, mem_distinctIds]

theorem nodup_distinctIds : ∀ {ids : List FieldId}, (distinctIds ids).Nodup
  | [] => List.nodup_nil
  | head :: rest => by
      unfold distinctIds
      by_cases repeated : rest.contains head = true
      · simp only [repeated, ↓reduceIte]; exact nodup_distinctIds
      · simp only [repeated, Bool.false_eq_true, ↓reduceIte]
        rw [List.nodup_cons, mem_distinctIds]
        exact ⟨fun member => repeated (List.contains_iff_mem.mpr member), nodup_distinctIds⟩

/-- The fields declaring one of `ids`, in declaration order: each id's fields read from the tables with
their positions, ordered by position. -/
def FlatModel.fieldsAmong (model : FlatModel) (ids : List FieldId) : List FlatFieldDecl :=
  (((distinctIds ids).flatMap model.fieldsWithIdAt).mergeSort fun first second => first.2 ≤ second.2).map (·.1)

/-- Two lists strictly increasing in a key and holding the same elements are equal. -/
theorem eq_of_pairwise_lt (key : α → Nat) : ∀ {first second : List α},
    first.Pairwise (key · < key ·) → second.Pairwise (key · < key ·) →
      (∀ x, x ∈ first ↔ x ∈ second) → first = second
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, same => absurd ((same b).mpr List.mem_cons_self) List.not_mem_nil
  | a :: _, [], _, _, same => absurd ((same a).mp List.mem_cons_self) List.not_mem_nil
  | a :: rest, b :: others, increasing, increasing', same => by
      rw [List.pairwise_cons] at increasing increasing'
      have heads : a = b := by
        rcases List.mem_cons.mp ((same a).mp List.mem_cons_self) with equal | later
        · exact equal
        rcases List.mem_cons.mp ((same b).mpr List.mem_cons_self) with equal | later'
        · exact equal.symm
        have := increasing.1 b later'; have := increasing'.1 a later; omega
      subst heads
      congr 1
      apply eq_of_pairwise_lt key increasing.2 increasing'.2
      intro x
      constructor
      · intro member
        rcases List.mem_cons.mp ((same x).mp (List.mem_cons_of_mem _ member)) with equal | member'
        · subst equal; have := increasing.1 _ member; omega
        · exact member'
      · intro member
        rcases List.mem_cons.mp ((same x).mpr (List.mem_cons_of_mem _ member)) with equal | member'
        · subst equal; have := increasing'.1 _ member; omega
        · exact member'

private theorem pairwise_zipIdx : ∀ (xs : List α) (start : Nat), (xs.zipIdx start).Pairwise (·.2 < ·.2)
  | [], _ => .nil
  | x :: rest, start => by
      rw [List.zipIdx_cons, List.pairwise_cons]
      exact ⟨fun later member => by have := List.le_snd_of_mem_zipIdx member; simp only; omega,
        pairwise_zipIdx rest (start + 1)⟩

theorem FlatModel.fieldsAmong_eq (model : FlatModel) (ids : List FieldId) :
    model.fieldsAmong ids = model.fields.filter (ids.contains ·.id) := by
  unfold fieldsAmong
  rw [show model.fieldsWithIdAt = fun id => model.fields.zipIdx.filter (·.1.id == id) from
    funext model.fieldsWithIdAt_eq]
  have increasing := pairwise_zipIdx model.fields 0
  have positioned : ∀ {a b : FlatFieldDecl × Nat}, a ∈ model.fields.zipIdx → b ∈ model.fields.zipIdx →
      a.2 = b.2 → a = b := by
    intro a b memberA memberB same
    rw [List.mem_zipIdx_iff_getElem?] at memberA memberB
    rw [same, memberB] at memberA
    exact Prod.ext (Option.some.inj memberA).symm same
  have filtered : (model.fields.zipIdx.filter fun entry => ids.contains entry.1.id).map (·.1) =
      model.fields.filter (ids.contains ·.id) := by
    conv => rhs; rw [← List.zipIdx_map_fst 0 model.fields]
    rw [List.filter_map]; rfl
  rw [← filtered]
  congr 1
  have distinct : ((distinctIds ids).flatMap fun id => model.fields.zipIdx.filter (·.1.id == id)).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
    refine ⟨fun _ _ => (increasing.imp fun less same => Nat.ne_of_lt less (congrArg Prod.snd same)).filter _, ?_⟩
    refine nodup_distinctIds.imp fun apart x memberX y memberY same => apart ?_
    rw [List.mem_filter, beq_iff_eq] at memberX memberY
    rw [← memberX.2, ← memberY.2, same]
  apply eq_of_pairwise_lt (·.2)
  · refine ((List.pairwise_mergeSort (fun _ _ _ => by simp only [decide_eq_true_eq]; omega)
      (fun _ _ => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _).and
      ((List.mergeSort_perm _ _).symm.nodup distinct)).imp_of_mem ?_
    intro a b memberA memberB ⟨ordered, apart⟩
    rw [List.mem_mergeSort, List.mem_flatMap] at memberA memberB
    obtain ⟨_, _, memberA⟩ := memberA
    obtain ⟨_, _, memberB⟩ := memberB
    simp only [decide_eq_true_eq] at ordered
    exact Nat.lt_of_le_of_ne ordered fun same =>
      apart (positioned (List.mem_filter.mp memberA).1 (List.mem_filter.mp memberB).1 same)
  · exact increasing.filter _
  · intro entry
    simp only [List.mem_mergeSort, List.mem_flatMap, List.mem_filter, beq_iff_eq, mem_distinctIds,
      List.contains_iff_mem]
    constructor
    · rintro ⟨id, member, inside, same⟩; exact ⟨inside, same ▸ member⟩
    · rintro ⟨inside, member⟩; exact ⟨_, member, inside, rfl⟩

end A12Kernel
