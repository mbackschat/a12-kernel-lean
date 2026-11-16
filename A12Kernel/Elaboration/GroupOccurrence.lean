module

public import A12Kernel.Elaboration.Flat.Model

@[expose] public section

/-! # Written nonrepeatable group instances and their coherence

A document lists every written instance of a nonrepeatable group, and checking the document refuses the
first one that is incoherent: it names no group the model declares with a field beneath it, names a
repeatable group, repeats an earlier instance, or is addressed outside its enclosing rows. The definition
compares each instance with every earlier one and scans the model's fields and groups per instance, which
grew a document's check with its instances squared; `firstIncoherentGroupOccurrenceFast?` files the
instances by their first position once and reads the model's tables, and a `@[csimp]` theorem makes it the
compiled form ([LF228](../../docs/LEAN-FINDINGS.md)). -/

namespace A12Kernel

/-- One written instance of a **nonrepeatable** group, addressed by its declared path and the coordinates of its enclosing repeatable levels. Repeatable instances are rows. The Kernel index-checks every written group instance like a field, so an instance beneath an over-capacity row draws its own structural finding even when it holds nothing (spec/02 §3 over-repetition). -/
structure GroupOccurrence where
  path : GroupPath
  coordinates : List Nat
  deriving Repr, DecidableEq, Hashable

/-- Derive the exact addressed repeatable ancestors for one scope and coordinate path. Depth and positivity are checked by the caller. The result contains only the directly addressed ancestry; predecessor padding is a separate application behavior. -/
def repeatableAncestorRowsFor
    (scope : List RepeatableLevel) (coordinates : List Nat) :
    List RowAddr :=
  go scope coordinates []
where
  go : List RepeatableLevel → List Nat → List Nat → List RowAddr
    | [], [], _ => []
    | level :: levels, coordinate :: remaining, priorPath =>
        let path := priorPath ++ [coordinate]
        { group := level, path } :: go levels remaining path
    | _, _, _ => []

/-- Whether the instance at `index` of `occurrences` is coherent, given whether it is a repeat of an earlier
one (`repeated`); the model's tests are written as the scans they are proved equal to. -/
def GroupOccurrence.coherentWith (model : FlatModel) (hasRow : RowAddr → Bool) (occurrence : GroupOccurrence)
    (repeated : Bool) : Bool :=
  let scope := model.repeatableScopeForGroupPath occurrence.path
  model.fields.any (occurrence.path.isPrefixOf ·.groupPath) &&
    !model.repeatableGroups.any (·.path == occurrence.path) &&
    !repeated &&
    occurrence.coordinates.length == scope.length &&
    !occurrence.coordinates.any (· == 0) &&
    (repeatableAncestorRowsFor scope occurrence.coordinates).all hasRow

/-- The first incoherent instance of `occurrences`, in their order. -/
def firstIncoherentGroupOccurrence? (model : FlatModel) (hasRow : RowAddr → Bool)
    (occurrences : List GroupOccurrence) : Option GroupOccurrence :=
  (occurrences.zipIdx.find? fun (occurrence, index) =>
    !occurrence.coherentWith model hasRow ((occurrences.take index).contains occurrence)).map (·.1)

/-- An entry of `xs.zipIdx k` is the first naming its element exactly when no earlier element equals it. -/
private theorem firstIndex_eq [BEq α] [LawfulBEq α] :
    ∀ (xs : List α) (k : Nat) (x : α) (i : Nat), (x, i) ∈ xs.zipIdx k →
      (((xs.zipIdx k).find? (·.1 == x)).map (·.2) == some i) = !((xs.take (i - k)).contains x)
  | [], _, _, _, member => by simp at member
  | y :: ys, k, x, i, member => by
      rw [List.zipIdx_cons, List.mem_cons] at member
      by_cases same : y = x
      · subst same
        simp only [List.zipIdx_cons, List.find?_cons, beq_self_eq_true, Option.map_some]
        rcases member with h | h
        · cases h; simp
        · have ⟨lo, _, _⟩ := List.mem_zipIdx h
          have : i - k = (i - k - 1) + 1 := by omega
          rw [this, List.take_succ_cons]; simp; omega
      · rcases member with h | h
        · cases h; exact absurd rfl same
        · have ⟨lo, _, _⟩ := List.mem_zipIdx h
          have ih := firstIndex_eq ys (k + 1) x i h
          have : i - k = (i - (k + 1)) + 1 := by omega
          rw [List.zipIdx_cons, List.find?_cons, this, List.take_succ_cons]
          have yx : (y == x) = false := beq_eq_false_iff_ne.mpr same
          have xy : (x == y) = false := beq_eq_false_iff_ne.mpr (Ne.symm same)
          simp only [yx, xy, List.contains_cons, Bool.false_or]
          simpa using ih

private theorem find?_congr_mem {p q : α → Bool} :
    ∀ {xs : List α}, (∀ x ∈ xs, p x = q x) → xs.find? p = xs.find? q
  | [], _ => rfl
  | x :: rest, same => by
      rw [List.find?_cons, List.find?_cons, same x List.mem_cons_self,
        find?_congr_mem fun y member => same y (List.mem_cons_of_mem _ member)]

/-- `firstIncoherentGroupOccurrence?` reading each instance's first position from a slot table built once
and the model's tests from its tables. -/
def firstIncoherentGroupOccurrenceFast? (model : FlatModel) (hasRow : RowAddr → Bool)
    (occurrences : List GroupOccurrence) : Option GroupOccurrence :=
  let entries := occurrences.zipIdx
  let slots := entries.length + 1
  let firstAt := slotted slots (fun entry => (hash entry.1).toNat) entries
  (entries.find? fun (occurrence, index) =>
    let first := (((firstAt.getD ((hash occurrence).toNat % slots) []).find? (·.1 == occurrence)).map (·.2))
    let scope := model.repeatableScopeForGroupPath occurrence.path
    !(model.groupContributesField occurrence.path &&
      !model.declaresRepeatableGroupAt occurrence.path &&
      first == some index &&
      occurrence.coordinates.length == scope.length &&
      !occurrence.coordinates.any (· == 0) &&
      (repeatableAncestorRowsFor scope occurrence.coordinates).all hasRow)).map (·.1)

@[csimp] theorem firstIncoherentGroupOccurrence?_eq_fast :
    @firstIncoherentGroupOccurrence? = @firstIncoherentGroupOccurrenceFast? := by
  funext model hasRow occurrences
  unfold firstIncoherentGroupOccurrence? firstIncoherentGroupOccurrenceFast?
  congr 1
  apply find?_congr_mem
  intro ⟨occurrence, index⟩ member
  have first : ((slotted (occurrences.zipIdx.length + 1) (fun entry => (hash entry.1).toNat)
      occurrences.zipIdx).getD ((hash occurrence).toNat % (occurrences.zipIdx.length + 1)) []).find?
        (·.1 == occurrence) = occurrences.zipIdx.find? (·.1 == occurrence) := by
    rw [← List.head?_filter, ← List.head?_filter,
      slotted_filter _ _ _ (Nat.succ_pos _) (fun _ same => by rw [beq_iff_eq.mp same])]
  have repeated := firstIndex_eq occurrences 0 occurrence index member
  simp only [Nat.sub_zero] at repeated
  simp only [GroupOccurrence.coherentWith, first, repeated, FlatModel.groupContributesField,
    FlatModel.declaresRepeatableGroupAt_eq]

end A12Kernel
