module

public import A12Kernel.Document

@[expose] public section

namespace A12Kernel.RuleIterationDomain

/-- Full validation observes declared slots in small rule spaces and occupied coordinate
prefixes in larger ones. The threshold belongs to the complete declared space, including
the root bound before root dispatch pins it (iteration-domain grid, 2026-10-04).
Coordinates include fixed group levels; group names deliberately do not enter occupancy. -/
def optimized (bounds : List Nat) : Bool := bounds.prod > 5

/-- One axis always starts at 1. Later coordinates require occupancy only in the optimized
mode. The source's depth-wide upper-bound clamp cannot change this result: beyond the
highest occupied coordinate every candidate already fails the prefix test. The 2×3 and
1×6 grid shapes distinguish this account from a per-axis threshold. -/
def axis (sparse : Bool) (occupied : List (List Nat))
    (stem : List Nat) (capacity : Nat) : List Nat :=
  ((List.range capacity).map (· + 1)).filter fun i =>
    i == 1 || !sparse || occupied.any ((stem ++ [i]).isPrefixOf ·)

/-- Enumerate the suffix below an already dispatched root, keeping the first-coordinate
exception local to every reset rather than adding one fallback row to a global product. -/
def descend (sparse : Bool) (occupied : List (List Nat))
    (stem : List Nat) : List Nat → List (List Nat)
  | [] => [stem]
  | capacity :: rest =>
      (axis sparse occupied stem capacity).flatMap fun i =>
        descend sparse occupied (stem ++ [i]) rest

/-- Ordinary full-rule coordinates. Root instances are supplied by the root-content
dispatcher; the iterator bounds them but does not synthesize additional roots. Neither
this projection nor its implicit child coordinates create physical document topology. -/
def coordinates (bounds : List Nat) (occupied : List (List Nat))
    (roots : List Nat) : List (List Nat) :=
  match bounds with
  | [] => []
  | capacity :: rest =>
      ((List.range capacity).map (· + 1)).filterMap (fun i =>
        if roots.contains i then some i else none) |>.flatMap fun i =>
          descend (optimized bounds) occupied [i] rest

/-- `axis` with occupancy given as a test for an occupied prefix, so a caller can index the prefixes. -/
def axisWith (sparse : Bool) (occupiedPrefix : List Nat → Bool) (stem : List Nat) (capacity : Nat) :
    List Nat :=
  ((List.range capacity).map (· + 1)).filter fun i =>
    i == 1 || !sparse || occupiedPrefix (stem ++ [i])

/-- `descend` over an occupied-prefix test. -/
def descendWith (sparse : Bool) (occupiedPrefix : List Nat → Bool)
    (stem : List Nat) : List Nat → List (List Nat)
  | [] => [stem]
  | capacity :: rest =>
      (axisWith sparse occupiedPrefix stem capacity).flatMap fun i =>
        descendWith sparse occupiedPrefix (stem ++ [i]) rest

/-- `coordinates` over an occupied-prefix test and a test for a dispatched root. -/
def coordinatesWith (bounds : List Nat) (occupiedPrefix : List Nat → Bool) (root : Nat → Bool) :
    List (List Nat) :=
  match bounds with
  | [] => []
  | capacity :: rest =>
      ((List.range capacity).map (· + 1)).filterMap (fun i =>
        if root i then some i else none) |>.flatMap fun i =>
          descendWith (optimized bounds) occupiedPrefix [i] rest

/-- `l` without a value equal to the one before it, so a sorted list keeps each value once. -/
def dropRepeats : List Nat → List Nat
  | a :: b :: rest => if a = b then dropRepeats (b :: rest) else a :: dropRepeats (b :: rest)
  | l => l

/-- `l`'s values in ascending order, each once. -/
def ascendingDistinct (l : List Nat) : List Nat :=
  dropRepeats (l.mergeSort fun a b => decide (a ≤ b))

theorem mem_dropRepeats : ∀ {l : List Nat} {x : Nat}, x ∈ dropRepeats l ↔ x ∈ l
  | [], _ => Iff.rfl
  | [_], _ => Iff.rfl
  | a :: b :: rest, x => by
      unfold dropRepeats
      have ih := @mem_dropRepeats (b :: rest) x
      split
      · next same => subst same; simp [ih]
      · simp only [List.mem_cons, ih]

theorem pairwise_dropRepeats : ∀ {l : List Nat}, l.Pairwise (· ≤ ·) → (dropRepeats l).Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, sorted => by
      unfold dropRepeats
      have tail := (List.pairwise_cons.mp sorted).2
      split
      · exact pairwise_dropRepeats tail
      · next different =>
          refine List.pairwise_cons.mpr ⟨fun x member => ?_, pairwise_dropRepeats tail⟩
          have below := (List.pairwise_cons.mp sorted).1
          have ab : a ≤ b := below b (List.mem_cons_self ..)
          rcases List.mem_cons.mp (mem_dropRepeats.mp member) with same | later
          · subst same; omega
          · have bx : b ≤ x := (List.pairwise_cons.mp tail).1 x later
            omega

theorem mem_ascendingDistinct {l : List Nat} {x : Nat} : x ∈ ascendingDistinct l ↔ x ∈ l := by
  rw [ascendingDistinct, mem_dropRepeats, List.mem_mergeSort]

theorem pairwise_ascendingDistinct (l : List Nat) : (ascendingDistinct l).Pairwise (· < ·) := by
  apply pairwise_dropRepeats
  have sorted := List.pairwise_mergeSort (le := fun a b => decide (a ≤ b))
    (fun a b c ab bc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) l
  exact sorted.imp fun h => by simpa using h

/-- Two ascending lists holding the same values are equal. -/
theorem eq_of_pairwise_lt : ∀ {l₁ l₂ : List Nat}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
    (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, same => absurd ((same b).mpr (List.mem_cons_self ..)) (List.not_mem_nil)
  | a :: _, [], _, _, same => absurd ((same a).mp (List.mem_cons_self ..)) (List.not_mem_nil)
  | a :: as, b :: bs, first, second, same => by
      have aBelow := (List.pairwise_cons.mp first).1
      have bBelow := (List.pairwise_cons.mp second).1
      have equal : a = b := by
        rcases List.mem_cons.mp ((same a).mp (List.mem_cons_self ..)) with h | later
        · exact h
        · rcases List.mem_cons.mp ((same b).mpr (List.mem_cons_self ..)) with h | earlier
          · exact h.symm
          · have ab : a < b := aBelow b earlier
            have ba : b < a := bBelow a later
            omega
      subst equal
      congr 1
      refine eq_of_pairwise_lt (List.pairwise_cons.mp first).2 (List.pairwise_cons.mp second).2 fun x => ?_
      constructor
      · intro member
        have ax : a < x := aBelow x member
        rcases List.mem_cons.mp ((same x).mp (List.mem_cons_of_mem _ member)) with h | h
        · omega
        · exact h
      · intro member
        have ax : a < x := bBelow x member
        rcases List.mem_cons.mp ((same x).mpr (List.mem_cons_of_mem _ member)) with h | h
        · omega
        · exact h

/-- The candidates `1..capacity` meeting `p`, read from an ascending list holding exactly the candidates
`p` admits. -/
theorem range_filter_eq_of_pairwise {capacity : Nat} {p : Nat → Bool} {l : List Nat}
    (sorted : l.Pairwise (· < ·)) (holds : ∀ x, 1 ≤ x → x ≤ capacity → (p x = true ↔ x ∈ l)) :
    ((List.range capacity).map (· + 1)).filter p = l.filter fun x => 1 ≤ x && x ≤ capacity := by
  apply eq_of_pairwise_lt
  · exact (List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h => by omega)).filter _
  · exact sorted.filter _
  · intro x
    simp only [List.mem_filter, List.mem_map, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨k, below, rfl⟩, admitted⟩
      exact ⟨(holds (k + 1) (by omega) (by omega)).mp admitted, by omega, by omega⟩
    · rintro ⟨member, low, high⟩
      exact ⟨⟨x - 1, by omega, by omega⟩, (holds x low high).mpr member⟩

/-- An ascending list's prefix of values at most `bound` is its filter by that bound. -/
theorem takeWhile_eq_filter : ∀ {l : List Nat}, l.Pairwise (· < ·) → ∀ bound : Nat,
    l.takeWhile (fun x => decide (x ≤ bound)) = l.filter fun x => decide (x ≤ bound)
  | [], _, _ => rfl
  | a :: rest, sorted, bound => by
      have above := (List.pairwise_cons.mp sorted).1
      by_cases low : a ≤ bound
      · simp only [List.takeWhile_cons, List.filter_cons, low, decide_true, ↓reduceIte,
          takeWhile_eq_filter (List.pairwise_cons.mp sorted).2 bound]
      · simp only [List.takeWhile_cons, List.filter_cons, low, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine (List.filter_eq_nil_iff.mpr fun x member => ?_).symm
        have := above x member
        simp only [decide_eq_true_eq]; omega

/-- An ascending list without its leading values at most `bound` is its filter by values above it. -/
theorem dropWhile_eq_filter : ∀ {l : List Nat}, l.Pairwise (· < ·) → ∀ bound : Nat,
    l.dropWhile (fun x => decide (x ≤ bound)) = l.filter fun x => decide (bound < x)
  | [], _, _ => rfl
  | a :: rest, sorted, bound => by
      have above := (List.pairwise_cons.mp sorted).1
      by_cases low : a ≤ bound
      · have : ¬ bound < a := by omega
        simp only [List.dropWhile_cons, List.filter_cons, low, this, decide_true, decide_false,
          Bool.false_eq_true, ↓reduceIte, dropWhile_eq_filter (List.pairwise_cons.mp sorted).2 bound]
      · have : bound < a := by omega
        simp only [List.dropWhile_cons, List.filter_cons, low, this, decide_true, decide_false,
          Bool.false_eq_true, ↓reduceIte, List.cons.injEq, true_and]
        refine (List.filter_eq_self.mpr fun x member => ?_).symm
        have := above x member
        simp only [decide_eq_true_eq]; omega

/-- `axisWith` read from `children`, the ascending occupied coordinates below each stem: filtering every
declared slot cost each occupied stem its capacity, which a model may declare up to 1999999999. -/
def axisFrom (sparse : Bool) (children : List Nat → List Nat) (stem : List Nat) (capacity : Nat) :
    List Nat :=
  if sparse then (1 :: (children stem).dropWhile (· ≤ 1)).takeWhile (· ≤ capacity)
  else (List.range capacity).map (· + 1)

/-- `descendWith` read from `children`. -/
def descendFrom (sparse : Bool) (children : List Nat → List Nat)
    (stem : List Nat) : List Nat → List (List Nat)
  | [] => [stem]
  | capacity :: rest =>
      (axisFrom sparse children stem capacity).flatMap fun i =>
        descendFrom sparse children (stem ++ [i]) rest

/-- `coordinatesWith` read from `children` and `roots`, the ascending dispatched roots: an ascending list's
admitted values are a stretch of it, so each level takes only its own. -/
def coordinatesFrom (bounds : List Nat) (children : List Nat → List Nat) (roots : List Nat) :
    List (List Nat) :=
  match bounds with
  | [] => []
  | capacity :: rest =>
      ((roots.dropWhile (· ≤ 0)).takeWhile (· ≤ capacity)).flatMap fun i =>
        descendFrom (optimized bounds) children [i] rest

/-- `children` lists, ascending, exactly the coordinates `occupiedPrefix` admits below each stem. -/
def ChildrenOf (occupiedPrefix : List Nat → Bool) (children : List Nat → List Nat) : Prop :=
  ∀ stem, (children stem).Pairwise (· < ·) ∧ ∀ i, i ∈ children stem ↔ occupiedPrefix (stem ++ [i]) = true

theorem axisFrom_eq {occupiedPrefix : List Nat → Bool} {children : List Nat → List Nat}
    (exact : ChildrenOf occupiedPrefix children) (sparse : Bool) (stem : List Nat) (capacity : Nat) :
    axisFrom sparse children stem capacity = axisWith sparse occupiedPrefix stem capacity := by
  unfold axisFrom axisWith
  cases sparse
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.or_true]
    exact (List.filter_eq_self.mpr fun _ _ => rfl).symm
  · simp only [↓reduceIte, Bool.not_true]
    obtain ⟨sorted, member⟩ := exact stem
    have listed : (1 :: (children stem).filter (1 < ·)).Pairwise (· < ·) :=
      List.pairwise_cons.mpr ⟨fun x inside => by simpa using (List.mem_filter.mp inside).2, sorted.filter _⟩
    rw [dropWhile_eq_filter sorted, takeWhile_eq_filter listed, range_filter_eq_of_pairwise listed]
    · apply List.filter_congr
      intro x inside
      have low : 1 ≤ x := by
        rcases List.mem_cons.mp inside with same | later
        · omega
        · have := (List.mem_filter.mp later).2; simp only [decide_eq_true_eq] at this; omega
      simp [low]
    · intro x _ _
      simp only [Bool.or_eq_true, beq_iff_eq, List.mem_cons, List.mem_filter, decide_eq_true_eq, member]
      by_cases one : x = 1
      · simp [one]
      · simp only [one, false_or, Bool.false_eq_true]
        exact ⟨fun h => ⟨h, by omega⟩, fun h => h.1⟩

theorem descendFrom_eq {occupiedPrefix : List Nat → Bool} {children : List Nat → List Nat}
    (exact : ChildrenOf occupiedPrefix children) (sparse : Bool) (stem : List Nat) (bounds : List Nat) :
    descendFrom sparse children stem bounds = descendWith sparse occupiedPrefix stem bounds := by
  induction bounds generalizing stem with
  | nil => rfl
  | cons capacity rest ih => simp only [descendFrom, descendWith, axisFrom_eq exact, ih]

theorem coordinatesFrom_eq {occupiedPrefix : List Nat → Bool} {children : List Nat → List Nat}
    (exact : ChildrenOf occupiedPrefix children) (bounds : List Nat) {root : Nat → Bool} {roots : List Nat}
    (sorted : roots.Pairwise (· < ·)) (dispatched : ∀ i, i ∈ roots ↔ root i = true) :
    coordinatesFrom bounds children roots = coordinatesWith bounds occupiedPrefix root := by
  cases bounds with
  | nil => rfl
  | cons capacity rest =>
      simp only [coordinatesFrom, coordinatesWith]
      have guard : ((List.range capacity).map (· + 1)).filterMap (fun i => if root i = true then some i else none) =
          ((List.range capacity).map (· + 1)).filter root := by
        rw [← List.filterMap_eq_filter]; rfl
      have admitted : (roots.dropWhile (· ≤ 0)).takeWhile (· ≤ capacity) =
          roots.filter fun i => 1 ≤ i && i ≤ capacity := by
        rw [dropWhile_eq_filter sorted, takeWhile_eq_filter (sorted.filter _), List.filter_filter]
        congr 1; funext i; simp only [Bool.and_comm]; congr 1
      rw [guard, range_filter_eq_of_pairwise sorted fun x _ _ => (dispatched x).symm, ← admitted]
      simp only [descendFrom_eq exact]

theorem descend_eq_with (sparse : Bool) (occupied : List (List Nat)) (stem : List Nat) (bounds : List Nat) :
    descend sparse occupied stem bounds =
      descendWith sparse (fun path => occupied.any (path.isPrefixOf ·)) stem bounds := by
  induction bounds generalizing stem with
  | nil => rfl
  | cons capacity rest ih => simp only [descend, descendWith, axis, axisWith, ih]

theorem coordinates_eq_with (bounds : List Nat) (occupied : List (List Nat)) (roots : List Nat) :
    coordinates bounds occupied roots =
      coordinatesWith bounds (fun path => occupied.any (path.isPrefixOf ·)) roots.contains := by
  cases bounds with
  | nil => rfl
  | cons capacity rest => simp only [coordinates, coordinatesWith, descend_eq_with]

end A12Kernel.RuleIterationDomain
