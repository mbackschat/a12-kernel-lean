module

public import A12Kernel.Semantics.Iteration
public import A12Kernel.Semantics.StarCompleteness
public import A12Kernel.FieldBuckets

@[expose] public section

/-! # Checked repeatable-star topology resolution

This boundary starts after path syntax and model lookup have identified one outer-to-inner repeatable ancestry and the first starred axis. It binds only the named axes strictly above that star, derives canonical 1-based child order from explicit document rows, and constructs the existing reopened-domain tree and leaf environment stream together.
-/

namespace A12Kernel

/-- One model-owned repeatable axis on a resolved field path. `none` is an unbounded declaration. -/
structure StarAxis where
  level : RepeatableLevel
  repeatability : Option Nat
  deriving Repr, DecidableEq

namespace StarAxis

/-- Whether one binding exceeds this exact axis's declared capacity. A missing capacity is unbounded; level mismatches are not silently treated as the same axis. -/
def bindingOverLimit (axis : StarAxis)
    (binding : RepeatableLevel × Nat) : Bool :=
  axis.level == binding.1 && match axis.repeatability with
    | none => false
    | some limit => binding.2 > limit

end StarAxis

namespace StarAxes

/-- Whether aligned outer-to-inner axes and bindings contain any over-capacity coordinate. Address-shape validation remains the caller's responsibility. -/
def environmentOverLimit (axes : List StarAxis) (environment : Env) : Bool :=
  (axes.zip environment).any fun binding =>
    binding.1.bindingOverLimit binding.2

end StarAxes

/-- Replace scalar admission with the path-owned over-repetition result when an address exceeds any declared repeatability. Structural row existence remains outside the cell. -/
def CheckedCell.withOverRepetitionIf {α : Type} (cell : CheckedCell α)
    (overLimit : Bool) : CheckedCell α :=
  if overLimit then
    { cell with parsed := none, findings := [.overRepetition] }
  else
    cell

/-- A resolved repeatable ancestry plus the zero-based position of its first star. -/
structure StarPath where
  axes : List StarAxis
  firstStar : Nat
  deriving Repr, DecidableEq

inductive StarAddressingError where
  | temporalValueFailure
  | worldUnavailable
  | typeValidityValueFailure
  | stringExpressionUnavailable
  | storedTextUnavailable (field : FieldId)
  /-- Reached filter arithmetic can exceed the implemented calendar profile; this is a support fault, not a cell finding. -/
  | unsupportedDateCalendar
  | invalidStarPosition (firstStar axisCount : Nat)
  | duplicateAxis (level : RepeatableLevel)
  | invalidRepeatability (level : RepeatableLevel)
  /-- Large filtered products need the consumer's sparse iterator, whose reset/lookahead behavior cannot be replaced by physical-row filtering. -/
  | sparseFilterTraversalRequired
  | missingBinding (level : RepeatableLevel)
  | duplicateBinding (level : RepeatableLevel)
  | invalidBinding (level : RepeatableLevel) (coordinate : Nat)
  | invalidRowDepth (level : RepeatableLevel) (path : List Nat) (expected : Nat)
  | orphanRow (level : RepeatableLevel) (path : List Nat) (parentLevel : RepeatableLevel)
  | nonprefixRows (level : RepeatableLevel) (parent actual : List Nat)
  /-- A group-scope operand has no addressing plan in this theory yet. It exists so that such an operand can never be *answered* — an empty stream would read as "the group contributed no values", which is a wrong result rather than a missing one. This is a representation boundary and not a Kernel refusal. -/
  | unsupportedGroupOperand (group : List String)
  deriving Repr, DecidableEq

def StarAddressingError.isFilterValueFailure : StarAddressingError → Bool
  | .temporalValueFailure | .typeValidityValueFailure => true
  | _ => false

/-- Every prefix of a list of occupied coordinates, filed by its hash. -/
structure OccupiedPrefixes where
  occupied : List (List Nat)
  slots : Nat
  slots_pos : 0 < slots
  table : Array (List (List Nat))
  table_eq : table = slotted slots (fun stem => (hash stem).toNat)
    (occupied.flatMap fun path => (List.range (path.length + 1)).map path.take)

def OccupiedPrefixes.of (occupied : List (List Nat)) : OccupiedPrefixes :=
  let prefixes := occupied.flatMap fun path => (List.range (path.length + 1)).map path.take
  { occupied, slots := prefixes.length + 1, slots_pos := by omega
    table := slotted (prefixes.length + 1) (fun stem => (hash stem).toNat) prefixes, table_eq := rfl }

def OccupiedPrefixes.BuiltFrom (prefixes : OccupiedPrefixes) (occupied : List (List Nat)) : Prop :=
  prefixes.occupied = occupied

/-- The pointer test answers at once for the table built from the occupancy's own list. -/
instance OccupiedPrefixes.decidableBuiltFrom (prefixes : OccupiedPrefixes) (occupied : List (List Nat)) :
    Decidable (prefixes.BuiltFrom occupied) :=
  withPtrEqDecEq _ _ fun _ => inferInstance

/-- Coordinate-prefix occupancy for a sparse filtered walk. Fixed model groups occupy a
coordinate slot too; names do not partition occupancy (Kernel EbenenIterator / KF528). -/
structure FilterOccupancy where
  levels : List (Option RepeatableLevel)
  occupied : List (List Nat)
  /-- `occupied`'s prefixes, built when first read: testing a candidate against every occupied path made a
  filtered star over the rows of one group cost the rows squared (scaling guard, 2026-11-28). -/
  prefixes : Cache (Thunk OccupiedPrefixes) := .of (Thunk.mk fun _ => .of occupied)
  deriving Repr, DecidableEq

/-- The changed axis controls occupancy; lower axes restart a dense search until a filter holds. -/
def FilterOccupancy.changedPrefix : List Nat → List Nat → List Nat
  | before :: rest, current :: remaining =>
      current :: (if before == current then changedPrefix rest remaining else [])
  | _, remaining => remaining

def FilterOccupancy.coordinates (occupancy : FilterOccupancy) (environment : Env) : List Nat :=
  occupancy.levels.map fun level => level.bind (fun key => environment.lookup key) |>.getD 1

/-- Before the first kept candidate every coordinate is searched. Thereafter only the prefix
through the first changed axis must be occupied; rejected filters do not advance this cursor. -/
def FilterOccupancy.allowsAfter (occupancy : FilterOccupancy)
    (previous : Option Env) (candidate : Env) : Bool :=
  match previous with
  | none => true
  | some previous =>
      let stem := changedPrefix (occupancy.coordinates previous) (occupancy.coordinates candidate)
      occupancy.occupied.any (stem.isPrefixOf ·)

private theorem contains_prefixes (occupied : List (List Nat)) (stem : List Nat) :
    (occupied.flatMap fun path => (List.range (path.length + 1)).map path.take).contains stem =
      occupied.any (stem.isPrefixOf ·) := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.any_eq_true]
  simp only [List.mem_flatMap, List.mem_map, List.mem_range, List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨path, member, length, _, taken⟩
    exact ⟨path, member, taken ▸ List.take_prefix length path⟩
  · rintro ⟨path, member, isPrefix⟩
    exact ⟨path, member, stem.length, Nat.lt_succ_of_le isPrefix.length_le,
      (List.prefix_iff_eq_take.mp isPrefix).symm⟩

/-- `allowsAfter`, the occupied prefixes read from the occupancy's table. -/
def FilterOccupancy.allowsAfterFast (occupancy : FilterOccupancy)
    (previous : Option Env) (candidate : Env) : Bool :=
  match previous with
  | none => true
  | some previous =>
      let stem := changedPrefix (occupancy.coordinates previous) (occupancy.coordinates candidate)
      occupancy.prefixes.read
        (fun prefixes =>
          if prefixes.get.BuiltFrom occupancy.occupied then
            (prefixes.get.table.getD ((hash stem).toNat % prefixes.get.slots) []).contains stem
          else occupancy.occupied.any (stem.isPrefixOf ·))
        (fun _ => occupancy.occupied.any (stem.isPrefixOf ·)) (by
          intro prefixes
          split
          · next built =>
              rw [prefixes.get.table_eq, slotted_contains _ prefixes.get.slots_pos, built, contains_prefixes]
          · rfl)

@[csimp] theorem FilterOccupancy.allowsAfter_eq_fast : @allowsAfter = @allowsAfterFast := by
  funext occupancy previous candidate
  unfold allowsAfter allowsAfterFast
  cases previous with
  | none => rfl
  | some previous => dsimp only; rw [Cache.read_eq]

/-- Consumer-selected traversal. `requireSmall` preserves the bounded API's refusal when its
caller has not supplied a large-domain policy; it never guesses sparse behavior. -/
inductive FilterTraversalMode where
  | dense
  | sparse
  | requireSmall
  deriving Repr, DecidableEq

/-- A bounded candidate space with the consumer's optional sparse traversal policy. Keeping the
policy separate from the list preserves predicate-dependent reset and successor search. -/
structure FilterTraversal where
  candidates : List Env
  occupancy : Option FilterOccupancy := none
  deriving Repr, DecidableEq

namespace StarPath

/-- Repeatable levels strictly above the first star, which stay fixed by the surrounding rule environment. The starred level and every deeper axis are operand-local.

    This splits a plan the same way whatever the plan addresses, so a starred field path and a starred group path answer it identically rather than each restating the arithmetic. -/
def bindingScope (path : StarPath) : List RepeatableLevel :=
  (path.axes.take path.firstStar).map (·.level)

/-- Repeatable levels this plan reopens, beginning at its first star. -/
def reopenedScope (path : StarPath) : List RepeatableLevel :=
  (path.axes.drop path.firstStar).map (·.level)

private def invalidRepeatability? : List StarAxis → Option RepeatableLevel
  | [] => none
  | axis :: rest =>
      if axis.repeatability == some 0 then some axis.level else invalidRepeatability? rest

/-- Validate the model-independent invariants that checked path lowering must establish. -/
@[no_expose] def validate (path : StarPath) : Except StarAddressingError Unit := do
  if path.firstStar >= path.axes.length then
    throw (.invalidStarPosition path.firstStar path.axes.length)
  match RowIndex.firstDuplicate? (path.axes.map (·.level)) with
  | some level => throw (.duplicateAxis level)
  | none => pure ()
  match invalidRepeatability? path.axes with
  | some level => throw (.invalidRepeatability level)
  | none => pure ()

/-- An environment binding failure is the star-addressing failure of the same level. -/
def _root_.A12Kernel.EnvBindingError.toStarAddressingError : EnvBindingError → StarAddressingError
  | .missingBinding level => .missingBinding level
  | .duplicateBinding level => .duplicateBinding level
  | .zeroBinding level => .invalidBinding level 0

/-- Keep only the exact named outer bindings above the first star. Bindings at the starred level and below are deliberately discarded. -/
def boundEnvironment (path : StarPath) (outer : Env) : Except StarAddressingError Env :=
  (path.axes.take path.firstStar).mapM fun axis => do
    let coordinate ←
      (outer.bindingAt axis.level).mapError EnvBindingError.toStarAddressingError
    pure (axis.level, coordinate)

/-- Enumerate a finite declared suffix without materializing rows. Field-fill filters use this
same coordinate space in validation and computation (filtered-fill grids, 2026-10-03/04). -/
def declaredEnvironments? (path : StarPath) (outer : Env) :
    Except StarAddressingError (Option (List Env)) := do
  let bound ← path.boundEnvironment outer
  if StarAxes.environmentOverLimit path.axes bound then return some []
  let mut environments := [bound]
  for axis in path.axes.drop path.firstStar do
    let some capacity := axis.repeatability | return none
    environments := environments.flatMap fun parent =>
      (List.range capacity).map fun index => parent ++ [(axis.level, index + 1)]
  pure (some environments)

/-- Reopen the cartesian suffix up to observed depth maxima, clipped by declaration capacity.
An empty input still contributes coordinate one (Kernel GroupFillCache / EntityIterator; KF528).
The bound is supplied per named axis so model group depth never becomes repeatable-axis ordinal. -/
def boundedFilterEnvironments (path : StarPath) (outer : Env)
    (maximum : RepeatableLevel → Nat) (sparse : Bool := false) :
    Except StarAddressingError (List Env) := do
  path.validate
  let bound ← path.boundEnvironment outer
  if StarAxes.environmentOverLimit path.axes bound then return []
  let suffix := (path.axes.drop path.firstStar).map fun axis =>
    let extent := max 1 (maximum axis.level)
    (axis.level, min (axis.repeatability.getD extent) extent)
  if sparse && (suffix.foldl (fun count axis => count * axis.2) 1) > 100 then
    throw .sparseFilterTraversalRequired
  pure (suffix.foldl (fun environments axis => environments.flatMap fun parent =>
    (List.range axis.2).map fun index => parent ++ [(axis.1, index + 1)]) [bound])

end StarPath

structure ResolvedStarTopology where
  domain : ReopenedStarDomain
  environments : List Env

mutual
  /-- Ordered correspondence between one reopened tree and its complete named leaf environments. Each tree coordinate extends the exact outer prefix at its named level. -/
  inductive ReopenedStarDomain.EnvironmentCorrespondence :
      List RepeatableLevel → Env → ReopenedStarDomain → List Env → Prop
    | selected (base : Env) :
        ReopenedStarDomain.EnvironmentCorrespondence
          [] base .selectedLeaf [base]
    | repeatable (level : RepeatableLevel)
        (levels : List RepeatableLevel) (base : Env)
        (repeatability : Option Nat) (rows : ReopenedStarRows)
        (environments : List Env)
        (correspondence :
          ReopenedStarRows.EnvironmentCorrespondence
            level levels base rows environments) :
        ReopenedStarDomain.EnvironmentCorrespondence
          (level :: levels) base
          (.repeatable repeatability rows) environments

  /-- Ordered sibling correspondence. A child contributes all of its leaf environments before the remaining sibling rows. -/
  inductive ReopenedStarRows.EnvironmentCorrespondence :
      RepeatableLevel → List RepeatableLevel → Env →
        ReopenedStarRows → List Env → Prop
    | nil (level : RepeatableLevel) (levels : List RepeatableLevel)
        (base : Env) :
        ReopenedStarRows.EnvironmentCorrespondence
          level levels base .nil []
    | cons (level : RepeatableLevel) (levels : List RepeatableLevel)
        (base : Env) (coordinate : Nat) (child : ReopenedStarDomain)
        (rest : ReopenedStarRows) (childEnvironments restEnvironments : List Env)
        (childCorrespondence :
          ReopenedStarDomain.EnvironmentCorrespondence levels
            (base ++ [(level, coordinate)])
            child childEnvironments)
        (restCorrespondence :
          ReopenedStarRows.EnvironmentCorrespondence level levels base
            rest restEnvironments) :
        ReopenedStarRows.EnvironmentCorrespondence level levels base
          (.cons coordinate child rest)
          (childEnvironments ++ restEnvironments)
end

namespace ResolvedStarTopology

/-- Classify selected leaves in the same canonical order used to construct the reopened tree. -/
def toResolvedSide (resolved : ResolvedStarTopology)
    (read : Env → ValueListCell kind) (hasHaving : Bool := false) : ResolvedValueListSide kind :=
  resolved.domain.toResolvedSide (resolved.environments.map read) hasHaving

end ResolvedStarTopology

namespace Document

@[no_expose] def rowWithWrongDepth? (document : Document) (axis : StarAxis) (depth : Nat) : Option RowAddr :=
  document.instantiatedRows.find? fun row => row.group == axis.level && row.path.length != depth

@[no_expose] def orphanRow? (document : Document) (axis : StarAxis) (parentLevel : RepeatableLevel) (depth : Nat) : Option RowAddr :=
  document.instantiatedRows.find? fun row =>
    row.group == axis.level && !document.instantiatedRows.contains {
      group := parentLevel
      path := row.path.take (depth - 1)
    }

/-- `rowWithWrongDepth?` over the rows at the axis's level. Validating an operand's rows scanned every row
of the document per axis, and a computation run resolves operands per step (scaling guard, 2026-11-16). -/
@[no_expose] def rowWithWrongDepthFast? (document : Document) (axis : StarAxis) (depth : Nat) : Option RowAddr :=
  (document.rowsAtLevel axis.level).find? (·.path.length != depth)

@[csimp] theorem rowWithWrongDepth?_eq_fast : @rowWithWrongDepth? = @rowWithWrongDepthFast? := by
  funext document axis depth
  simp only [rowWithWrongDepth?, rowWithWrongDepthFast?, Document.rowsAtLevel, List.find?_filter]
  congr 1
  funext row
  by_cases atLevel : row.group = axis.level <;> by_cases same : row.path.length = depth <;>
    simp [atLevel, same]

/-- `orphanRow?` over the rows at the axis's level, testing each parent through the row table. -/
@[no_expose] def orphanRowFast? (document : Document) (axis : StarAxis) (parentLevel : RepeatableLevel) (depth : Nat) :
    Option RowAddr :=
  (document.rowsAtLevel axis.level).find? fun row =>
    !document.hasRow { group := parentLevel, path := row.path.take (depth - 1) }

@[csimp] theorem orphanRow?_eq_fast : @orphanRow? = @orphanRowFast? := by
  funext document axis parentLevel depth
  simp only [orphanRow?, orphanRowFast?, Document.rowsAtLevel, Document.hasRow, List.find?_filter]
  congr 1
  funext row
  by_cases atLevel : row.group = axis.level <;> simp [atLevel]

/-- One axis's rows: each at `depth`, under a row of `parentLevel`. -/
@[no_expose] def validateAxisRows (document : Document) (axis : StarAxis) (depth : Nat)
    (parentLevel : Option RepeatableLevel) : Except StarAddressingError Unit := do
  match document.rowWithWrongDepth? axis depth with
  | some row => throw (.invalidRowDepth axis.level row.path depth)
  | none => pure ()
  match parentLevel with
  | none => pure ()
  | some parent =>
      match document.orphanRow? axis parent depth with
      | some row => throw (.orphanRow axis.level row.path parent)
      | none => pure ()

private theorem validateAxisRows_of_shape (document : Document) (axis : StarAxis) (depth : Nat)
    (parentLevel : Option RepeatableLevel) {rows : List RowAddr} (built : rows = document.instantiatedRows)
    (shape : LevelShape rows) (level : shape.level = axis.level) (atDepth : shape.depth = some depth)
    (parented : ∀ parent, parentLevel = some parent → RowsParented rows axis.level parent) :
    validateAxisRows document axis depth parentLevel = pure () := by
  subst built
  have deep : ∀ row ∈ document.instantiatedRows, row.group = axis.level → row.path.length = depth :=
    fun row member grouped => shape.depth_sound depth atDepth row member (level ▸ grouped)
  have wrong : document.rowWithWrongDepth? axis depth = none := by
    unfold Document.rowWithWrongDepth?
    rw [List.find?_eq_none]
    intro row member
    by_cases grouped : row.group = axis.level <;> simp [grouped, deep row member]
  unfold validateAxisRows
  rw [wrong]
  cases parentLevel with
  | none => rfl
  | some parent =>
      have orphan : document.orphanRow? axis parent depth = none := by
        unfold Document.orphanRow?
        rw [List.find?_eq_none]
        intro row member
        by_cases grouped : row.group = axis.level
        · have parentRow := parented parent rfl row member grouped
          rw [List.dropLast_eq_take, deep row member grouped] at parentRow
          simpa [grouped] using parentRow
        · simp [grouped]
      simp only [orphan]

private theorem parented_of_settled (table : RowTable) (axis : StarAxis) (shape : LevelShape table.rows)
    (level : shape.level = axis.level) (parentLevel : Option RepeatableLevel)
    (settled : (parentLevel.all fun parent =>
      (table.parentTested axis.level parent).val || shape.parents.get.contains parent) = true) :
    ∀ parent, parentLevel = some parent → RowsParented table.rows axis.level parent := by
  intro parent same row member grouped
  subst same
  simp only [Option.all_some, Bool.or_eq_true] at settled
  rcases settled with tested | listed
  · exact (table.parentTested axis.level parent).property tested row member grouped
  · exact shape.parents_sound parent (by simpa using listed) row member (level ▸ grouped)

/-- `validateAxisRows` answered by the axis level's shape where it settles both checks, a parent first by the
table's test of the pair and only then by the shape's candidates. -/
@[no_expose] def validateAxisRowsFast (document : Document) (axis : StarAxis) (depth : Nat)
    (parentLevel : Option RepeatableLevel) : Except StarAddressingError Unit :=
  document.rowTable.read
    (fun table =>
      if built : table.get.BuiltFrom document.instantiatedRows then
        match (table.get.shapes.get.getD (axis.level % table.get.slots) []).find? (·.level == axis.level) with
        | some shape =>
            if settled : shape.level = axis.level ∧ shape.depth = some depth ∧
                (parentLevel.all fun parent =>
                  (table.get.parentTested axis.level parent).val || shape.parents.get.contains parent) = true then
              pure ()
            else validateAxisRows document axis depth parentLevel
        | none => validateAxisRows document axis depth parentLevel
      else validateAxisRows document axis depth parentLevel)
    (fun _ => validateAxisRows document axis depth parentLevel) (by
      intro table
      split
      · next built =>
          split
          · next shape _ =>
              split
              · next settled =>
                  exact (validateAxisRows_of_shape document axis depth parentLevel built shape settled.1
                    settled.2.1 (parented_of_settled table.get axis shape settled.1 parentLevel settled.2.2)).symm
              · rfl
          · rfl
      · rfl)

@[csimp] theorem validateAxisRows_eq_fast : @validateAxisRows = @validateAxisRowsFast := by
  funext document axis depth parentLevel
  rw [validateAxisRowsFast, Cache.read_eq]

private def validateRows (document : Document) :
    List StarAxis → Nat → Option RepeatableLevel → Except StarAddressingError Unit
  | [], _, _ => pure ()
  | axis :: axes, depth, parentLevel => do
      validateAxisRows document axis depth parentLevel
      validateRows document axes (depth + 1) (some axis.level)

@[no_expose] def coordinatesAt (document : Document) (level : RepeatableLevel) (parent : List Nat) : List Nat :=
  document.instantiatedRows.filterMap fun row =>
    if row.group == level && row.path.take parent.length == parent then
      match row.path.drop parent.length with
      | [coordinate] => some coordinate
      | _ => none
    else
      none

/-- `coordinatesAt` over the rows directly below `parent` at `level`; their prefix test and single-step
match always hold for those rows and stay only to keep the equality proof structural. -/
@[no_expose] def coordinatesAtFast (document : Document) (level : RepeatableLevel) (parent : List Nat) : List Nat :=
  (document.rowsUnder level parent).filterMap fun row =>
    if row.path.take parent.length == parent then
      match row.path.drop parent.length with
      | [coordinate] => some coordinate
      | _ => none
    else
      none

@[csimp] theorem coordinatesAt_eq_fast : @coordinatesAt = @coordinatesAtFast := by
  funext document level parent
  simp only [coordinatesAt, coordinatesAtFast, Document.rowsUnder, List.filterMap_filter]
  congr
  funext row
  by_cases atLevel : row.group = level
  · by_cases under : row.path.dropLast = parent
    · simp [atLevel, under]
    · simp only [atLevel, beq_self_eq_true, Bool.true_and, under, beq_iff_eq, ↓reduceIte]
      split
      · next prefixed =>
          split
          · next coordinate single =>
              exfalso
              apply under
              have whole : row.path = parent ++ [coordinate] := by
                rw [← List.take_append_drop parent.length row.path, prefixed, single]
              rw [whole, List.dropLast_concat]
          · rfl
      · rfl
  · simp [atLevel]

def expectedCoordinates (count : Nat) : List Nat :=
  (List.range count).map (· + 1)

@[no_expose] def canonicalCoordinates (level : RepeatableLevel) (parent coordinates : List Nat) :
    Except StarAddressingError (List Nat) := do
  let expected := expectedCoordinates coordinates.length
  if RowIndex.hasDuplicates coordinates || !expected.all coordinates.contains then
    throw (.nonprefixRows level parent coordinates)
  pure expected

private theorem hasDuplicates_eq_false_iff : ∀ rows : List RowIndex, RowIndex.hasDuplicates rows = false ↔ rows.Nodup
  | [] => by simp [RowIndex.hasDuplicates, RowIndex.firstDuplicate?]
  | row :: rest => by
      have tail := hasDuplicates_eq_false_iff rest
      simp only [RowIndex.hasDuplicates, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at tail ⊢
      by_cases member : row ∈ rest
      · simp [RowIndex.firstDuplicate?, member]
      · simp [RowIndex.firstDuplicate?, member, tail]

private theorem expectedCoordinates_nodup (count : Nat) : (expectedCoordinates count).Nodup := by
  unfold expectedCoordinates
  rw [List.Nodup, List.pairwise_map]
  exact List.pairwise_lt_range.imp fun lt => by omega

private theorem expectedCoordinates_sorted (count : Nat) :
    (expectedCoordinates count).Pairwise fun a b => decide (a ≤ b) = true := by
  unfold expectedCoordinates
  rw [List.pairwise_map]
  exact List.pairwise_le_range.imp fun le => by simpa using le

/-- A list containing each of `1 … n`, `n` its length, holds no other coordinate. -/
private theorem subset_expected {coordinates : List Nat}
    (covers : ∀ e ∈ expectedCoordinates coordinates.length, e ∈ coordinates) :
    ∀ c ∈ coordinates, c ∈ expectedCoordinates coordinates.length := by
  intro c member
  apply Classical.byContradiction
  intro outside
  have within : expectedCoordinates coordinates.length ⊆ coordinates.erase c := fun e expected =>
    (List.mem_erase_of_ne (fun same => outside (by rw [← same]; exact expected))).mpr (covers e expected)
  have bound := (expectedCoordinates_nodup coordinates.length).length_le_of_subset within
  rw [List.length_erase_of_mem member] at bound
  simp only [expectedCoordinates, List.length_map, List.length_range] at bound
  have positive := List.length_pos_of_mem member
  omega

private theorem canonical_iff_sorted (coordinates : List Nat) :
    (RowIndex.hasDuplicates coordinates = false ∧
        (expectedCoordinates coordinates.length).all coordinates.contains = true) ↔
      coordinates.mergeSort (fun a b => decide (a ≤ b)) = expectedCoordinates coordinates.length := by
  have sortedPerm := List.mergeSort_perm coordinates (fun a b => decide (a ≤ b))
  rw [hasDuplicates_eq_false_iff, List.all_eq_true]
  simp only [List.contains_iff_mem]
  constructor
  · rintro ⟨distinct, covers⟩
    have perm : coordinates.Perm (expectedCoordinates coordinates.length) :=
      (List.perm_ext_iff_of_nodup distinct (expectedCoordinates_nodup _)).mpr fun c =>
        ⟨subset_expected covers c, covers c⟩
    exact (sortedPerm.trans perm).eq_of_pairwise
      (fun a b _ _ le ge => Nat.le_antisymm (by simpa using le) (by simpa using ge))
      (List.pairwise_mergeSort (fun _ _ _ ab bc => by simp only [decide_eq_true_eq] at *; omega)
        (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) coordinates)
      (expectedCoordinates_sorted _)
  · intro sorted
    have perm : coordinates.Perm (expectedCoordinates coordinates.length) := sorted ▸ sortedPerm.symm
    exact ⟨perm.nodup_iff.mpr (expectedCoordinates_nodup _), fun e member => perm.mem_iff.mpr member⟩

/-- `canonicalCoordinates` comparing the sorted coordinates with `1 … n`: testing each coordinate against the
others, and each expected one against them, grew with a parent's rows squared. -/
@[no_expose] def canonicalCoordinatesFast (level : RepeatableLevel) (parent coordinates : List Nat) :
    Except StarAddressingError (List Nat) :=
  let expected := expectedCoordinates coordinates.length
  if coordinates.mergeSort (fun a b => decide (a ≤ b)) != expected then
    throw (.nonprefixRows level parent coordinates)
  else pure expected

@[csimp] theorem canonicalCoordinates_eq_fast : @canonicalCoordinates = @canonicalCoordinatesFast := by
  funext level parent coordinates
  unfold canonicalCoordinates canonicalCoordinatesFast
  have agree := canonical_iff_sorted coordinates
  by_cases sorted : coordinates.mergeSort (fun a b => decide (a ≤ b)) = expectedCoordinates coordinates.length
  · obtain ⟨distinct, covers⟩ := agree.mpr sorted
    simp [distinct, covers, sorted]
  · have failing : (RowIndex.hasDuplicates coordinates ||
        !(expectedCoordinates coordinates.length).all coordinates.contains) = true := by
      cases distinct : RowIndex.hasDuplicates coordinates <;>
        cases covers : (expectedCoordinates coordinates.length).all coordinates.contains <;> simp_all
    simp [failing, sorted]
    rfl

private def resolveAxes (document : Document) :
    List StarAxis → List Nat → Env → Except StarAddressingError ResolvedStarTopology
  | [], _, environment => pure { domain := .selectedLeaf, environments := [environment] }
  | axis :: axes, parent, environment => do
      let coordinates ← canonicalCoordinates axis.level parent (document.coordinatesAt axis.level parent)
      let children ← coordinates.mapM fun coordinate => do
        let child ← resolveAxes document axes (parent ++ [coordinate])
          (environment ++ [(axis.level, coordinate)])
        pure (coordinate, child)
      let rows := children.foldr
        (fun child rest => .cons child.1 child.2.domain rest) ReopenedStarRows.nil
      pure {
        domain := .repeatable axis.repeatability rows
        environments := children.flatMap (·.2.environments)
      }

private theorem resolveAxes_environmentCorrespondence
    (document : Document) (axes : List StarAxis)
    (parent : List Nat) (base : Env)
    (resolved : ResolvedStarTopology)
    (resolution :
      document.resolveAxes axes parent base = .ok resolved) :
    ReopenedStarDomain.EnvironmentCorrespondence
      (axes.map (·.level)) base
      resolved.domain resolved.environments := by
  induction axes generalizing parent base resolved with
  | nil =>
      cases resolution
      exact .selected base
  | cons axis axes induction =>
      simp only [resolveAxes] at resolution
      cases coordinatesResult :
          canonicalCoordinates axis.level parent
            (document.coordinatesAt axis.level parent) with
      | error cause =>
          simp [coordinatesResult, bind, Except.bind] at resolution
      | ok coordinates =>
          simp only [coordinatesResult, bind, Except.bind] at resolution
          split at resolution
          · contradiction
          · rename_i children mappedChildren
            cases resolution
            apply ReopenedStarDomain.EnvironmentCorrespondence.repeatable
            clear coordinatesResult
            induction coordinates generalizing children with
              | nil =>
                  simp only [List.mapM_nil, pure, Except.pure]
                    at mappedChildren
                  cases mappedChildren
                  exact .nil axis.level (axes.map (·.level)) base
              | cons coordinate coordinates coordinateInduction =>
                  simp only [List.mapM_cons, bind, Except.bind]
                    at mappedChildren
                  cases childResult :
                      document.resolveAxes axes
                        (parent ++ [coordinate])
                        (base ++ [(axis.level, coordinate)]) with
                  | error cause =>
                      simp [childResult] at mappedChildren
                  | ok child =>
                      simp only [childResult, pure, Except.pure]
                        at mappedChildren
                      split at mappedChildren
                      · contradiction
                      · rename_i rest restResult
                        cases mappedChildren
                        exact .cons axis.level (axes.map (·.level)) base
                          coordinate child.domain
                          (rest.foldr
                            (fun current remaining =>
                              .cons current.1 current.2.domain remaining)
                            ReopenedStarRows.nil)
                          child.environments
                          (rest.flatMap (·.2.environments))
                          (induction
                            (parent := parent ++ [coordinate])
                            (base := base ++ [(axis.level, coordinate)])
                            (resolved := child) childResult)
                          (coordinateInduction rest restResult)

end Document

/-- The physical topology a star addresses, over-limit rows included: the actual nested rows the
checked path selects, independent of storage encounter order and never materializing a declared
Cartesian tail. Only a reader of the topology itself takes it, such as a row count or the rows a rule
iterates; an operand stream reads `resolveInCapacity`, so the two names carry the choice every caller
must make. -/
@[no_expose] def StarPath.resolveTopology (path : StarPath) (document : Document) (outer : Env) :
    Except StarAddressingError ResolvedStarTopology := do
  path.validate
  document.validateRows path.axes 1 none
  let bound ← path.boundEnvironment outer
  document.resolveAxes (path.axes.drop path.firstStar) (bound.map (·.2)) bound

/-- Project both cells and completeness onto the operand's declared-capacity domain
(spec/07). An excluded bound prefix has no capacity to complete; its empty projection
uses a zero-capacity root. Physical topology remains available through `resolveTopology`. -/
def ResolvedStarTopology.inCapacity (resolved : ResolvedStarTopology)
    (axes : List StarAxis) (boundOverLimit : Bool := false) : ResolvedStarTopology :=
  { domain := if boundOverLimit then .repeatable (some 0) .nil else resolved.domain.inCapacity
    environments := resolved.environments.filter fun environment =>
      !StarAxes.environmentOverLimit axes environment }

/-- Resolve the topology and narrow it to the declared-capacity extent. -/
def StarPath.resolveInCapacity (path : StarPath) (document : Document) (outer : Env) :
    Except StarAddressingError ResolvedStarTopology := do
  let physical ← path.resolveTopology document outer
  let bound ← path.boundEnvironment outer
  return physical.inCapacity path.axes (StarAxes.environmentOverLimit path.axes bound)

/-- Resolve the shared topology and retain only environments within every declared repeatability. -/
def StarPath.inCapacityEnvironments (path : StarPath)
    (document : Document) (outer : Env) : Except StarAddressingError (List Env) :=
  (·.environments) <$> path.resolveInCapacity document outer

/-- Resolve one declaration under an operand's bound depth. Fully bound repeated declarations
contribute only an instantiated in-capacity row; reopened declarations retain their omitted tail. -/
def StarAxes.resolveOperandExtent (axes : List StarAxis) (document : Document)
    (outer : Env) (boundCount : Nat) : Except StarAddressingError (List Env × Bool) := do
  if axes.isEmpty then return ([[]], false)
  if boundCount < axes.length then
    let resolved ← ({ axes, firstStar := boundCount } : StarPath).resolveInCapacity document outer
    return (resolved.environments, resolved.domain.hasOpenTail)
  let scope := axes.map (·.level)
  let path ← (outer.pathForScope scope).mapError (·.toStarAddressingError)
  let environment := scope.zip path
  let instantiated := document.hasRow { group := scope.getLast?.getD 0, path }
  return (if instantiated && !StarAxes.environmentOverLimit axes environment then [environment] else [], false)

/-- A successful checked star resolution constructs its hierarchical tree and ordered leaf environments from the same named axes and exact bound outer prefix. -/
theorem StarPath.resolveTopology_environmentCorrespondence
    (path : StarPath) (document : Document) (outer : Env)
    (resolved : ResolvedStarTopology)
    (resolution : path.resolveTopology document outer = .ok resolved) :
    ∃ bound,
      path.boundEnvironment outer = .ok bound ∧
      ReopenedStarDomain.EnvironmentCorrespondence
        ((path.axes.drop path.firstStar).map (·.level))
        bound resolved.domain resolved.environments := by
  simp only [StarPath.resolveTopology] at resolution
  cases validation : path.validate with
  | error cause =>
      rw [validation] at resolution
      cases resolution
  | ok validated =>
      rw [validation] at resolution
      cases rowValidation :
          Document.validateRows document path.axes 1 none with
      | error cause =>
          rw [rowValidation] at resolution
          cases resolution
      | ok validRows =>
          rw [rowValidation] at resolution
          cases boundResult : path.boundEnvironment outer with
          | error cause =>
              rw [boundResult] at resolution
              cases resolution
          | ok bound =>
              rw [boundResult] at resolution
              change document.resolveAxes
                  (path.axes.drop path.firstStar)
                  (bound.map (·.2)) bound = .ok resolved at resolution
              exact ⟨bound, rfl,
                Document.resolveAxes_environmentCorrespondence
                  document (path.axes.drop path.firstStar)
                  (bound.map (·.2)) bound resolved resolution⟩

end A12Kernel
