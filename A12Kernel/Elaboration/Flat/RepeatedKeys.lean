module

public import A12Kernel.Elaboration.Flat.Lookup

@[expose] public section

/-! # Repeated keys and prefixed group paths through slot tables

`FlatModel.validate` refuses a model whose fields repeat an id or a path, whose repeatable groups repeat a
path or a level, or whose field path is a prefix of a group path, each by a scan comparing every element
with every later one, so a model's validation grew with its size squared (scaling guard, 2026-11-16). These
forms file the elements once by a slot key, and `firstRepeated_eq`, `firstRepeatedFast?_eq` and
`firstPrefixedIn_eq` relate them to the scans' own account, so `Model.lean` compiles them in place of the
scans while the scans stay the definitions `validate`'s definitional discharge reduces
([LF228](../../../docs/LEAN-FINDINGS.md)). -/

namespace A12Kernel

private theorem find?_congr_mem {p q : α → Bool} :
    ∀ {xs : List α}, (∀ x ∈ xs, p x = q x) → xs.find? p = xs.find? q
  | [], _ => rfl
  | x :: rest, same => by
      rw [List.find?_cons, List.find?_cons, same x List.mem_cons_self,
        find?_congr_mem fun y member => same y (List.mem_cons_of_mem _ member)]

/-- A scan returning the key of the first element whose key occurs again later, as `duplicateId?` and
its siblings do, is the first element whose key occurs at least twice in the whole list: the first such
element is its key's first occurrence, so a later one exists. -/
theorem firstRepeated_eq [BEq β] [LawfulBEq β] (key : α → β) (step : List α → Option β)
    (nil : step [] = none)
    (cons : ∀ x rest, step (x :: rest) =
      if rest.any (fun candidate => key candidate == key x) then some (key x) else step rest)
    (xs : List α) :
    step xs = (xs.find? fun x => 2 ≤ (xs.filter fun candidate => key candidate == key x).length).map key := by
  induction xs with
  | nil => simp [nil]
  | cons x rest ih =>
      rw [cons]
      by_cases later : rest.any (fun candidate => key candidate == key x) = true
      · have occurs : 0 < (rest.filter fun candidate => key candidate == key x).length := by
          rw [List.length_filter_pos_iff]; simpa using later
        simp only [later, ↓reduceIte]
        rw [List.find?_cons_of_pos (by simp; omega)]; rfl
      · have none : rest.filter (fun candidate => key candidate == key x) = [] := by
          rw [List.filter_eq_nil_iff]; simpa using later
        simp only [later, Bool.false_eq_true, ↓reduceIte]
        rw [List.find?_cons_of_neg (by simp [none]), ih]
        congr 1
        apply find?_congr_mem
        intro y member
        have apart : (key x == key y) = false := by
          rw [beq_eq_false_iff_ne]; intro same
          exact later (List.any_eq_true.mpr ⟨y, member, by simp [same]⟩)
        simp [apart]

/-- The key of the first element whose key occurs at least twice, counted in the element's slot. -/
def firstRepeatedFast? [BEq β] (slotKey : α → Nat) (key : α → β) (xs : List α) : Option β :=
  let slots := xs.length + 1
  let table := slotted slots slotKey xs
  (xs.find? fun x => 2 ≤ ((table.getD (slotKey x % slots) []).filter fun candidate =>
    key candidate == key x).length).map key

theorem firstRepeatedFast?_eq [BEq β] [LawfulBEq β] (slotKey : α → Nat) (key : α → β)
    (agrees : ∀ a b, key a = key b → slotKey a = slotKey b) (xs : List α) :
    firstRepeatedFast? slotKey key xs =
      (xs.find? fun x => 2 ≤ (xs.filter fun candidate => key candidate == key x).length).map key := by
  unfold firstRepeatedFast?
  dsimp only
  congr 1
  apply find?_congr_mem
  intro x _
  rw [slotted_filter _ _ _ (Nat.succ_pos _) (fun _ same => agrees _ _ (beq_iff_eq.mp same))]

/-- Every prefix of each path paired with that path, in the paths' order. -/
def prefixEntries (paths : List GroupPath) : List (GroupPath × GroupPath) := prefixEntriesBy id paths

/-- The table size `prefixTable` files `paths`' prefix entries into. -/
def prefixSlots (paths : List GroupPath) : Nat := (prefixEntries paths).length + 1

/-- Every prefix of every path, filed by the prefix's hash. -/
def prefixTable (paths : List GroupPath) : Array (List (GroupPath × GroupPath)) :=
  slotted (prefixSlots paths) (fun entry => (hash entry.1).toNat) (prefixEntries paths)

/-- The first path `leading` is a prefix of, read from the slot of `leading`; the table and its size are
arguments so a caller builds them once for many lookups. -/
def firstPrefixedIn (table : Array (List (GroupPath × GroupPath))) (slots : Nat) (leading : GroupPath) :
    Option GroupPath :=
  ((table.getD ((hash leading).toNat % slots) []).find? (·.1 == leading)).map (·.2)

theorem firstPrefixedIn_eq (paths : List GroupPath) (leading : GroupPath) :
    firstPrefixedIn (prefixTable paths) (prefixSlots paths) leading =
      paths.find? (GroupPath.isPrefixOf leading ·) := by
  unfold firstPrefixedIn prefixTable prefixSlots
  rw [← List.head?_filter,
    slotted_filter _ _ _ (Nat.succ_pos _) (fun _ same => by rw [beq_iff_eq.mp same]), ← List.head?_map,
    prefixEntries, prefixEntriesBy_at, List.head?_filter]
  rfl

/-- The first field id declared again later. -/
def duplicateId? : List FlatFieldDecl → Option FieldId
  | [] => none
  | declaration :: rest =>
      if rest.any (fun candidate => candidate.id == declaration.id) then
        some declaration.id
      else
        duplicateId? rest

/-- `duplicateId?`, its later occurrences counted in a slot table. -/
def duplicateIdFast? : List FlatFieldDecl → Option FieldId := firstRepeatedFast? (·.id) (·.id)

@[csimp] theorem duplicateId?_eq_fast : @duplicateId? = @duplicateIdFast? := by
  funext xs
  rw [duplicateIdFast?, firstRepeatedFast?_eq _ _ (fun _ _ same => same)]
  exact firstRepeated_eq (·.id) duplicateId? rfl (fun _ _ => rfl) xs

/-- The first field path declared again later. -/
def duplicatePath? : List FlatFieldDecl → Option (List String)
  | [] => none
  | declaration :: rest =>
      if rest.any (fun candidate => candidate.path == declaration.path) then
        some declaration.path
      else
        duplicatePath? rest

/-- `duplicatePath?`, its later occurrences counted in a slot table. -/
def duplicatePathFast? : List FlatFieldDecl → Option (List String) := firstRepeatedFast? (fun declaration => (hash declaration.path).toNat) (·.path)

@[csimp] theorem duplicatePath?_eq_fast : @duplicatePath? = @duplicatePathFast? := by
  funext xs
  rw [duplicatePathFast?, firstRepeatedFast?_eq _ _ (fun _ _ same => by simp only [same])]
  exact firstRepeated_eq (·.path) duplicatePath? rfl (fun _ _ => rfl) xs

/-- The first repeatable group path declared again later. -/
def duplicateRepeatableGroupPath? : List RepeatableGroupDecl → Option GroupPath
  | [] => none
  | group :: rest =>
      if rest.any (fun candidate => candidate.path == group.path) then
        some group.path
      else
        duplicateRepeatableGroupPath? rest

/-- `duplicateRepeatableGroupPath?`, its later occurrences counted in a slot table. -/
def duplicateRepeatableGroupPathFast? : List RepeatableGroupDecl → Option GroupPath := firstRepeatedFast? (fun group => (hash group.path).toNat) (·.path)

@[csimp] theorem duplicateRepeatableGroupPath?_eq_fast : @duplicateRepeatableGroupPath? = @duplicateRepeatableGroupPathFast? := by
  funext xs
  rw [duplicateRepeatableGroupPathFast?, firstRepeatedFast?_eq _ _ (fun _ _ same => by simp only [same])]
  exact firstRepeated_eq (·.path) duplicateRepeatableGroupPath? rfl (fun _ _ => rfl) xs

/-- The first repeatable level declared again later. -/
def duplicateRepeatableLevel? : List RepeatableGroupDecl → Option RepeatableLevel
  | [] => none
  | group :: rest =>
      if rest.any (fun candidate => candidate.level == group.level) then
        some group.level
      else
        duplicateRepeatableLevel? rest

/-- `duplicateRepeatableLevel?`, its later occurrences counted in a slot table. -/
def duplicateRepeatableLevelFast? : List RepeatableGroupDecl → Option RepeatableLevel := firstRepeatedFast? (·.level) (·.level)

@[csimp] theorem duplicateRepeatableLevel?_eq_fast : @duplicateRepeatableLevel? = @duplicateRepeatableLevelFast? := by
  funext xs
  rw [duplicateRepeatableLevelFast?, firstRepeatedFast?_eq _ _ (fun _ _ same => same)]
  exact firstRepeated_eq (·.level) duplicateRepeatableLevel? rfl (fun _ _ => rfl) xs

/-- The first group path `fieldPath` is a prefix of. -/
def prefixedGroupPath? (fieldPath : GroupPath) :
    List GroupPath → Option GroupPath
  | [] => none
  | groupPath :: rest =>
      if fieldPath.isPrefixOf groupPath then some groupPath
      else prefixedGroupPath? fieldPath rest

/-- The first field whose path is a prefix of a group path, with that group path. -/
def entityHierarchyCollision? (groupPaths : List GroupPath) :
    List FlatFieldDecl → Option (GroupPath × GroupPath)
  | [] => none
  | declaration :: rest =>
      match prefixedGroupPath? declaration.path groupPaths with
      | some groupPath => some (declaration.path, groupPath)
      | none => entityHierarchyCollision? groupPaths rest

/-- `entityHierarchyCollision?`, each field's path read from one prefix table of the group paths. -/
def entityHierarchyCollisionFast? (groupPaths : List GroupPath) (fields : List FlatFieldDecl) :
    Option (GroupPath × GroupPath) :=
  let table := prefixTable groupPaths
  let slots := prefixSlots groupPaths
  fields.findSome? fun declaration => (firstPrefixedIn table slots declaration.path).map (declaration.path, ·)

private theorem prefixedGroupPath?_eq (fieldPath : GroupPath) :
    ∀ groupPaths, prefixedGroupPath? fieldPath groupPaths = groupPaths.find? (GroupPath.isPrefixOf fieldPath ·)
  | [] => rfl
  | groupPath :: rest => by
      rw [prefixedGroupPath?, List.find?_cons, prefixedGroupPath?_eq fieldPath rest]
      cases GroupPath.isPrefixOf fieldPath groupPath <;> rfl

@[csimp] theorem entityHierarchyCollision?_eq_fast :
    @entityHierarchyCollision? = @entityHierarchyCollisionFast? := by
  funext groupPaths fields
  unfold entityHierarchyCollisionFast?
  dsimp only
  induction fields with
  | nil => rfl
  | cons declaration rest ih =>
      rw [entityHierarchyCollision?, List.findSome?_cons, firstPrefixedIn_eq, ← prefixedGroupPath?_eq, ← ih]
      cases prefixedGroupPath? declaration.path groupPaths <;> rfl

/-- `FieldId.firstDuplicate?` counted in each id's slot. -/
def FieldId.firstDuplicateFast? (fields : List FieldId) : Option FieldId := firstRepeatedFast? id id fields

@[csimp] theorem FieldId.firstDuplicate?_eq_fast : @FieldId.firstDuplicate? = @FieldId.firstDuplicateFast? := by
  funext fields
  rw [firstDuplicateFast?, firstRepeatedFast?_eq id id (fun _ _ same => same),
    firstRepeated_eq id FieldId.firstDuplicate? rfl (fun field rest => by
      rw [FieldId.firstDuplicate?, List.contains_eq_any_beq]
      congr 2; apply congrArg; funext candidate; rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact eq_comm)]

end A12Kernel
