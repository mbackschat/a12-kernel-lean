module

public import A12Kernel.Semantics.MessageIndex
public import A12Kernel.FieldBuckets

@[expose] public section

namespace A12Kernel

/-- JVM names are compared and hashed as UTF-16 units, including surrogate pairs. -/
def messageNameUnits (name : String) : List Nat :=
  name.toList.flatMap fun character =>
    let code := character.toNat
    if code < 65536 then [code]
    else [55296 + (code - 65536) / 1024, 56320 + (code - 65536) % 1024]

private def polynomial31 (words : List UInt32) : UInt32 :=
  words.foldl (fun total word => total * 31 + word) 0

/-- Hash the ordinary non-USB identifier profile. Coordinates include fixed groups and the field's own unit coordinate. The weighted-word encoding is independently derived from the identifier contract at the [whole-cache checkpoint](../../docs/sources/message-and-pointer-probes.md#src-message-cache-population-order). -/
@[no_expose] def messageIdentifierHash (name : String) (coordinates : List Nat) : UInt32 :=
  let coordinateWords := coordinates.map fun coordinate =>
    let word := UInt64.ofNat coordinate
    (word ^^^ (word >>> 32)).toUInt32
  polynomial31 [1, polynomial31 (1 :: coordinateWords),
    polynomial31 ((messageNameUnits name).map UInt32.ofNat), 1]

/-- Bucket coordinate for the observed Java 21 profile; this is not a portable Map-interface guarantee. -/
def messageCacheBucket (capacity : Nat) (hash : UInt32) : Nat :=
  (hash ^^^ (hash >>> 16)).toNat % capacity

/-- Load-only capacity after distinct insertions. The pre-insertion threshold check admits one entry beyond three quarters before the next insertion grows the table. -/
def messageCacheLoadCapacity (population : Nat) : Nat :=
  let rec grow : Nat → Nat → Nat
    | 0, capacity => capacity
    | fuel + 1, capacity =>
        if population ≤ capacity * 3 / 4 + 1 || capacity ≥ 1073741824 then capacity
        else grow fuel (capacity * 2)
  grow population 16

/-- Every admitted field or group contributes a hash; only index fields contribute an association. The producer must supply distinct identifiers from one validation-call population. -/
structure MessageCachePopulationEntry where
  hash : UInt32
  association : Option MessageIndexInsertion := none
  deriving Repr, DecidableEq

inductive MessageCacheOrderError where
  | unresolvedCapacity
  | unresolvedBucket (group : RepeatableLevel) (parentPath : List Nat) (key : SemanticIndexKey)
  deriving Repr, DecidableEq

/-- The caller's established relative insertion order within one indexed group and parent. -/
inductive MessageCacheRowOrder where
  | unknown
  | ascendingPhysical
  deriving Repr, DecidableEq

/-- How many of `population`'s hashes share `hash`'s bucket at `capacity`. -/
def bucketOccupancy (population : List MessageCachePopulationEntry)
    (capacity : Nat) (hash : UInt32) : Nat :=
  (population.filter fun entry =>
    messageCacheBucket capacity entry.hash == messageCacheBucket capacity hash).length

/-- The fullest bucket at `capacity`, counted at each entry's own bucket. -/
def peakOccupancy (population : List MessageCachePopulationEntry) (capacity : Nat) : Nat :=
  population.foldl (fun peak entry => max peak (bucketOccupancy population capacity entry.hash)) 0

/-- The capacity envelope of a population of `size` entries whose fullest bucket at a capacity is `peak`. -/
def messageCacheCapacitiesOf (size : Nat) (peak : Nat → Nat) : List Nat :=
  let load := messageCacheLoadCapacity size
  if load ≥ 64 || peak 16 < 8 then [load]
  else
    let peak32 := peak 32
    if size ≤ 8 || peak32 < 8 then [32]
    else if peak32 ≥ 9 then [64]
    else [32, 64]

/-- Capacity possibilities for the observed compute-if-absent profile. Eight colliding insertions force the first growth; nine in one 32-bucket bin force the second. With exactly eight in that bin, insertion timing may distinguish 32 from 64. This envelope never assumes an order among unrelated fields. -/
@[no_expose] def messageCacheCapacities (population : List MessageCachePopulationEntry) : List Nat :=
  messageCacheCapacitiesOf population.length (peakOccupancy population)

private def sameAssociation (left right : MessageIndexInsertion) : Bool :=
  left.group == right.group && left.parentPath == right.parentPath && left.key == right.key

/-- A population's associations with their hashes, in population order. -/
def messageCacheIndexed (population : List MessageCachePopulationEntry) :
    List (UInt32 × MessageIndexInsertion) :=
  population.filterMap fun entry => entry.association.map (entry.hash, ·)

/-- The cache at `capacity` over `indexed`, whose hashes occupy the 64 buckets as `occupancy64` counts. -/
private def cacheAtCapacityOf (occupancy64 : UInt32 → Nat) (indexed : List (UInt32 × MessageIndexInsertion))
    (capacity : Nat) (rowOrder : MessageCacheRowOrder) :
    Except MessageCacheOrderError MessageIndexCache := do
  let mut chosen : List MessageIndexInsertion := []
  for (_, association) in indexed do
    if chosen.any (sameAssociation association) then continue
    let matching := indexed.filter fun (_, other) => sameAssociation association other
    let highest := matching.foldl (fun bucket candidate =>
      max bucket (messageCacheBucket capacity candidate.1)) 0
    match matching.filter (fun candidate => messageCacheBucket capacity candidate.1 == highest) with
    | [] => throw (.unresolvedBucket association.group association.parentPath association.key)
    | (hash, first) :: rest =>
        let neverTree := capacity < 64 || occupancy64 hash < 8
        if !rest.isEmpty && !(rowOrder == .ascendingPhysical && neverTree) then
          throw (.unresolvedBucket association.group association.parentPath association.key)
        -- The host prepends list entries and preserves their relative order through resize; ascending physical insertion therefore leaves the earliest row last ([whole-cache checkpoint](../../docs/sources/message-and-pointer-probes.md#src-message-cache-population-order)).
        let winner := rest.foldl (fun selected candidate =>
          if candidate.2.row < selected.row then candidate.2 else selected) first
        chosen := chosen ++ [winner]
  return { insertions := chosen }

/-- `deriveMessageIndexCache` over what it reads of a population: its capacity envelope, its occupancy of
the 64 buckets, and its associations. -/
@[no_expose] def deriveMessageIndexCacheOf (capacities : Unit → List Nat) (occupancy64 : UInt32 → Nat)
    (indexed : List (UInt32 × MessageIndexInsertion)) (rowOrder : MessageCacheRowOrder) :
    Except MessageCacheOrderError MessageIndexCache := do
  let unique := indexed.all fun (_, association) =>
    (indexed.filter fun (_, other) => sameAssociation association other).length == 1
  if unique then return { insertions := indexed.map Prod.snd }
  match capacities () with
  | [] => throw .unresolvedCapacity
  | [capacity] => cacheAtCapacityOf occupancy64 indexed capacity rowOrder
  | capacity :: rest =>
      match cacheAtCapacityOf occupancy64 indexed capacity rowOrder with
      | .error _ => throw .unresolvedCapacity
      | .ok candidate =>
          if rest.all (fun other =>
              decide ((cacheAtCapacityOf occupancy64 indexed other rowOrder).toOption = some candidate)) then
            pure candidate
          else throw .unresolvedCapacity

/-- Derive only associations that agree across the capacity envelope. A unique highest-bucket candidate needs no row-order premise. A tied list bin can use established physical insertion order only when its entire history excludes treeification; other ties require host context. -/
@[no_expose] def deriveMessageIndexCache (population : List MessageCachePopulationEntry)
    (rowOrder : MessageCacheRowOrder := .unknown) :
    Except MessageCacheOrderError MessageIndexCache :=
  deriveMessageIndexCacheOf (fun _ => messageCacheCapacities population) (bucketOccupancy population 64)
    (messageCacheIndexed population) rowOrder

/-- Retain every hash contribution while restricting association work to one lookup namespace. Removing unrelated entries instead would change table capacity and collision history (spec/08 §4.3). -/
def messageCacheQueryPopulation (population : List MessageCachePopulationEntry)
    (group : RepeatableLevel) (parentPath : List Nat) (key : SemanticIndexKey) :
    List MessageCachePopulationEntry :=
  population.map fun entry => { entry with association := entry.association.filter fun association =>
    association.group == group && association.parentPath == parentPath && association.key == key }

/-- An exact supplied cache or a population whose associations are resolved on demand. Host uncertainty belongs to the queried namespace; later default updates remain separate from the hash population (spec/08 §4.3). -/
inductive MessageIndexContext where
  | known (cache : MessageIndexCache)
  | derived (population : List MessageCachePopulationEntry) (rowOrder : MessageCacheRowOrder)
      (defaults : List MessageIndexInsertion)
  deriving Repr, DecidableEq

/-- Resolve only the requested association, preserving unknown for absent queries and explicit failure for an unsettled host-dependent winner. A later matching default supersedes the earlier population. -/
def MessageIndexContext.lookup (context : MessageIndexContext) (group : RepeatableLevel)
    (parentPath : List Nat) (key : Option SemanticIndexKey) :
    Except MessageCacheOrderError MessageRepetitionCoordinate := do
  match context with
  | .known cache => pure (cache.lookup group parentPath key)
  | .derived population rowOrder defaults =>
      let some key := key | return .unknown
      if key == .text "" then return .unknown
      match ({ insertions := defaults } : MessageIndexCache).lookup group parentPath (some key) with
      | .concrete row => return .concrete row
      | _ =>
          let cache ← deriveMessageIndexCache
            (messageCacheQueryPopulation population group parentPath key) rowOrder
          pure (cache.lookup group parentPath (some key))

/-! ## Lookups prepared once per population

A derived context's lookup filtered the whole population per query and computed the capacity envelope by
counting every entry's bucket against every other, so a rule placing its error through an index key on
every row grew with the document's rows squared (scaling guard `selected`, 2026-11-16). What a query reads
of the population does not depend on the query: its size, its occupancy and its associations, which a
query only narrows to its own. `PreparedMessagePopulation` reads them once, and
`PreparedMessagePopulation.lookup_eq` proves its lookup the context's. -/

section Prepared

private theorem queryPopulation_bucketOccupancy (population : List MessageCachePopulationEntry)
    (group : RepeatableLevel) (parent : List Nat) (key : SemanticIndexKey) (capacity : Nat) (hash : UInt32) :
    bucketOccupancy (messageCacheQueryPopulation population group parent key) capacity hash =
      bucketOccupancy population capacity hash := by
  simp [bucketOccupancy, messageCacheQueryPopulation, List.filter_map, Function.comp_def]

private theorem queryPopulation_occupancy (population : List MessageCachePopulationEntry)
    (group : RepeatableLevel) (parent : List Nat) (key : SemanticIndexKey) (capacity : Nat) :
    bucketOccupancy (messageCacheQueryPopulation population group parent key) capacity =
      bucketOccupancy population capacity :=
  funext (queryPopulation_bucketOccupancy population group parent key capacity)

private theorem queryPopulation_capacities (population : List MessageCachePopulationEntry)
    (group : RepeatableLevel) (parent : List Nat) (key : SemanticIndexKey) :
    messageCacheCapacities (messageCacheQueryPopulation population group parent key) =
      messageCacheCapacities population := by
  unfold messageCacheCapacities
  congr 1
  · simp [messageCacheQueryPopulation]
  · funext capacity
    unfold peakOccupancy
    simp only [queryPopulation_bucketOccupancy]
    simp [messageCacheQueryPopulation, List.foldl_map]

private theorem queryPopulation_indexed (population : List MessageCachePopulationEntry)
    (group : RepeatableLevel) (parent : List Nat) (key : SemanticIndexKey) :
    messageCacheIndexed (messageCacheQueryPopulation population group parent key) =
      (messageCacheIndexed population).filter fun entry =>
        entry.2.group == group && entry.2.parentPath == parent && entry.2.key == key := by
  simp only [messageCacheIndexed, messageCacheQueryPopulation, List.filterMap_map, List.filter_filterMap]
  congr 1
  funext entry
  rcases entry with ⟨hash, _ | association⟩
  · rfl
  · simp only [Function.comp_apply, Option.map_some, Option.filter_some]
    split <;> simp_all

/-- The number of `population`'s hashes in each bucket at `capacity`. -/
def messageCacheBucketCounts (population : List MessageCachePopulationEntry) (capacity : Nat) : Array Nat :=
  (slotted capacity (fun entry => messageCacheBucket capacity entry.hash) population).map (·.length)

private theorem bucketCounts_getD (population : List MessageCachePopulationEntry) {capacity : Nat}
    (positive : 0 < capacity) (hash : UInt32) :
    (messageCacheBucketCounts population capacity).getD (messageCacheBucket capacity hash) 0 =
      bucketOccupancy population capacity hash := by
  have own : ∀ value : UInt32, messageCacheBucket capacity value % capacity = messageCacheBucket capacity value :=
    fun value => by simp [messageCacheBucket]
  have slot := getD_slotted (fun entry : MessageCachePopulationEntry => messageCacheBucket capacity entry.hash)
    (messageCacheBucket capacity hash) positive population
  rw [own] at slot
  simp only [own] at slot
  unfold messageCacheBucketCounts bucketOccupancy
  rw [← slot]
  simp only [Array.getD, Array.size_map]
  split <;> simp_all

/-- The fullest bucket at `capacity`, read from its counts. -/
def peakFrom (counts : Array Nat) (capacity : Nat) (population : List MessageCachePopulationEntry) : Nat :=
  population.foldl (fun peak entry => max peak (counts.getD (messageCacheBucket capacity entry.hash) 0)) 0

private theorem peakFrom_eq (population : List MessageCachePopulationEntry) {capacity : Nat}
    (positive : 0 < capacity) :
    peakFrom (messageCacheBucketCounts population capacity) capacity population =
      peakOccupancy population capacity := by
  unfold peakFrom peakOccupancy
  simp only [bucketCounts_getD population positive]

/-- `messageCacheCapacities` reading its peaks from bucket counts. -/
def messageCacheCapacitiesFast (population : List MessageCachePopulationEntry) : List Nat :=
  messageCacheCapacitiesOf population.length fun capacity =>
    if capacity = 16 then peakFrom (messageCacheBucketCounts population 16) 16 population
    else if capacity = 32 then peakFrom (messageCacheBucketCounts population 32) 32 population
    else peakOccupancy population capacity

theorem messageCacheCapacitiesFast_eq (population : List MessageCachePopulationEntry) :
    messageCacheCapacitiesFast population = messageCacheCapacities population := by
  unfold messageCacheCapacitiesFast messageCacheCapacities
  congr 1
  funext capacity
  split
  · next same => subst same; exact peakFrom_eq population (by decide)
  · split
    · next same => subst same; exact peakFrom_eq population (by decide)
    · rfl

/-- The slot key of an association's level, parent and key. The key is part of it: filed by level and parent
alone, N keyed siblings under one parent shared a slot, so each lookup scanned all N and a document's
lookups cost N² (found by reading the code, /simplify of 2026-11-17). -/
def messageAssociationSlot (group : RepeatableLevel) (parent : List Nat) (key : SemanticIndexKey) : Nat :=
  (hash (group, parent, key.slotKey)).toNat

/-- A derived context's population, its row order and its defaults, with what every lookup reads of them:
the capacity envelope, the occupancy of the 64 buckets, and the associations and defaults filed by level
and parent. -/
structure PreparedMessagePopulation where
  population : List MessageCachePopulationEntry
  rowOrder : MessageCacheRowOrder
  defaults : List MessageIndexInsertion
  capacities : Thunk (List Nat)
  capacities_eq : capacities.get = messageCacheCapacities population
  counts64 : Array Nat
  counts64_eq : counts64 = messageCacheBucketCounts population 64
  slots : Nat
  slots_pos : 0 < slots
  associations : Array (List (UInt32 × MessageIndexInsertion))
  associations_eq : associations =
    slotted slots (fun entry => messageAssociationSlot entry.2.group entry.2.parentPath entry.2.key)
      (messageCacheIndexed population)
  defaultsAt : Array (List MessageIndexInsertion)
  defaultsAt_eq : defaultsAt =
    slotted slots (fun entry => messageAssociationSlot entry.group entry.parentPath entry.key) defaults

def PreparedMessagePopulation.of (population : List MessageCachePopulationEntry) (rowOrder : MessageCacheRowOrder)
    (defaults : List MessageIndexInsertion) : PreparedMessagePopulation :=
  let slots := population.length + defaults.length + 1
  { population, rowOrder, defaults
    capacities := Thunk.mk fun _ => messageCacheCapacitiesFast population
    capacities_eq := messageCacheCapacitiesFast_eq population
    counts64 := messageCacheBucketCounts population 64, counts64_eq := rfl
    slots, slots_pos := Nat.succ_pos _
    associations := slotted slots (fun entry => messageAssociationSlot entry.2.group entry.2.parentPath entry.2.key)
      (messageCacheIndexed population)
    associations_eq := rfl
    defaultsAt := slotted slots (fun entry => messageAssociationSlot entry.group entry.parentPath entry.key) defaults
    defaultsAt_eq := rfl }

/-- `MessageIndexContext.lookup` of the derived context, reading the prepared tables. -/
def PreparedMessagePopulation.lookup (prepared : PreparedMessagePopulation) (group : RepeatableLevel)
    (parentPath : List Nat) (key : Option SemanticIndexKey) :
    Except MessageCacheOrderError MessageRepetitionCoordinate := do
  let some key := key | return .unknown
  if key == .text "" then return .unknown
  let slot := messageAssociationSlot group parentPath key % prepared.slots
  let named (association : MessageIndexInsertion) :=
    association.group == group && association.parentPath == parentPath && association.key == key
  match ({ insertions := (prepared.defaultsAt.getD slot []).filter named } : MessageIndexCache).lookup
      group parentPath (some key) with
  | .concrete row => return .concrete row
  | _ =>
      let cache ← deriveMessageIndexCacheOf (fun _ => prepared.capacities.get)
        (fun hash => prepared.counts64.getD (messageCacheBucket 64 hash) 0)
        ((prepared.associations.getD slot []).filter (named ·.2)) prepared.rowOrder
      pure (cache.lookup group parentPath (some key))

private theorem cacheLookup_filter (insertions : List MessageIndexInsertion) (group : RepeatableLevel)
    (parentPath : List Nat) (key : SemanticIndexKey) :
    ({ insertions := insertions.filter fun association =>
        association.group == group && association.parentPath == parentPath && association.key == key } :
        MessageIndexCache).lookup group parentPath (some key) =
      ({ insertions } : MessageIndexCache).lookup group parentPath (some key) := by
  simp only [MessageIndexCache.lookup]
  split
  · rfl
  · generalize MessageRepetitionCoordinate.unknown = start
    induction insertions generalizing start with
    | nil => rfl
    | cons insertion rest ih =>
        rw [List.filter_cons]
        by_cases same : insertion.group = group ∧ insertion.parentPath = parentPath ∧ insertion.key = key
        · have named : (insertion.group == group && insertion.parentPath == parentPath &&
              insertion.key == key) = true := by
            rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq]
            exact ⟨⟨same.1, same.2.1⟩, same.2.2⟩
          simp only [named, ↓reduceIte, List.foldl_cons]
          exact ih _
        · have named : (insertion.group == group && insertion.parentPath == parentPath &&
              insertion.key == key) = false := by
            rw [Bool.eq_false_iff]
            intro holds
            simp only [Bool.and_eq_true, beq_iff_eq] at holds
            exact same ⟨holds.1.1, holds.1.2, holds.2⟩
          simp only [named, Bool.false_eq_true, ↓reduceIte, List.foldl_cons, same]
          exact ih start

theorem PreparedMessagePopulation.lookup_eq (prepared : PreparedMessagePopulation) :
    prepared.lookup =
      (MessageIndexContext.derived prepared.population prepared.rowOrder prepared.defaults).lookup := by
  funext group parentPath key
  cases key with
  | none => rfl
  | some key =>
      have agrees (target : List Nat) : ∀ entry : MessageIndexInsertion,
          (entry.group == group && entry.parentPath == target && entry.key == key) = true →
            messageAssociationSlot entry.group entry.parentPath entry.key = messageAssociationSlot group target key := by
        intro entry same
        simp only [Bool.and_eq_true, beq_iff_eq] at same
        rw [same.1.1, same.1.2, same.2]
      have defaults := slotted_filter (fun entry : MessageIndexInsertion =>
          messageAssociationSlot entry.group entry.parentPath entry.key) _ _ prepared.slots_pos (agrees parentPath)
        prepared.defaults
      have associations := slotted_filter (fun entry : UInt32 × MessageIndexInsertion =>
          messageAssociationSlot entry.2.group entry.2.parentPath entry.2.key)
        (fun entry => entry.2.group == group && entry.2.parentPath == parentPath && entry.2.key == key)
        _ prepared.slots_pos (fun entry same => agrees parentPath entry.2 same) (messageCacheIndexed prepared.population)
      have occupancy : (fun hash => prepared.counts64.getD (messageCacheBucket 64 hash) 0) =
          bucketOccupancy prepared.population 64 := by
        funext hash
        rw [prepared.counts64_eq, bucketCounts_getD _ (by decide)]
      simp only [PreparedMessagePopulation.lookup, MessageIndexContext.lookup, deriveMessageIndexCache,
        ← prepared.defaultsAt_eq, ← prepared.associations_eq] at defaults associations ⊢
      rw [defaults, cacheLookup_filter, associations, occupancy, prepared.capacities_eq,
        queryPopulation_capacities, queryPopulation_occupancy, queryPopulation_indexed]

/-- A context whose derived population is prepared once for its lookups. -/
inductive PreparedMessageIndexContext where
  | known (cache : MessageIndexCache)
  | derived (prepared : PreparedMessagePopulation)

def PreparedMessageIndexContext.of : MessageIndexContext → PreparedMessageIndexContext
  | .known cache => .known cache
  | .derived population rowOrder defaults => .derived (.of population rowOrder defaults)

def PreparedMessageIndexContext.lookup : PreparedMessageIndexContext → RepeatableLevel → List Nat →
    Option SemanticIndexKey → Except MessageCacheOrderError MessageRepetitionCoordinate
  | .known cache => (MessageIndexContext.known cache).lookup
  | .derived prepared => prepared.lookup

theorem PreparedMessageIndexContext.lookup_of (context : MessageIndexContext) :
    (of context).lookup = context.lookup := by
  cases context with
  | known => rfl
  | derived population rowOrder defaults => exact PreparedMessagePopulation.lookup_eq _

end Prepared

end A12Kernel
