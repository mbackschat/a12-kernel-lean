module

public import A12Kernel.Elaboration.CheckedDocument
public import A12Kernel.Semantics.RuleIterationDomain

@[expose] public section

namespace A12Kernel


namespace CheckedDocument

/-- Occupancy is coordinate-based across the document, not local to the rule's group
(`FullValidationOccupancy.occupiedOf`), read from the occupancy the document carries when full validation
computed it. -/
def validationOccupiedCoordinates (checked : CheckedDocument model) : List (List Nat) :=
  match checked.occupancy? with
  | some occupancy => occupancy.get.val.occupied
  | none => FullValidationOccupancy.occupiedOf model checked.source.instantiatedRows checked.checkedCells

theorem validationOccupiedCoordinates_eq (checked : CheckedDocument model) :
    checked.validationOccupiedCoordinates =
      FullValidationOccupancy.occupiedOf model checked.source.instantiatedRows checked.checkedCells := by
  unfold validationOccupiedCoordinates
  split
  · next occupancy _ => rw [occupancy.get.property, FullValidationOccupancy.of_occupied]
  · rfl

/-- Root-content dispatch includes explicit repeated rows and admitted stored fields
(`FullValidationOccupancy.dispatchedOf`), read from the occupancy the document carries when full
validation computed it. -/
def validationDispatchedRoots (checked : CheckedDocument model)
    (root : GroupPath) : List Nat :=
  match checked.occupancy? with
  | some occupancy => match occupancy.get.val.dispatched.lookup root with
    | some found => found
    | none =>
        FullValidationOccupancy.dispatchedOf model checked.source.instantiatedRows checked.checkedCells root
  | none => FullValidationOccupancy.dispatchedOf model checked.source.instantiatedRows checked.checkedCells root

theorem validationDispatchedRoots_eq (checked : CheckedDocument model) (root : GroupPath) :
    checked.validationDispatchedRoots root =
      FullValidationOccupancy.dispatchedOf model checked.source.instantiatedRows checked.checkedCells root := by
  unfold validationDispatchedRoots
  split
  · next occupancy _ =>
      split
      · next found lookup =>
          rw [occupancy.get.property] at lookup
          exact FullValidationOccupancy.of_dispatched_lookup lookup
      · rfl
  · rfl

/-- Full ordinary rule iteration uses model-declared bounds and the root dispatcher,
then projects the shared coordinate domain back onto named repeatable levels.
Physical encounter order followed by implicit coordinates preserves the native API's
existing deterministic order; the captures establish membership, not message order.
Staged native models without capacities retain their earlier physical-domain account;
the DM boundary always supplies capacities. A partial call walks the same domain `ungated`, since it
overrides the content gate (spec/10 §5).

An `ungated` rule, one evaluated without admitted content, bypasses the root dispatcher, as the Kernel's
global rule bucket does ([KF507](../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf507)), and walks its declared
space with the root's axis as any other. Under a nonrepeatable root that holds none, a negative, a small-side
count or a second root's read over a keyed level fires at its declared rows
([checkpoint](../../docs/sources/model-structure-and-declaration-probes.md#src-blank-root-dispatch-k06)); under
a repeatable root, where every negative measured is refused statically, `[N] < 5 And [/Q/O] > 5` fires at every
declared slot of a root of two or three and at the first and occupied slots of a root of seven, a missing
instance reading empty
([checkpoint](../../docs/sources/model-structure-and-declaration-probes.md#src-root-iteration-dispatch)). -/
def fullValidationRowEnvironments (checked : CheckedDocument model)
    (scope : List RepeatableLevel) (ungated : Bool := false) :
    Except ActualRowEnvironmentError (List Env) :=
  model.fullValidationRowEnvironmentsWith checked.source.instantiatedRows checked.validationOccupiedCoordinates
    checked.validationDispatchedRoots scope ungated

/-- `fullValidationRowEnvironments` read from the level domains the document's occupancy holds, computed once
per document, level and gating; per rule or read, the domain cost the document's rows and occupancy (scaling
guard, 2026-11-16). -/
def fullValidationRowEnvironmentsCached (checked : CheckedDocument model)
    (scope : List RepeatableLevel) (ungated : Bool := false) :
    Except ActualRowEnvironmentError (List Env) :=
  let computed := fun _ : Unit => model.fullValidationRowEnvironmentsWith checked.source.instantiatedRows
    checked.validationOccupiedCoordinates checked.validationDispatchedRoots scope ungated
  match checked.occupancy? with
  | some occupancy => match occupancy.get.val.levelRows? scope ungated with
    | some found => found
    | none => computed ()
  | none => computed ()

@[csimp] theorem fullValidationRowEnvironments_eq_cached :
    @fullValidationRowEnvironments = @fullValidationRowEnvironmentsCached := by
  funext model checked scope ungated
  unfold fullValidationRowEnvironmentsCached
  split
  · next occupancy _ =>
      split
      · next found lookup =>
          rw [occupancy.get.property] at lookup
          rw [FullValidationOccupancy.of_levelRows? lookup, fullValidationRowEnvironments,
            validationOccupiedCoordinates_eq]
          congr 1
          funext root
          rw [validationDispatchedRoots_eq]
      · rfl
  · rfl

/-- The ungated domain a full-validation read of a repeatable cell admits. -/
def fullValidationRows (checked : CheckedDocument model) (scope : List RepeatableLevel) :
    Except ActualRowEnvironmentError (List Env) :=
  checked.fullValidationRowEnvironments scope true

/-- Whether the ungated domain of `scope` holds `environment`. -/
def fullValidationRowsContain (checked : CheckedDocument model) (scope : List RepeatableLevel)
    (environment : Env) : Except ActualRowEnvironmentError Bool :=
  (checked.fullValidationRows scope).map (·.contains environment)

/-- `fullValidationRowsContain` testing the occupancy's set of the level's rows: a read tested its row
against the level's whole list, which made a rule reading a cell per row grow with the rows squared
(scaling guard `selected`, 2026-11-16). -/
def fullValidationRowsContainCached (checked : CheckedDocument model) (scope : List RepeatableLevel)
    (environment : Env) : Except ActualRowEnvironmentError Bool :=
  match checked.occupancy? with
  | some occupancy => match occupancy.get.val.levelContains? scope environment with
    | some found => found
    | none => (checked.fullValidationRows scope).map (·.contains environment)
  | none => (checked.fullValidationRows scope).map (·.contains environment)

@[csimp] theorem fullValidationRowsContain_eq_cached :
    @fullValidationRowsContain = @fullValidationRowsContainCached := by
  funext model checked scope environment
  unfold fullValidationRowsContain fullValidationRowsContainCached
  split
  · next occupancy same =>
      split
      · next found lookup =>
          rw [FullValidationOccupancy.levelContains?_eq, Option.map_eq_some_iff] at lookup
          obtain ⟨rows, held, rfl⟩ := lookup
          rw [fullValidationRows, fullValidationRowEnvironments_eq_cached, fullValidationRowEnvironmentsCached,
            same]
          simp only [held]
      · rfl
  · rfl

/-- The nested coordinates a parallel rule visits below its joined group at depth `joinedDepth`, inside
the joined row whose group coordinates are `stem`, for an error field in `errorGroup`. They follow the
ordinary capacity rule with the joined level counted once, and occupancy is document-wide with the
joined coordinate merged, so a nested row of another joined row, or of another group at the same
coordinate, counts; an unmatched joined side visits the same rows
([KF603](../../../a12-rulekit/docs/KERNEL-FINDINGS.md#kf603);
[checkpoint](../../docs/sources/key-join-and-parallel-probes.md#src-nested-join-capacity)).
Each result is the coordinate suffix below the joined depth. `none` when a level declares no capacity. -/
def joinedInnerCoordinates (checked : CheckedDocument model) (errorGroup : GroupPath)
    (joinedDepth : Nat) (stem : List Nat) : Option (List (List Nat)) := do
  let bounds ← (List.range errorGroup.length).mapM fun depth =>
    match model.repeatableGroupAtPath? (errorGroup.take (depth + 1)) with
    | none => some 1
    | some group => group.repeatability
  let merged := fun (path : List Nat) => path.set joinedDepth 1
  let occupied := checked.validationOccupiedCoordinates.map merged
  let suffixes := RuleIterationDomain.descend (RuleIterationDomain.optimized (bounds.set joinedDepth 1))
    occupied ((merged stem).take (joinedDepth + 1)) (bounds.drop (joinedDepth + 1))
  pure (suffixes.map (·.drop (joinedDepth + 1)))

/-- Ordinary physical reads retain every check. Only a missing physical row which the
full-validation domain actually supplies can be read as an absent declared slot. The domain is the
ungated one: a slot under a blank root is reached only by an ungated rule, since the dispatcher keeps
every other rule off that root. -/
def fullValidationRead (checked : CheckedDocument model) (address : CellAddr) :
    Except CheckedDocumentError CheckedCell :=
  match checked.read address with
  | .error (.missingRow row) =>
      let admitted := do
        let declaration ← (model.lookupUniqueId address.field).toOption
        (checked.fullValidationRowsContain declaration.repeatableScope
          (declaration.repeatableScope.zip address.path)).toOption
      if admitted == some true then checked.readDeclared address else .error (.missingRow row)
  | result => result

/-- The uniqueness relation always uses occupied prefixes and depth-wide document bounds,
even when its enclosing rule uses a small dense space. `RuntimeController`'s duplicate
iterator and the nested 2×2/2×3 RNU grid (2026-10-04) settle this distinction. -/
def repetitionKeyRowEnvironments (checked : CheckedDocument model)
    (scope : List RepeatableLevel) (bound : Env) :
    Except ActualRowEnvironmentError (List Env) := do
  let deepest ← match scope.reverse with
    | [] => throw .missingScope
    | level :: _ => pure level
  let group ← match model.repeatableGroupAtLevel? deepest with
    | none => throw (.unknownLevel deepest)
    | some group => pure group
  let expected := model.repeatableScopeForGroupPath group.path
  if scope != expected then throw (.incoherentScope scope expected)
  let firstOpen := scope[bound.length]?
  let firstDepth := firstOpen.bind (model.repeatableGroupAtLevel? ·) |>.map (·.path.length - 1)
  let depth := firstDepth.getD group.path.length
  let stem := model.groupCoordinates (group.path.take depth) bound
  let occupied := checked.validationOccupiedCoordinates
  let bounds := (List.range (group.path.length - depth)).map fun offset =>
    let index := depth + offset
    if model.isRepeatableGroupPath (group.path.take (index + 1)) then
      occupied.foldl (fun upper path => max upper (path[index]?.getD 1)) 1
    else 1
  let environments := (RuleIterationDomain.descend true occupied stem bounds).map fun path =>
    scope.map fun level =>
      let index := (model.repeatableGroupAtLevel? level).map (·.path.length - 1) |>.getD 0
      (level, path[index]?.getD 1)
  let physical ← checked.actualRowEnvironments scope
  let inDomain := SlotSet.of environments
  let inPhysical := SlotSet.of physical
  pure (physical.filter inDomain.contains ++ environments.filter (!inPhysical.contains ·))

/-- `repetitionKeyRowEnvironments` with each axis's depth-wide bound given by `highest` and occupancy as a
test for an occupied prefix, so a caller can read both from the document's occupancy. -/
def repetitionKeyRowEnvironmentsWith (checked : CheckedDocument model) (highest : Nat → Nat)
    (occupiedPrefix : List Nat → Bool) (scope : List RepeatableLevel) (bound : Env) :
    Except ActualRowEnvironmentError (List Env) := do
  let deepest ← match scope.reverse with
    | [] => throw .missingScope
    | level :: _ => pure level
  let group ← match model.repeatableGroupAtLevel? deepest with
    | none => throw (.unknownLevel deepest)
    | some group => pure group
  let expected := model.repeatableScopeForGroupPath group.path
  if scope != expected then throw (.incoherentScope scope expected)
  let firstOpen := scope[bound.length]?
  let firstDepth := firstOpen.bind (model.repeatableGroupAtLevel? ·) |>.map (·.path.length - 1)
  let depth := firstDepth.getD group.path.length
  let stem := model.groupCoordinates (group.path.take depth) bound
  let bounds := (List.range (group.path.length - depth)).map fun offset =>
    let index := depth + offset
    if model.isRepeatableGroupPath (group.path.take (index + 1)) then highest index else 1
  let environments := (RuleIterationDomain.descendWith true occupiedPrefix stem bounds).map fun path =>
    scope.map fun level =>
      let index := (model.repeatableGroupAtLevel? level).map (·.path.length - 1) |>.getD 0
      (level, path[index]?.getD 1)
  let physical ← checked.actualRowEnvironments scope
  let inDomain := SlotSet.of environments
  let inPhysical := SlotSet.of physical
  pure (physical.filter inDomain.contains ++ environments.filter (!inPhysical.contains ·))

theorem repetitionKeyRowEnvironments_eq_with (checked : CheckedDocument model) (scope : List RepeatableLevel)
    (bound : Env) :
    checked.repetitionKeyRowEnvironments scope bound =
      checked.repetitionKeyRowEnvironmentsWith (FullValidationOccupancy.highestOf checked.validationOccupiedCoordinates)
        (fun path => checked.validationOccupiedCoordinates.any (path.isPrefixOf ·)) scope bound := by
  simp only [repetitionKeyRowEnvironments, repetitionKeyRowEnvironmentsWith, RuleIterationDomain.descend_eq_with,
    FullValidationOccupancy.highestOf]

/-- `repetitionKeyRowEnvironments` reading the bounds and occupied prefixes from the occupancy the document
carries: per rule, the relation folded and searched every occupied coordinate of the document (scaling guard,
a uniqueness rule per block validated in 4.47 to 26.0G instructions at 512 to 2048 blocks, then 3.85 to 15.42G, 2026-11-28). -/
def repetitionKeyRowEnvironmentsFast (checked : CheckedDocument model) (scope : List RepeatableLevel)
    (bound : Env) : Except ActualRowEnvironmentError (List Env) :=
  match checked.occupancy? with
  | some occupancy =>
      checked.repetitionKeyRowEnvironmentsWith occupancy.get.val.highestAt
        (FullValidationOccupancy.prefixIn occupancy.get.val.prefixes occupancy.get.val.prefixSlots) scope bound
  | none =>
      checked.repetitionKeyRowEnvironmentsWith (FullValidationOccupancy.highestOf checked.validationOccupiedCoordinates)
        (fun path => checked.validationOccupiedCoordinates.any (path.isPrefixOf ·)) scope bound

@[csimp] theorem repetitionKeyRowEnvironments_eq_fast :
    @repetitionKeyRowEnvironments = @repetitionKeyRowEnvironmentsFast := by
  funext model checked scope bound
  rw [repetitionKeyRowEnvironments_eq_with]
  unfold repetitionKeyRowEnvironmentsFast
  split
  · next occupancy _ =>
      congr 1
      · funext index
        rw [occupancy.get.property, FullValidationOccupancy.of_highestAt, validationOccupiedCoordinates_eq]
      · funext path
        rw [occupancy.get.property, FullValidationOccupancy.of_prefixIn, validationOccupiedCoordinates_eq]
  · rfl

end CheckedDocument
end A12Kernel
