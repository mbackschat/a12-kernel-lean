module

public import A12Kernel.FieldBuckets

@[expose] public section

/-! # Mapping a list while sharing one costly value per key

A model-sized value that depends on a list element through a small key was built once per element, so a loop
over a model's rules cost rules × the model's size ([LF228](../docs/LEAN-FINDINGS.md)). `mapSharing` states the
map as if each element built its own; its compiled form runs the elements key by key, so each value is built
once and released before the next, rather than all of them being held until the list ends. -/

namespace A12Kernel

/-- `run` over `xs`, each element with the value its key shares. The elements run key by key, so `run` must not
rely on their order. -/
def mapSharing {κ α σ β : Type} [BEq κ] [LawfulBEq κ] (_slotKey : κ → Nat) (key : α → κ) (share : κ → σ) (run : σ → α → β)
    (xs : List α) : List β :=
  xs.map fun x => run (share (key x)) x

/-- `mapSharing` building each key's value once. Every result is filed under its element's position, which puts
the list back in order. -/
def mapSharingFast {κ α σ β : Type} [BEq κ] [LawfulBEq κ] (slotKey : κ → Nat) (key : α → κ) (share : κ → σ) (run : σ → α → β)
    (xs : List α) : List β :=
  let placed := xs.zipIdx
  let slots := xs.length + 1
  let bySlot := slotted slots (fun entry => slotKey (key entry.1)) placed
  let results := (eraseDupsSlotted slotKey (xs.map key)).flatMap fun wanted =>
    let shared := share wanted
    ((bySlot.getD (slotKey wanted % slots) []).filter (key ·.1 == wanted)).map fun entry =>
      (entry.2, run shared entry.1)
  let filed := FirstByKey.of id Prod.fst results
  placed.map fun entry => match filed.find? entry.2 with
    | some result => result.2
    | none => run (share (key entry.1)) entry.1

@[csimp] theorem mapSharing_eq_fast : @mapSharing = @mapSharingFast := by
  funext κ α σ β beq lawful slotKey key share run xs
  unfold mapSharing mapSharingFast
  dsimp only
  have plain : xs.map (fun x => run (share (key x)) x) =
      xs.zipIdx.map fun entry => run (share (key entry.1)) entry.1 := by
    conv => lhs; rw [← List.zipIdx_map_fst 0 xs]
    rw [List.map_map]; rfl
  rw [plain]
  apply List.map_congr_left
  intro entry member
  split
  · next result found =>
      rw [FirstByKey.find?_of] at found
      have same : result.1 = entry.2 := by simpa using List.find?_some found
      obtain ⟨wanted, _, inGroup⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some found)
      obtain ⟨other, otherMember, made⟩ := List.mem_map.mp inGroup
      obtain ⟨inSlot, keyed⟩ := List.mem_filter.mp otherMember
      have otherPlaced := List.mem_zipIdx_iff_getElem?.mp (mem_of_mem_slotted inSlot)
      have entryPlaced := List.mem_zipIdx_iff_getElem?.mp member
      subst made
      have sameIndex : other.2 = entry.2 := same
      rw [sameIndex, entryPlaced] at otherPlaced
      have sameElement : entry.1 = other.1 := Option.some.inj otherPlaced
      rw [sameElement, beq_iff_eq.mp keyed]
  · rfl

end A12Kernel
