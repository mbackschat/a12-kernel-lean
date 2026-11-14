module

public import A12Kernel.Semantics.ValueList

@[expose] public section

/-! # Reopened-star structural completeness

This capsule starts at the first starred repeatable level after path checking and scope
binding. It retains actual rows under their actual parent without materializing the
declared Cartesian product. Cell classification remains in `ResolvedValueListSide`;
this tree retains both declared-but-uninstantiated tails and empty leading branches.
-/

namespace A12Kernel

mutual
  /-- The repeatable levels reopened by one starred operand. A selected leaf represents
      one actual deepest row; its field cell remains in the separate resolved stream. -/
  inductive ReopenedStarDomain where
    | selectedLeaf
    | repeatable (repeatability : Option Nat) (rows : ReopenedStarRows)

  /-- Actual child rows under one actual parent, retaining their 1-based coordinates. -/
  inductive ReopenedStarRows where
    | nil
    | cons (coordinate : Nat) (child : ReopenedStarDomain) (rest : ReopenedStarRows)
end

namespace ReopenedStarRows

def length : ReopenedStarRows → Nat
  | .nil => 0
  | .cons _ _ rest => rest.length + 1

def containsCoordinate (coordinate : Nat) : ReopenedStarRows → Bool
  | .nil => false
  | .cons found _ rest => coordinate == found || rest.containsCoordinate coordinate

end ReopenedStarRows

mutual
  /-- Whether checked lowering supplied positive, sibling-unique coordinates throughout
      the reopened tree. Over-limit coordinates remain valid input to this boundary. -/
  def ReopenedStarDomain.wellFormed : ReopenedStarDomain → Bool
    | .selectedLeaf => true
    | .repeatable _ rows => rows.wellFormed

  def ReopenedStarRows.wellFormed : ReopenedStarRows → Bool
    | .nil => true
    | .cons coordinate child rest =>
        !(coordinate == 0) && !rest.containsCoordinate coordinate &&
          child.wellFormed && rest.wellFormed
end

mutual
  /-- Project operand completeness onto declared capacity: excluded parent rows cannot
      contribute missing descendants (spec/07, in-capacity operand expansion). -/
  def ReopenedStarDomain.inCapacity : ReopenedStarDomain → ReopenedStarDomain
    | .selectedLeaf => .selectedLeaf
    | .repeatable capacity rows => .repeatable capacity (rows.inCapacity capacity)

  def ReopenedStarRows.inCapacity (capacity : Option Nat) : ReopenedStarRows → ReopenedStarRows
    | .nil => .nil
    | .cons coordinate child rest =>
        if capacity.any (coordinate > ·) then rest.inCapacity capacity
        else .cons coordinate child.inCapacity (rest.inCapacity capacity)
end

mutual
  /-- Whether declared capacity below the first star remains structurally open. -/
  def ReopenedStarDomain.hasOpenTail : ReopenedStarDomain → Bool
    | .selectedLeaf => false
    | .repeatable none _ => true
    | .repeatable (some repeatability) rows =>
        rows.length < repeatability || rows.hasOpenTail

  /-- Whether any actual child row contains an open reopened descendant. -/
  def ReopenedStarRows.hasOpenTail : ReopenedStarRows → Bool
    | .nil => false
    | .cons _ child rest => child.hasOpenTail || rest.hasOpenTail
end

namespace ReopenedStarDomain

/-- Whether the walk begins with an absent coordinate before its first concrete leaf.
The first-filled combiner retains this prefix even when physical-leaf flattening erases it
(RuntimeController.combineFeldListe; nested first-filled prefix matrix, 2026-10-10).
Later empty branches cannot affect a value already selected from an earlier leaf. -/
def hasEmptyPrefix : ReopenedStarDomain → Bool
  | .selectedLeaf => false
  | .repeatable _ .nil => true
  | .repeatable _ (.cons coordinate child _) => coordinate > 1 || child.hasEmptyPrefix

/-- Bridge the hierarchical structural decision into the existing resolved operand
    boundary. Empty selected cells remain explicit cells and compose there. -/
def toResolvedSide (domain : ReopenedStarDomain)
    (cells : List (ValueListCell kind)) (hasHaving : Bool := false) :
    ResolvedValueListSide kind :=
  { cells
    hasUninstantiatedTail := domain.hasOpenTail
    hasHaving
    hasEmptyPrefix := domain.hasEmptyPrefix }

end ReopenedStarDomain

end A12Kernel
