module

public import A12Kernel.Semantics.SemanticIndexColumn
public import A12Kernel.Semantics.MessagePointer

@[expose] public section

/-! # Message-pointer semantic-index cache

This is the message-coordinate boundary for [§10 paths and references](../../spec/08-paths-and-references.md). The input encodes admitted cache associations, rather than physical document row order. An actual insertion sequence or a lookup-equivalent reduction determines the same association state. The selected-reference checkpoint in [message and pointer sources](../../docs/sources/message-and-pointer-probes.md#src-selected-message-reference-resolution) establishes overwrite lookup independently of duplicate-excluding value selection. Cache population order, cell admission, payload reading, and phase policy belong outside this boundary.
-/

namespace A12Kernel

/-- One insertion after index-field admission and key normalization. Invalid and empty index cells do not enter this sequence. -/
structure MessageIndexInsertion where
  group : RepeatableLevel
  parentPath : List Nat
  key : SemanticIndexKey
  row : Nat
  deriving Repr, DecidableEq

/-- Admitted association updates, either actual insertions or a lookup-equivalent reduction. Physical document row order alone does not determine this state. -/
structure MessageIndexCache where
  insertions : List MessageIndexInsertion
  deriving Repr, DecidableEq

namespace MessageIndexCache

/-- Resolve the last matching insertion in this parent and group. An absent query key or absent association yields an unknown coordinate. -/
def lookup (cache : MessageIndexCache) (group : RepeatableLevel)
    (parentPath : List Nat) (key : Option SemanticIndexKey) :
    MessageRepetitionCoordinate :=
  match key with
  | none => .unknown
  | some key =>
      if key = .text "" then .unknown
      else cache.insertions.foldl (fun selected insertion =>
        if insertion.group = group ∧ insertion.parentPath = parentPath ∧
            insertion.key = key then .concrete insertion.row
        else selected) .unknown

end MessageIndexCache

end A12Kernel
