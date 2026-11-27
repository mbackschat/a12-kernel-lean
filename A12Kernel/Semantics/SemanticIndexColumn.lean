module

public import A12Kernel.Document
public import A12Kernel.Semantics.Observation

@[expose] public section

namespace A12Kernel

/-- A canonical semantic-index key after declaration-owned admission and normalization. Number keys compare by numeric value; every other admitted kind remains represented by its exact stored token. -/
inductive SemanticIndexKey where
  | text (token : String)
  | number (value : Rat)
  deriving Repr, BEq, ReflBEq, LawfulBEq, DecidableEq

/-- A key's slot in a table of keys; equal keys share it. -/
def SemanticIndexKey.slotKey : SemanticIndexKey → Nat
  | .text token => (hash token).toNat
  | .number value => (mixHash (hash value.num) (hash value.den)).toNat

instance : Coe String SemanticIndexKey := ⟨SemanticIndexKey.text⟩

@[simp] theorem SemanticIndexKey.text_beq (left right : String) :
    ((SemanticIndexKey.text left == SemanticIndexKey.text right) : Bool) =
      (left == right) := by
  rfl

@[simp] theorem SemanticIndexKey.number_beq (left right : Rat) :
    ((SemanticIndexKey.number left == SemanticIndexKey.number right) : Bool) =
      (left == right) := by
  rfl

@[simp] theorem SemanticIndexKey.text_number_beq (text : String) (value : Rat) :
    ((SemanticIndexKey.text text == SemanticIndexKey.number value) : Bool) = false := by
  rfl

@[simp] theorem SemanticIndexKey.number_text_beq (value : Rat) (text : String) :
    ((SemanticIndexKey.number value == SemanticIndexKey.text text) : Bool) = false := by
  rfl

/-- One uniquely addressable row after canonical index-key normalization and index-field checking. -/
structure ResolvedSemanticIndexEntry where
  token : SemanticIndexKey
  target : CheckedCell
  /-- Checked columns preserve the physical row; scalar-only legacy columns have no address. -/
  environment : Option Env := none
  /-- The selected row lacks the target's row below it, at a lower level the reading rule binds.
  `target` is then the declared empty slot and the entry selects no row (`spec/08` §4.1). -/
  targetRowAbsent : Bool := false
  deriving Repr, DecidableEq

/-- A resolved index column. `entries` omits every unavailable key row and every participant in a duplicate key; `unavailableKey` records one such cause when one exists. -/
structure ResolvedSemanticIndexColumn where
  entries : List ResolvedSemanticIndexEntry
  unavailableKey : Option FormalCause
  deriving Repr, DecidableEq

/-- A column's entries by key: all a target read or a row selection asks of a column, so a holder can answer
it without rebuilding the column per read. -/
structure SemanticIndexEntryLookup where
  unavailableKey : Option FormalCause
  entryFor : SemanticIndexKey → Option ResolvedSemanticIndexEntry

/-- The column's entries by key, each key's first entry. -/
def ResolvedSemanticIndexColumn.entryLookup (column : ResolvedSemanticIndexColumn) : SemanticIndexEntryLookup :=
  ⟨column.unavailableKey, fun token => column.entries.find? (·.token == token)⟩

end A12Kernel
