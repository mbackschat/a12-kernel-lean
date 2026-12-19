module

public import A12Kernel.Semantics.String

@[expose] public section

/-! # The iteration order of a Java `HashMap` filled through `computeIfAbsent`, and of a `HashSet`

Two kernel 31.1.1 model checks state their findings in the iteration order of a `HashMap` they fill with
`computeIfAbsent`: the uniqueness criteria's shared names, grouped once per criterion, and an Enumeration's
repeated values, collected once per occurrence after the first. That order is the JDK's, not the model's, so
this module re-states the JDK's documented table behaviour once for its consumers: `String.hashCode` over
UTF-16 code units, the spread `h ^ (h >>> 16)`, a power-of-two table created at 16 buckets with a threshold of
three quarters, a new key placed at the head of its bucket, and a resize asked at the start of every call
while the size exceeds the threshold, which splits each bucket into its low and high halves in order. A `none`
key is Java's `null`, hashing to 0.

A third check walks a `HashSet` filled with `add` (`Collectors.toSet`), whose `put` differs in two places: a
new key joins the tail of its bucket, and the table doubles after an insertion that takes the size above the
threshold (a12-dmkits `0bim` rows `numeric/s0-2`, `numeric/s1-2` and `numeric/r80-*`, kernel 31.3.1).

**Tree buckets.** A bucket that already holds seven keys under `computeIfAbsent`, or eight under `put`, when a
key joins it doubles a table below 64 buckets and otherwise becomes a red-black tree keyed by the spread hash
compared as a signed `int`, ties broken by `String.compareTo`. Its iteration order is the tree's linked order:
building the tree keeps the list order and then moves the root to the front, and each later key is linked
right after its tree parent before the root moves to the front again. A resize splits a tree bucket in its
linked order; a half of six keys or fewer becomes a list, and a half beside a nonempty other half is built
into a fresh tree. Without the tree, measured orders diverge from the tenth colliding repeated value and the
eleventh colliding set value (a12-dmkits `cbmz` rows `duplicates/*` and `o…-0`, kernel 31.3.1). Two keys of
one spread hash where one is `null` meet the JDK's identity-hash tie-break, where `null`'s identity hash is 0
and a string's is positive: a new `null` goes left of a string, a new string right of `null`.

The values are locked against the peer's measured rows in the consumers' lock modules.
-/

namespace A12Kernel.JavaHashMap

/-- Java's `String.hashCode` over UTF-16 code units, wrapping at 32 bits, and `null`'s 0. -/
def keyHash : Option String → UInt32
  | none => 0
  | some text =>
      (text.toList.flatMap utf16CodeUnits).foldl (fun hash unit => hash * 31 + UInt32.ofNat unit) 0

/-- The table's hash of a key: the key's hash with its high half folded into the low. -/
def spread (key : Option String) : UInt32 :=
  let hash := keyHash key
  hash ^^^ (hash >>> 16)

private abbrev Entry := Option String × UInt32

/-- One node of a tree bucket; the links are indices into the bucket's node array. -/
private structure Node where
  entry : Entry
  red : Bool := true
  parent : Option Nat := none
  left : Option Nat := none
  right : Option Nat := none
deriving Inhabited

/-- A tree bucket: its nodes, its linked iteration order and its root. -/
private structure Tree where
  nodes : Array Node
  order : List Nat
  root : Nat

private inductive Bin where
  | list (entries : List Entry)
  | tree (tree : Tree)
deriving Inhabited

private def Bin.entries : Bin → List Entry
  | .list entries => entries
  | .tree built => built.order.map fun index => (built.nodes[index]!).entry

/-- `String.compareTo ≤ 0`: the first differing UTF-16 unit decides, else the shorter text comes first. -/
private def unitsAtMost : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | unit :: rest, other :: more => if unit == other then unitsAtMost rest more else unit < other

/-- The order a tree descent takes: below the node for a smaller signed hash, then by `String.compareTo`. -/
private def goesLeft (key node : Entry) : Bool :=
  let signed (hash : UInt32) : Int := if hash.toNat < 2 ^ 31 then hash.toNat else hash.toNat - 2 ^ 32
  if signed node.2 ≠ signed key.2 then signed node.2 > signed key.2
  else match key.1, node.1 with
    | some text, some other =>
        let units (value : String) := value.toList.flatMap utf16CodeUnits
        unitsAtMost (units text) (units other)
    | none, _ => true
    | some _, none => false

namespace Tree

private def get (tree : Tree) (index : Nat) : Node := tree.nodes[index]!

private def modify (tree : Tree) (index : Nat) (change : Node → Node) : Tree :=
  { tree with nodes := tree.nodes.modify index change }

private def isRed (tree : Tree) : Option Nat → Bool
  | some index => (tree.get index).red
  | none => false

/-- Point the parent of `old` (or the root) at `new`, which takes `old`'s place. -/
private def replaceChild (tree : Tree) (parent : Option Nat) (old new : Nat) : Tree :=
  match parent with
  | none => { (tree.modify new fun node => { node with red := false }) with root := new }
  | some up =>
      tree.modify up fun node =>
        if node.left == some old then { node with left := some new } else { node with right := some new }

private def rotateLeft (tree : Tree) (pivot : Nat) : Tree :=
  match (tree.get pivot).right with
  | none => tree
  | some right =>
      let inner := (tree.get right).left
      let tree := tree.modify pivot fun node => { node with right := inner }
      let tree := match inner with
        | some child => tree.modify child fun node => { node with parent := some pivot }
        | none => tree
      let up := (tree.get pivot).parent
      let tree := tree.modify right fun node => { node with parent := up }
      let tree := tree.replaceChild up pivot right
      let tree := tree.modify right fun node => { node with left := some pivot }
      tree.modify pivot fun node => { node with parent := some right }

private def rotateRight (tree : Tree) (pivot : Nat) : Tree :=
  match (tree.get pivot).left with
  | none => tree
  | some left =>
      let inner := (tree.get left).right
      let tree := tree.modify pivot fun node => { node with left := inner }
      let tree := match inner with
        | some child => tree.modify child fun node => { node with parent := some pivot }
        | none => tree
      let up := (tree.get pivot).parent
      let tree := tree.modify left fun node => { node with parent := up }
      let tree := tree.replaceChild up pivot left
      let tree := tree.modify left fun node => { node with right := some pivot }
      tree.modify pivot fun node => { node with parent := some left }

/-- Restore the red-black shape after linking the red node `added`, the textbook insertion fix-up. -/
private def balance (tree : Tree) (added : Nat) : Tree :=
  go (2 * tree.nodes.size + 4) tree added
where
  go : Nat → Tree → Nat → Tree
  | 0, tree, _ => tree
  | fuel + 1, tree, node =>
      match (tree.get node).parent with
      | none => { (tree.modify node fun current => { current with red := false }) with root := node }
      | some parent =>
          if !(tree.get parent).red then tree else
          match (tree.get parent).parent with
          | none => tree
          | some grand =>
              let leftSide := (tree.get grand).left == some parent
              let uncle := if leftSide then (tree.get grand).right else (tree.get grand).left
              if tree.isRed uncle then
                let tree := tree.modify parent fun current => { current with red := false }
                let tree := match uncle with
                  | some other => tree.modify other fun current => { current with red := false }
                  | none => tree
                go fuel (tree.modify grand fun current => { current with red := true }) grand
              else
                let inner := if leftSide then (tree.get parent).right == some node
                  else (tree.get parent).left == some node
                let (tree, node) :=
                  if inner then ((if leftSide then tree.rotateLeft parent else tree.rotateRight parent), parent)
                  else (tree, node)
                match (tree.get node).parent with
                | none => go fuel tree node
                | some parent =>
                    let tree := tree.modify parent fun current => { current with red := false }
                    match (tree.get parent).parent with
                    | none => go fuel tree node
                    | some grand =>
                        let tree := tree.modify grand fun current => { current with red := true }
                        go fuel (if leftSide then tree.rotateRight grand else tree.rotateLeft grand) node

/-- Descend from the root and link a new node for `entry` below the last node reached. -/
private def link (tree : Tree) (entry : Entry) : Tree × Nat :=
  let added := tree.nodes.size
  let tree := { tree with nodes := tree.nodes.push { entry } }
  descend (tree.nodes.size + 1) tree added tree.root
where
  descend : Nat → Tree → Nat → Nat → Tree × Nat
  | 0, tree, _, _ => (tree, 0)
  | fuel + 1, tree, added, at_ =>
      let left := goesLeft (tree.get added).entry (tree.get at_).entry
      match (if left then (tree.get at_).left else (tree.get at_).right) with
      | some below => descend fuel tree added below
      | none =>
          let tree := tree.modify added fun node => { node with parent := some at_ }
          (tree.modify at_ fun node => if left then { node with left := some added } else { node with right := some added },
            at_)

private def moveRootToFront (tree : Tree) : Tree :=
  { tree with order := tree.root :: tree.order.filter (· != tree.root) }

/-- Build a tree over `entries` in their order, then move its root to the front. -/
private def build (entries : List Entry) : Tree :=
  match entries with
  | [] => { nodes := #[], order := [], root := 0 }
  | first :: rest =>
      let start : Tree := { nodes := #[{ entry := first, red := false }], order := [0], root := 0 }
      let tree := rest.foldl (init := start) fun tree entry =>
        let (tree, _) := tree.link entry
        let added := tree.nodes.size - 1
        ({ tree with order := tree.order ++ [added] }).balance added
      tree.moveRootToFront

/-- Add `entry`, linked right after its tree parent, then move the root to the front. -/
private def insert (tree : Tree) (entry : Entry) : Tree :=
  let (tree, parent) := tree.link entry
  let added := tree.nodes.size - 1
  let (before, after) := tree.order.span (· != parent)
  let order := before ++ (after.take 1) ++ [added] ++ after.drop 1
  ({ tree with order } |>.balance added).moveRootToFront

end Tree

private def Bin.contains (bin : Bin) (key : Option String) : Bool :=
  bin.entries.any (·.1 == key)

/-- One half of a split bucket: a list at six keys or fewer, the old tree when the other half is empty, a
fresh tree otherwise. -/
private def Bin.half (bin : Bin) (part : List Entry) (otherEmpty : Bool) : Bin :=
  match bin with
  | .list _ => .list part
  | .tree _ => if part.length ≤ 6 then .list part else if otherEmpty then bin else .tree (Tree.build part)

private structure Table where
  buckets : Array Bin := #[]
  size : Nat := 0
  threshold : Nat := 0

/-- Create the 16-bucket table, or double it, each bucket's keys split by the new bit in their order. -/
private def Table.resize (table : Table) : Table :=
  if table.buckets.isEmpty then { table with buckets := Array.replicate 16 (.list []), threshold := 12 }
  else
    let old := table.buckets.size
    let buckets := (List.range old).foldl (init := Array.replicate (2 * old) (.list [])) fun buckets index =>
      let bin := table.buckets[index]!
      let (low, high) := bin.entries.partition fun (_, hash) => hash.toNat &&& old == 0
      (buckets.set! index (bin.half low high.isEmpty)).set! (index + old) (bin.half high low.isEmpty)
    { table with buckets, threshold := 2 * table.threshold }

/-- A list bucket grown to `entries` that asked for a tree: a resize below 64 buckets, a tree otherwise. -/
private def Table.treeify (table : Table) (index : Nat) (entries : List Entry) : Table :=
  if table.buckets.size < 64 then table.resize
  else { table with buckets := table.buckets.set! index (.tree (Tree.build entries)) }

/-- One `computeIfAbsent` call for `key`. -/
private def Table.computeIfAbsent (table : Table) (key : Option String) : Table :=
  let table := if table.buckets.isEmpty || table.threshold < table.size then table.resize else table
  let hash := spread key
  let index := hash.toNat % table.buckets.size
  let bin := table.buckets[index]!
  if bin.contains key then table
  else
    let table := match bin with
      | .tree built => { table with buckets := table.buckets.set! index (.tree (built.insert (key, hash))) }
      | .list entries =>
          let grown := (key, hash) :: entries
          let table := { table with buckets := table.buckets.set! index (.list grown) }
          if 7 ≤ entries.length then table.treeify index grown else table
    { table with size := table.size + 1 }

/-- The keys of a map filled by one `computeIfAbsent` call per element of `calls`, in iteration order. -/
@[no_expose] def iterationOrder (calls : List (Option String)) : List (Option String) :=
  ((calls.foldl Table.computeIfAbsent {}).buckets.toList.flatMap (·.entries.map (·.1)))

/-- One `put` of `key`, the call a `HashSet`'s `add` makes. -/
private def Table.put (table : Table) (key : Option String) : Table :=
  let table := if table.buckets.isEmpty then table.resize else table
  let hash := spread key
  let index := hash.toNat % table.buckets.size
  let bin := table.buckets[index]!
  if bin.contains key then table
  else
    let table := match bin with
      | .tree built => { table with buckets := table.buckets.set! index (.tree (built.insert (key, hash))) }
      | .list entries =>
          let grown := entries ++ [(key, hash)]
          let table := { table with buckets := table.buckets.set! index (.list grown) }
          if 8 ≤ entries.length then table.treeify index grown else table
    let table := { table with size := table.size + 1 }
    if table.threshold < table.size then table.resize else table

/-- The elements of a set filled by one `add` per element of `adds`, in iteration order. -/
@[no_expose] def setIterationOrder (adds : List (Option String)) : List (Option String) :=
  ((adds.foldl Table.put {}).buckets.toList.flatMap (·.entries.map (·.1)))

end A12Kernel.JavaHashMap
