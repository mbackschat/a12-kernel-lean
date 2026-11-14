module

public import A12Kernel.Elaboration.OverRepetitionFindings
public meta import A12Kernel.Elaboration.OverRepetitionFindings

@[expose] public section

/-! # Over-repetition finding-set locks

The rows behind these cases are the [multiplicity](../../docs/sources/over-repetition-probes.md#src-over-limit-finding-multiplicity)
and [absorption-depth](../../docs/sources/over-repetition-probes.md#src-over-limit-absorption-depth)
checkpoints, both taken on the same probe model this fixture reproduces: `Mid` declared `max 3`
carrying `Rows`, and an independent `A`/`B`/`C` chain each declared `max 2`.

Findings are compared as **sets**: nothing measured fixes the Kernel's emission order, so a case that
pinned one would claim more than the observation supports.

Every count here is the **full-validation** channel's. The same artifacts carry a second, narrower
operand-scoped channel that a computation sees, and it answers differently on these very documents,
so none of these numbers may be reused for it.
-/

namespace A12Kernel.Conformance.OverRepetitionFindings

open A12Kernel

private def deepValue : FlatFieldDecl := {
  id := 1, groupPath := ["Probe", "ShellDeep", "Mid", "Rows"], name := "DeepValue"
  policy := { kind := .number { scale := 0, signed := false } }, repeatableScope := [10, 20]
}

private def deepValue2 : FlatFieldDecl := { deepValue with id := 2, name := "DeepValue2" }

private def triValue : FlatFieldDecl := {
  id := 3, groupPath := ["Probe", "Tri", "A", "B", "C"], name := "TriValue"
  policy := { kind := .number { scale := 0, signed := false } }, repeatableScope := [30, 40, 50]
}

/-- The repeatable **root** group's own field, at container depth one. This is the shape the deeper
chains above cannot express, and the whole reason the fixture carries a second root. -/
private def rootDirect : FlatFieldDecl := {
  id := 4, groupPath := ["Vd"], name := "Direct"
  policy := { kind := .number { scale := 0, signed := false } }, repeatableScope := [60]
}

private def rootRowValue : FlatFieldDecl := {
  id := 5, groupPath := ["Vd", "Rows"], name := "V"
  policy := { kind := .number { scale := 0, signed := false } }, repeatableScope := [60, 70]
}

private def model : FlatModel := {
  fields := [deepValue, deepValue2, triValue, rootDirect, rootRowValue]
  repeatableGroups := [
    { level := 10, path := ["Probe", "ShellDeep", "Mid"], repeatability := some 3 },
    { level := 20, path := ["Probe", "ShellDeep", "Mid", "Rows"], repeatability := some 5 },
    { level := 30, path := ["Probe", "Tri", "A"], repeatability := some 2 },
    { level := 40, path := ["Probe", "Tri", "A", "B"], repeatability := some 2 },
    { level := 50, path := ["Probe", "Tri", "A", "B", "C"], repeatability := some 2 },
    { level := 60, path := ["Vd"], repeatability := some 2 },
    { level := 70, path := ["Vd", "Rows"], repeatability := some 2 }]
}

private def prepared : PreparedFlatStringContext model builtinStringPatternCompiler :=
  (prepareFlatStringContext { now := { epochMillis := 0 } }
    builtinStringPatternCompiler model).toOption.get (by native_decide)

private def emptyCell (field : FieldId) (path : List Nat) : ClassifiedCellInput :=
  { address := { field, path }, stored := "", raw := .presentEmpty }

private def findings? (rows : List RowAddr) (cells : List ClassifiedCellInput) :
    Option (List OverRepetitionFinding) :=
  (checkDocument prepared "en_US" { instantiatedRows := rows, cells }).toOption.map
    (·.overRepetitionFindings)

private def sorted (findings : Option (List OverRepetitionFinding)) :
    Option (List (OverRepetitionCode × List Nat)) :=
  findings.map fun entries => (entries.map fun entry =>
    (entry.code, match entry.node with
      | .row address => address.path
      | .group occurrence => occurrence.coordinates
      | .cell address => address.path)).mergeSort
      fun left right => decide (left.2.length ≤ right.2.length)

/- **The chain's own rows, in capacity, draw nothing.** The control that makes every finding below a
   consequence of the excess row rather than of the shape. -/
example : findings?
    [{ group := 30, path := [1] }, { group := 40, path := [1, 1] },
     { group := 50, path := [1, 1, 1] }]
    [emptyCell triValue.id [1, 1, 1]] = some [] := by
  native_decide

/- **One `zuGrosseZeile` on the excess row plus one `zuGrosseKontextnummer` per node written beneath
   it, at any depth.** `A[3]` exceeds `max 2`; its own `B` and `C` rows are in capacity and are still
   named, together with the leaf cell. Four findings for one violation. -/
example : sorted (findings?
    [{ group := 30, path := [1] },
     { group := 40, path := [1, 1] },
     { group := 50, path := [1, 1, 1] },
     { group := 30, path := [2] },
     { group := 40, path := [2, 1] },
     { group := 50, path := [2, 1, 1] },
     { group := 30, path := [3] },
     { group := 40, path := [3, 1] },
     { group := 50, path := [3, 1, 1] }]
    [emptyCell triValue.id [1, 1, 1], emptyCell triValue.id [2, 1, 1], emptyCell triValue.id [3, 1, 1]]) =
    some [(.rowNumberTooLarge, [3]), (.contextNumberTooLarge, [3, 1]),
          (.contextNumberTooLarge, [3, 1, 1]), (.contextNumberTooLarge, [3, 1, 1])] := by
  native_decide

/- **An excess row writing nothing beneath it draws the row code alone.** The separator that keeps the
   context code tied to written nodes rather than to declared ones: the same violation, one finding. -/
example : findings?
    [{ group := 30, path := [1] }, { group := 40, path := [1, 1] },
     { group := 50, path := [1, 1, 1] },
     { group := 30, path := [2] }, { group := 40, path := [2, 1] },
     { group := 50, path := [2, 1, 1] },
     { group := 30, path := [3] }]
    [emptyCell triValue.id [1, 1, 1], emptyCell triValue.id [2, 1, 1]] =
    some [{ code := .rowNumberTooLarge, node := .row { group := 30, path := [3] } }] := by
  native_decide

/- **The multiplicity counts cells, not groups.** One excess `Mid[4]` row whose single descendant row
   writes two cell keys reports four findings, not three: the row, the descendant, and each cell. -/
example : sorted (findings?
    [{ group := 10, path := [1] }, { group := 20, path := [1, 1] },
     { group := 10, path := [2] }, { group := 20, path := [2, 1] },
     { group := 10, path := [3] }, { group := 20, path := [3, 1] },
     { group := 10, path := [4] }, { group := 20, path := [4, 1] }]
    [emptyCell deepValue.id [1, 1], emptyCell deepValue2.id [1, 1],
     emptyCell deepValue.id [2, 1], emptyCell deepValue2.id [2, 1],
     emptyCell deepValue.id [3, 1], emptyCell deepValue2.id [3, 1],
     emptyCell deepValue.id [4, 1], emptyCell deepValue2.id [4, 1]]) =
    some [(.rowNumberTooLarge, [4]), (.contextNumberTooLarge, [4, 1]),
          (.contextNumberTooLarge, [4, 1]), (.contextNumberTooLarge, [4, 1])] := by
  native_decide

/- **The outermost violation absorbs every nested one, not only its immediate child.** `A[3]`, its
   `B[3]`, and that row's `C[3]` are each beyond their own capacity of two, and the document draws
   exactly one row code — on `A[3]` — with the inner violations named like any other written node. -/
example : sorted (findings?
    [{ group := 30, path := [1] },
     { group := 40, path := [1, 1] },
     { group := 50, path := [1, 1, 1] },
     { group := 30, path := [2] },
     { group := 40, path := [2, 1] },
     { group := 50, path := [2, 1, 1] },
     { group := 30, path := [3] },
     { group := 40, path := [3, 1] },
     { group := 50, path := [3, 1, 1] },
     { group := 40, path := [3, 2] },
     { group := 50, path := [3, 2, 1] },
     { group := 40, path := [3, 3] },
     { group := 50, path := [3, 3, 1] },
     { group := 50, path := [3, 3, 2] },
     { group := 50, path := [3, 3, 3] }]
    []) =
    some [(.rowNumberTooLarge, [3]),
          (.contextNumberTooLarge, [3, 1]), (.contextNumberTooLarge, [3, 2]),
          (.contextNumberTooLarge, [3, 3]),
          (.contextNumberTooLarge, [3, 1, 1]), (.contextNumberTooLarge, [3, 2, 1]),
          (.contextNumberTooLarge, [3, 3, 1]), (.contextNumberTooLarge, [3, 3, 2]),
          (.contextNumberTooLarge, [3, 3, 3])] := by
  native_decide

/- Two disjoint violations stay independent: each draws its own row code and stamps only its own
   subtree, so absorption is containment rather than a document-wide single finding. -/
example : sorted (findings?
    [{ group := 30, path := [1] },
     { group := 30, path := [2] },
     { group := 30, path := [3] },
     { group := 40, path := [3, 1] },
     { group := 10, path := [1] },
     { group := 10, path := [2] },
     { group := 10, path := [3] },
     { group := 10, path := [4] },
     { group := 20, path := [4, 1] }]
    [emptyCell deepValue.id [4, 1]]) =
    some [(.rowNumberTooLarge, [3]), (.rowNumberTooLarge, [4]),
          (.contextNumberTooLarge, [3, 1]), (.contextNumberTooLarge, [4, 1]),
          (.contextNumberTooLarge, [4, 1])] := by
  native_decide

/- **A node is judged on its own ancestry, never by coordinate prefix.** `A[3]` exceeds `max 2` while
   the sibling `Mid[3]` is within `max 3`; `Mid[3]`'s `Rows` row and cell share `A[3]`'s leading
   coordinate yet draw nothing. A prefix-containment account stamped both under `A[3]` (three
   findings); the Kernel draws the row code alone on the measured sibling twin
   ([checkpoint](../../docs/sources/over-repetition-probes.md#src-over-repetition-occurrence-scope)). -/
example : findings?
    [{ group := 30, path := [1] }, { group := 30, path := [2] }, { group := 30, path := [3] },
     { group := 10, path := [1] }, { group := 10, path := [2] }, { group := 10, path := [3] },
     { group := 20, path := [3, 1] }]
    [emptyCell deepValue.id [3, 1]] =
    some [{ code := .rowNumberTooLarge, node := .row { group := 30, path := [3] } }] := by
  native_decide

/-- The computation channel for a call whose expanded uncomputed operands are `operands` and which
computes nothing else, so its anchors are exactly those operands. A group operand enters as the
fields it expands to. -/
private def scoped? (operands : List FlatFieldDecl) (rows : List RowAddr)
    (cells : List ClassifiedCellInput) :
    Option (List (OverRepetitionCode × List Nat)) :=
  let ids := operands.map (·.id)
  sorted ((checkDocument prepared "en_US" { instantiatedRows := rows, cells }).toOption.map
    (·.computationOverRepetitionFindings ids ids))

/- The document above, read through the **computation** channel instead of the validation one. It is
   the separating shape: two over-limit subtrees, and a computation whose operands name only one of
   them. Kernel-measured on the retained multiplicity artifact, where the probe model's three
   computations name `/Probe/ShellDeep`, `/Probe/ShellDeep/Mid*`, and `/Probe/ShellOne` and none
   names `/Probe/Tri` — so `Mid[4]` draws its four operand errors and `A[3]` draws nothing, in one
   document. Reading only a single-subtree document would leave a document-wide account fitting every
   row, which is how the validation set came to stand in for this one. -/
private def bothViolatedRows : List RowAddr :=
  [{ group := 30, path := [1] },
   { group := 30, path := [2] },
   { group := 30, path := [3] },
   { group := 40, path := [3, 1] },
   { group := 10, path := [1] },
   { group := 10, path := [2] },
   { group := 10, path := [3] },
   { group := 10, path := [4] },
   { group := 20, path := [4, 1] }]

example :
    scoped? [deepValue, deepValue2] bothViolatedRows [emptyCell deepValue.id [4, 1]] =
      some [(.rowNumberTooLarge, [4]), (.contextNumberTooLarge, [4, 1]),
            (.contextNumberTooLarge, [4, 1])] ∧
    scoped? [triValue] bothViolatedRows [emptyCell deepValue.id [4, 1]] =
      some [(.rowNumberTooLarge, [3]), (.contextNumberTooLarge, [3, 1])] ∧
    scoped? [] bothViolatedRows [emptyCell deepValue.id [4, 1]] = some [] := by
  native_decide

/-- The retained artifact's own operand set, read off its probe model's three computations rather
than chosen: `NumberOfFilledGroups(/Probe/ShellOne, /Probe/Flat)`,
`NumberOfFilledGroups(/Probe/ShellDeep, /Probe/Flat)`, and `NumberOfFilledGroups(/Probe/ShellDeep/Mid*)`.
Each group operand enters as the uncomputed fields it expands to; `ShellOne` and `Flat` declare none in
this fixture, so the call retains exactly the ShellDeep fields and their ancestry. -/
private def probeOperands : List FlatFieldDecl :=
  [deepValue, deepValue2]

private def triOnlyRows : List RowAddr :=
  [{ group := 30, path := [1] }, { group := 30, path := [2] },
   { group := 30, path := [3] }, { group := 40, path := [3, 1] }]

/- **The two channels on the artifact's own operand set, at both of its readings.** With every
   descendant of the violated `Mid[4]` written, the computation reports the whole ShellDeep subtree
   and nothing of `Tri` — the artifact's `two-independent` row reports exactly these four, one
   `zuGrosseZeile` on `Mid[4]` and one `zuGrosseKontextnummer` per node beneath it, against eight
   validation findings. On a document violating only `Tri`, which no operand names, the computation
   reports **nothing** while validation still reports the subtree — the artifact's `nested-over` row,
   ten against zero. The codes are preserved, not collapsed: the operand channel carries the row code
   too, so the difference between the channels is scope alone
   ([checkpoint](../../docs/sources/over-repetition-probes.md#src-over-limit-finding-multiplicity)). -/
example :
    scoped? probeOperands bothViolatedRows
        [emptyCell deepValue.id [4, 1], emptyCell deepValue2.id [4, 1]] =
      some [(.rowNumberTooLarge, [4]), (.contextNumberTooLarge, [4, 1]),
            (.contextNumberTooLarge, [4, 1]), (.contextNumberTooLarge, [4, 1])] ∧
    scoped? probeOperands triOnlyRows [] = some [] ∧
    sorted (findings? triOnlyRows []) =
      some [(.rowNumberTooLarge, [3]), (.contextNumberTooLarge, [3, 1])] := by
  native_decide

/- An operand **beneath** the violated row keeps it: the call retains every ancestor group of its
   operand fields, so `Mid[4]` and its `Rows` row are named although the operand is a `Rows` field. -/
example :
    scoped? [deepValue] bothViolatedRows
        [emptyCell deepValue.id [4, 1]] =
      some [(.rowNumberTooLarge, [4]), (.contextNumberTooLarge, [4, 1]),
            (.contextNumberTooLarge, [4, 1])] := by
  native_decide

/-- The three root-group rows the measured documents instantiate, `Vd[1]`, `Vd[2]`, `Vd[3]`, each
carrying one `Rows` row. A checked document requires a dense row sequence, so the excess row cannot be
written without its predecessors. -/
private def rootRows : List RowAddr :=
  [{ group := 60, path := [1] }, { group := 70, path := [1, 1] },
   { group := 60, path := [2] }, { group := 70, path := [2, 1] },
   { group := 60, path := [3] }, { group := 70, path := [3, 1] }]

private def rootCells : List ClassifiedCellInput :=
  [emptyCell rootDirect.id [1], emptyCell rootRowValue.id [1, 1],
   emptyCell rootDirect.id [2], emptyCell rootRowValue.id [2, 1],
   emptyCell rootDirect.id [3], emptyCell rootRowValue.id [3, 1]]

/- **A repeatable root group draws the serial code everywhere, and no row or context code at all.**
   `Vd[3]` exceeds `max 2`; the violated level sits at container depth one, so it is position 0 of its
   own address *and* of every address beneath it. Four findings, matching the measured row exactly, on
   both codegen strategies with an accepted control
   ([checkpoint](../../docs/sources/over-repetition-probes.md#src-address-index-position-classes)). The pre-correction account
   predicted one `zuGrosseZeile` plus three `zuGrosseKontextnummer` here. -/
example : sorted (findings? rootRows rootCells) =
    some [(.serialNumberTooLarge, [3]), (.serialNumberTooLarge, [3]),
          (.serialNumberTooLarge, [3, 1]), (.serialNumberTooLarge, [3, 1])] := by
  native_decide

/- The accepted control on the same shape: two root rows draw nothing, so the codes above follow from
   the excess row and not from the root group being repeatable. -/
example : findings? (rootRows.take 4) (rootCells.take 4) = some [] := by
  native_decide

/- **The same model's deeper group still draws the familiar pair**, which is what makes the case above
   a statement about depth rather than about this model. One violated level, two codes, differing only
   by which address reports it. -/
example : sorted (findings?
    [{ group := 60, path := [1] }, { group := 70, path := [1, 1] },
     { group := 70, path := [1, 2] }, { group := 70, path := [1, 3] }]
    [emptyCell rootRowValue.id [1, 1], emptyCell rootRowValue.id [1, 2],
     emptyCell rootRowValue.id [1, 3]]) =
    some [(.rowNumberTooLarge, [1, 3]), (.contextNumberTooLarge, [1, 3])] := by
  native_decide

/- **Absorption is the positional scan's first-match-wins.** With the root and the inner level both
   over their caps, every address reports the outermost violation, so the inner row draws no code of
   its own and the serial code covers the whole subtree — eight findings, as measured. -/
example : sorted (findings?
    (rootRows ++ [{ group := 70, path := [3, 2] }, { group := 70, path := [3, 3] }])
    (rootCells ++ [emptyCell rootRowValue.id [3, 2], emptyCell rootRowValue.id [3, 3]])) =
    some [(.serialNumberTooLarge, [3]), (.serialNumberTooLarge, [3]),
          (.serialNumberTooLarge, [3, 1]), (.serialNumberTooLarge, [3, 2]),
          (.serialNumberTooLarge, [3, 3]), (.serialNumberTooLarge, [3, 1]),
          (.serialNumberTooLarge, [3, 2]), (.serialNumberTooLarge, [3, 3])] := by
  native_decide

end A12Kernel.Conformance.OverRepetitionFindings
