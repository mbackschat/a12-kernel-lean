module

public import A12Kernel.Reference.Dm.CaptureCodes
public meta import A12Kernel.Reference.Dm.CaptureCodes
public import A12Kernel.Reference.Dm.FieldTypeDeclarationRead
public meta import A12Kernel.Reference.Dm.FieldTypeDeclarationRead

@[expose] public section

/-! # Declared patterns and pattern conditions against kernel 31.3.1

The [pattern sweep](../../../evidence/kernel-31.3.1/captures/fc8-pattern-sweep-2026-11-14/MANIFEST.sha256)
declares one String field per pattern of the regular Java fragment FC8 read, line breaks permitted, and fills
every field of a row with one candidate value, so a `stringFalschesMuster` finding at a field reads as a
non-match there. Its rows separate whole-value anchoring, backtracking across alternatives, empty
iterations, bounded and reluctant quantifiers, the dot's five excluded line terminators, the ASCII-only
`\d`, `\s` and `\w`, class ranges, negation, edge dashes and escapes, CRLF normalization ahead of the
match, inert outer anchors, the missing canonical equivalence of a precomposed letter, and a value
breaking both a pattern and a length bound. Lean's built-in compiler runs every one of those sources, and
each row agrees field by field, charset refusals of the astral candidates included. The
[review capture](../../../evidence/kernel-31.3.1/captures/fc8-pattern-review-2026-11-15/MANIFEST.sha256)
separates the one-finding order on a cell, the default-flag classes in pattern conditions, PatFvn's
declared pattern, and the Kernel's own admission labels.

The [control capture](../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/MANIFEST.sha256)
holds Q2 sample controls over a root `P`:

| Control | Mechanism | Accepted |
|---|---|---|
| PatSat | a declared shape beside a forbidden prefix | `AB12` only |
| PatU | two pattern conditions covering every nonempty value | none, `V` being required |
| PatDeclU | the declared `[0-9]+` against a rule demanding a letter | none; the declared pattern is a member |
| PatDotNl, PatDotU | a dot that must fail between `a` and `b` | each line terminator; with line breaks refused NEL, LS and PS |
| PatCrlfU | a declared `a\r\nb` | `a` CR CR LF `b` only, one normalization pass leaving its CR LF |
| PatAsciiU | a declared `\d+` beside a ban on ASCII digits | none, `\d` being ASCII |
| PatViolEmpty | `PatternViolated` over a value that must stay empty | the empty document |
| PatEmptyU | an empty condition pattern reached behind a true guard | none, the reached call failing its rule |
| PatHaving | pattern conditions inside two `Having` filters | one `A1` row |
| PatComp | a pattern condition as a computation's precondition | both values; the outcome differs |
| PatCompV | PatComp with `Flag` required, so validation alone needs `V` outside `x.*` | `ya` and `x` NEL with `Flag` 2 |
| PatFvn | `FieldValueAsNumber` over a String declared `[0-9]+` of length at most 3, required to be 12 and three long | `012` only |

A removal model drops one rule, the requiredness or the declared pattern with its message; each leaves
a satisfiable model, so every dropped member belongs to its control's irreducible explanation. PatFvn has
no such removal: its declared pattern is what admits the number read, so dropping it refuses the model. -/

namespace A12Kernel.Dm.PatternControlLocks

open Lean CaptureCodes

private def sweepModel : String :=
  include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-sweep-2026-11-14/PSweep.json"
private def sweepRequest : String :=
  include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-sweep-2026-11-14/request-PSweep.json"
private def sweepArtifact : String :=
  include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-sweep-2026-11-14/artifact-PSweep.json"

private def sortPairs (pairs : List (String × String)) : List (String × String) :=
  (pairs.toArray.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)).toList

/-- Per field, the formal finding codes of one fully checked document on the Lean document route. -/
private def leanFieldCodes (codes : PreparedCodes dm) (doc : Json) : Option (List (String × String)) := do
  let validated ← codes.validated doc
  validated.checkedCells.flatMapM fun placement => do
    let declaration ← dm.flat.fields.find? (·.id == placement.address.field)
    placement.cell.findings.mapM fun finding => do
      let code ← finding.fixedFormalErrorCode? <|>
        recomputedFormalCode dm.flat codes.prepared.patterns placement finding
      pure (declaration.name, code)

/-- Per field, the codes of an artifact row's first engine; `none` when the engines disagree. -/
private def kernelFieldCodes (row : Json) : Option (List (String × String)) := do
  if (row.getObjValAs? Bool "enginesAgree").toOption != some true then none
  let engine ← (row.getObjValAs? (Array Json) "engines").toOption >>= (·[0]?)
  let messages ← (engine.getObjValAs? (Array Json) "messages").toOption
  messages.toList.mapM fun message => do
    let field ← (message.getObjValAs? String "field").toOption
    let code ← (message.getObjValAs? String "code").toOption
    pure ((field.splitOn "/").getLastD field, code)

/-- Per row of a capture, whether Lean's per-field codes equal the Kernel's, with the number of fields
checked. -/
private def fieldAgreement (c : Capture) : Option (List (String × Bool × Nat)) := do
  let dm ← ((parseModelJson c.model).bind (readModel ·)).toOption
  let request ← (Json.parse c.request).toOption
  let artifact ← (Json.parse c.artifact).toOption
  let world ← SampleAcceptanceCapture.requestWorld request
  let requested ← (request.getObjValAs? (Array Json) "rows").toOption
  let observed ← (artifact.getObjValAs? (Array Json) "rows").toOption
  let codes := prepareCodes world dm
  requested.toList.mapM fun row => do
    let name ← (row.getObjValAs? String "name").toOption
    let doc ← (row.getObjVal? "documentInline").toOption
    let .obj cells ← (doc.getObjVal? "P").toOption | none
    let kernelRow ← observed.find? fun o => (o.getObjValAs? String "name").toOption == some name
    let kernel ← kernelFieldCodes kernelRow
    let lean ← codes.bind (leanFieldCodes · doc)
    pure (name, sortPairs kernel == sortPairs lean, cells.toList.length)

/-- Every sweep row agrees field by field: 48 patterns over ten rows, 152 filled cells. -/
example : (fieldAgreement { model := sweepModel, request := sweepRequest, artifact := sweepArtifact }).map (fun rs => (rs.all (·.2.1), (rs.map (·.2.2)).sum)) = some (true, 152) := by
  native_decide

/-! The [class capture](../../../docs/sources/fc8b-pattern-probes.md#src-fc8b-pattern-classes) runs `\h`,
`\H`, `\v`, `\V`, `\R` and flat class intersections over their members and near misses, `\R{2}` over a CR
that a single-pass CR LF normalization leaves before LF included. -/
private def classes : Capture :=
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-classes-2026-11-30/PClasses.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-classes-2026-11-30/request-PClasses.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-classes-2026-11-30/artifact-PClasses.json" }

/-- Lean's field codes agree with the Kernel's on every filled cell of the class capture. -/
example : (fieldAgreement classes).map (fun rs => (rs.all (·.2.1), (rs.map (·.2.2)).sum)) = some (true, 79) := by
  native_decide

/-! The [line-break capture](../../../docs/sources/fc8b-pattern-probes.md#src-fc8b-pattern-line-breaks) runs `\R`
bare, grouped, alternated, captured and inside lookahead, quantified directly and inside larger quantified
bodies, over normalized values holding CR LF pairs that only a split `\R` can cross. -/
private def lineBreaks : Capture :=
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-line-breaks-2026-12-07/PLineBreak.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-line-breaks-2026-12-07/request-PLineBreak.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-line-breaks-2026-12-07/artifact-PLineBreak.json" }

private def lineBreaksQuantified : Capture :=
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-line-breaks-2026-12-07/PLineBreakB.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-line-breaks-2026-12-07/request-PLineBreakB.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-line-breaks-2026-12-07/artifact-PLineBreakB.json" }

/-- Lean's field codes agree with the Kernel's on every filled cell of both line-break captures. -/
example : ((fieldAgreement lineBreaks).map fun rs => (rs.all (·.2.1), (rs.map (·.2.2)).sum)) = some (true, 72) ∧
    ((fieldAgreement lineBreaksQuantified).map fun rs => (rs.all (·.2.1), (rs.map (·.2.2)).sum)) = some (true, 40) := by
  native_decide

/-! The [optional-group capture](../../../docs/sources/fc8b-pattern-probes.md#src-fc8b-pattern-optional-groups) runs
every quantifier shape over `\R` alone and over a group holding only `\R`, separating the optional group from
the rest. -/
private def lineBreaksGrouped : Capture :=
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-optional-groups-2026-12-07/PLineBreakC.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-optional-groups-2026-12-07/request-PLineBreakC.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-optional-groups-2026-12-07/artifact-PLineBreakC.json" }

/-- Lean's field codes agree with the Kernel's on every filled cell of the optional-group capture. -/
example : (fieldAgreement lineBreaksGrouped).map (fun rs => (rs.all (·.2.1), (rs.map (·.2.2)).sum)) = some (true, 72) := by
  native_decide

/-! The [flag capture](../../../docs/sources/fc8b-pattern-probes.md#src-fc8b-pattern-flags) runs the inline
flags `i`, `s`, `d`, `m` and `x`, whole, scoped and switched off, over ASCII-only case folding, the dot's
terminator sets and comments ending at a terminator that stays a literal. -/
private def flags : Capture :=
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-flags-2026-11-30/PFlags.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-flags-2026-11-30/request-PFlags.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-flags-2026-11-30/artifact-PFlags.json" }

/-- Lean's field codes agree with the Kernel's on every filled cell of the flag capture. -/
example : (fieldAgreement flags).map (fun rs => (rs.all (·.2.1), (rs.map (·.2.2)).sum)) = some (true, 121) := by
  native_decide

/-! The [assertion capture](../../../docs/sources/fc8b-pattern-probes.md#src-fc8b-pattern-assertions) runs
positive, negative and nested lookahead, and `^` and `$` inside a pattern under the default, `m` and `d` flags,
around each line terminator and a CR LF pair that normalization leaves after a CR. -/
private def assertions : Capture :=
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-assertions-2026-11-30/PAssert.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-assertions-2026-11-30/request-PAssert.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-assertions-2026-11-30/artifact-PAssert.json" }

/-- Lean's field codes agree with the Kernel's on every filled cell of the assertion capture. -/
example : (fieldAgreement assertions).map (fun rs => (rs.all (·.2.1), (rs.map (·.2.2)).sum)) = some (true, 49) := by
  native_decide

/-! The [backreference capture](../../../docs/sources/fc8b-pattern-probes.md#src-fc8b-pattern-backreferences)
runs `\n` over variable and backtracked captures, unset, forward, missing and self references, ASCII-caseless
comparison, Java's greedy reading of further digits, and references inside a lookahead and a repetition. -/
private def backreferences : Capture :=
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-backreferences-2026-12-01/PBackref.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-backreferences-2026-12-01/request-PBackref.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-backreferences-2026-12-01/artifact-PBackref.json" }

/-- Lean's field codes agree with the Kernel's on every filled cell of the backreference capture. -/
example : (fieldAgreement backreferences).map (fun rs => (rs.all (·.2.1), (rs.map (·.2.2)).sum)) = some (true, 58) := by
  native_decide

/-! The [quantified zero-width capture](../../../docs/sources/fc8b-pattern-probes.md#src-fc8b-pattern-quantified)
runs quantified `^`, `$` and positive and negative lookahead, measured forms `?`, `*`, `+`, `{0}`, `{2}`,
`{2,}`, `{0,3}`, `{1,3}`, `{1000}` and the reluctant `??`, `*?` and `+?`, not every form over every item, and a
brace quantifier with no item before it: at the start, after `|`, `(`, a flag switch and another quantifier. -/
private def quantified : Capture :=
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-quantified-2026-12-01/PQuant.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-quantified-2026-12-01/request-PQuant.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-quantified-2026-12-01/artifact-PQuant.json" }

/-- Lean's field codes agree with the Kernel's on every filled cell of the quantified zero-width capture. -/
example : (fieldAgreement quantified).map (fun rs => (rs.all (·.2.1), (rs.map (·.2.2)).sum)) = some (true, 83) := by
  native_decide

/-! The [group loop capture](../../../docs/sources/fc8b-pattern-probes.md#src-fc8b-pattern-loops) runs groups
needing two or more iterations whose body holds `^`, `$` or a lookahead, greedy and reluctant, and bodies of
fixed length. A loop ends at an iteration that consumes nothing even below its minimum, so `(?:^|a){2}`,
`(?:^a?){2}` and `(?:a|(?=b)|b){3}` refuse `a`, `a` and `ab`, which free iteration of their bodies takes. -/
private def loops : Capture :=
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-loops-2026-12-01/PLoop.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-loops-2026-12-01/request-PLoop.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-loops-2026-12-01/artifact-PLoop.json" }

/-- Lean's field codes agree with the Kernel's on every filled cell of the group loop capture. -/
example : (fieldAgreement loops).map (fun rs => (rs.all (·.2.1), (rs.map (·.2.2)).sum)) = some (true, 39) := by
  native_decide

private def controls : List (String × Capture) := [
  ("PatSat",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/PatSat.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/request-PatSat.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/artifact-PatSat.json" }),
  ("PatU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/PatU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/request-PatU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/artifact-PatU.json" }),
  ("PatU-noReqV",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/PatU-noReqV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/request-PatU-noReqV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/artifact-PatU-noReqV.json" }),
  ("PatU-noEven",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/PatU-noEven.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/request-PatU-noEven.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/artifact-PatU-noEven.json" }),
  ("PatU-noOdd",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/PatU-noOdd.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/request-PatU-noOdd.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/artifact-PatU-noOdd.json" }),
  ("PatDeclU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/PatDeclU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/request-PatDeclU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/artifact-PatDeclU.json" }),
  ("PatDeclU-noReqV",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/PatDeclU-noReqV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/request-PatDeclU-noReqV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/artifact-PatDeclU-noReqV.json" }),
  ("PatDeclU-noNeedLetter",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/PatDeclU-noNeedLetter.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/request-PatDeclU-noNeedLetter.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/artifact-PatDeclU-noNeedLetter.json" }),
  ("PatDeclU-noPattern",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/PatDeclU-noPattern.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/request-PatDeclU-noPattern.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/artifact-PatDeclU-noPattern.json" }),
  ("PatDotNl",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/PatDotNl.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/request-PatDotNl.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/artifact-PatDotNl.json" }),
  ("PatDotU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/PatDotU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/request-PatDotU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/artifact-PatDotU.json" }),
  ("PatCrlfU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/PatCrlfU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/request-PatCrlfU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/artifact-PatCrlfU.json" }),
  ("PatCrlfU-noReqV",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/PatCrlfU-noReqV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/request-PatCrlfU-noReqV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/artifact-PatCrlfU-noReqV.json" }),
  ("PatCrlfU-noPattern",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/PatCrlfU-noPattern.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/request-PatCrlfU-noPattern.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/artifact-PatCrlfU-noPattern.json" }),
  ("PatAsciiU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/PatAsciiU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/request-PatAsciiU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/artifact-PatAsciiU.json" }),
  ("PatAsciiU-noReqV",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/PatAsciiU-noReqV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/request-PatAsciiU-noReqV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/artifact-PatAsciiU-noReqV.json" }),
  ("PatAsciiU-noForbidAscii",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/PatAsciiU-noForbidAscii.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/request-PatAsciiU-noForbidAscii.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/artifact-PatAsciiU-noForbidAscii.json" }),
  ("PatAsciiU-noPattern",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/PatAsciiU-noPattern.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/request-PatAsciiU-noPattern.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/artifact-PatAsciiU-noPattern.json" }),
  ("PatViolEmpty",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/PatViolEmpty.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/request-PatViolEmpty.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/artifact-PatViolEmpty.json" }),
  ("PatEmptyU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/PatEmptyU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/request-PatEmptyU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/artifact-PatEmptyU.json" }),
  ("PatEmptyU-noReqW",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/PatEmptyU-noReqW.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/request-PatEmptyU-noReqW.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/artifact-PatEmptyU-noReqW.json" }),
  ("PatEmptyU-noEmptyPat",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/PatEmptyU-noEmptyPat.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/request-PatEmptyU-noEmptyPat.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/artifact-PatEmptyU-noEmptyPat.json" }),
  ("PatHaving",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/PatHaving.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/request-PatHaving.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/artifact-PatHaving.json" }),
  ("PatFvn",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/PatFvn.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/request-PatFvn.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/artifact-PatFvn.json" })]

/-- The accepted rows of one control: those both engines answer with no message. -/
private def accepted (c : Capture) : Option (List String) := do
  let artifact ← (Json.parse c.artifact).toOption
  let observed ← (artifact.getObjValAs? (Array Json) "rows").toOption
  let names ← observed.toList.filterMapM fun row => do
    let name ← (row.getObjValAs? String "name").toOption
    let engines ← (row.getObjValAs? (Array Json) "engines").toOption
    let silent := engines.all fun engine =>
      ((engine.getObjValAs? (Array Json) "messages").toOption.map (·.isEmpty)) == some true
    pure (if silent then some name else none)
  pure names

/-- Every control row agrees with the Kernel on its codes through the Lean document route. -/
example : controls.all (fun (_, c) => ((rows c).map (·.all fun (_, _, k, l) => k == l)) == some true) := by
  native_decide

/-- The accepted rows of each control, as the table above states them. -/
example : controls.map (fun (name, c) => (name, (accepted c).getD [])) = [
    ("PatSat", ["ab12"]),
    ("PatU", []),
    ("PatU-noReqV", ["none"]),
    ("PatU-noEven", ["v13"]),
    ("PatU-noOdd", ["v12"]),
    ("PatDeclU", []),
    ("PatDeclU-noReqV", ["none"]),
    ("PatDeclU-noNeedLetter", ["digits"]),
    ("PatDeclU-noPattern", ["letter"]),
    ("PatDotNl", ["nl", "cr", "nel", "ls"]),
    ("PatDotU", ["nel", "ls"]),
    ("PatCrlfU", []),
    ("PatCrlfU-noReqV", ["none"]),
    ("PatCrlfU-noPattern", ["crlf", "lf"]),
    ("PatAsciiU", []),
    ("PatAsciiU-noReqV", ["none"]),
    ("PatAsciiU-noForbidAscii", ["ascii"]),
    ("PatAsciiU-noPattern", ["arabic"]),
    ("PatViolEmpty", ["none"]),
    ("PatEmptyU", []),
    ("PatEmptyU-noReqW", ["none"]),
    ("PatEmptyU-noEmptyPat", ["wOnly", "wv"]),
    ("PatHaving", ["code"]),
    ("PatFvn", ["s012"])] := by
  native_decide

/-- One run of the [composition capture](../../../evidence/kernel-31.3.1/captures/fc8-pattern-compositions-2026-11-15/MANIFEST.sha256). -/
private def compositions : List (String × Capture) := [
  ("PatCrlfU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-compositions-2026-11-15/PatCrlfU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-compositions-2026-11-15/request-PatCrlfU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-compositions-2026-11-15/artifact-PatCrlfU.json" }),
  ("PatCompV",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-compositions-2026-11-15/PatCompV.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-compositions-2026-11-15/request-PatCompV.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-compositions-2026-11-15/artifact-PatCompV.json" }),
  ("PatDotU",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-compositions-2026-11-15/PatDotU.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-compositions-2026-11-15/request-PatDotU.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-compositions-2026-11-15/artifact-PatDotU.json" })]

/-- PatCrlfU is satisfiable: `a` CR CR LF `b` normalizes in one pass to `a` CR LF `b`, which matches, while
`a` CR LF `b` and `a` CR CR `b` do not; no other stored text normalizes to the pattern's one value, so this
is its only witness. PatCompV's generated rule fires `SetFlag` whenever a filled `Flag` other than 1 stands
beside a `V` matching `x.*`, `x` alone included, so validation alone accepts `ya` and `x` NEL, the dot
refusing NEL. PatDotU, line breaks refused, accepts PS as it does NEL, since only CR and LF draw the
line-break finding. Every row agrees with the Kernel's codes. -/
example : compositions.all (fun (_, c) => ((rows c).map (·.all fun (_, _, k, l) => k == l)) == some true) ∧
    compositions.map (fun (name, c) => (name, (accepted c).getD [])) =
      [("PatCrlfU", ["crcrlf"]), ("PatCompV", ["ya2", "xnel2"]), ("PatDotU", ["ps", "nel"])] := by
  native_decide

private def computation : Capture :=
  { model := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/PatComp.json"
    request := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/request-PatComp.json"
    artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/artifact-PatComp.json" }

/-- The pattern precondition decides the computed outcome: `xa` computes `Flag` and `ya` leaves it
uncomputed, Lean agreeing with both strategies, and with the stored rows' validation codes. -/
example : ComputeCapture.agreed computation.model computation.request computation.artifact &&
    ((rows computation).map (·.all fun (_, _, k, l) => k == l)) == some true := by
  native_decide

/-- One run of the [review capture](../../../evidence/kernel-31.3.1/captures/fc8-pattern-review-2026-11-15/MANIFEST.sha256). -/
private def review (model request artifact : String) : Capture := { model, request, artifact }

private def reviewOrder : Capture := review
  (include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-review-2026-11-15/PRevOrder.json")
  (include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-review-2026-11-15/request-PRevOrder.json")
  (include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-review-2026-11-15/artifact-PRevOrder.json")

private def reviewConditions : Capture := review
  (include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-review-2026-11-15/PRevCond.json")
  (include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-review-2026-11-15/request-PRevCond.json")
  (include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-review-2026-11-15/artifact-PRevCond.json")

private def reviewNumber : Capture := review
  (include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-review-2026-11-15/PatFvn.json")
  (include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-review-2026-11-15/request-PatFvn.json")
  (include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-review-2026-11-15/artifact-PatFvn.json")

/-- On these pairs one cell reports one formal finding, the charset ahead of the pattern ahead of the length bound:
`bbb` breaks `L`'s pattern `a+` and its length bound 2 and draws only the pattern finding, `aaa` only the
length finding, and three astral characters only the charset finding on each of `L`, `M` and `D`. Every
row agrees field by field. -/
example : (fieldAgreement reviewOrder).map (fun rs => (rs.all (·.2.1), (rs.map (·.2.2)).sum)) =
    some (true, 18) := by
  native_decide

/-- Pattern conditions read `\d`, `\s` and `\w` as ASCII classes and the dot as excluding all five line
terminators: the Arabic digits, the no-break space and `é` fire no condition, the vertical tab fires `\s`,
and `a.b` fails across each terminator and holds over `axb`. PatFvn's `+12`, `12.`, `1e1` and `1a` draw the
pattern finding and `012` passes. Every row agrees with the Kernel's codes. -/
example : [reviewConditions, reviewNumber].map (fun c =>
      (rows c).map fun rs => (rs.all fun (_, _, k, l) => k == l, rs.length)) =
    [some (true, 13), some (true, 5)] := by
  native_decide

/-- Java's own decision on each admission model's pattern source, as JDK 21's `Pattern.compile` answers:
the unclosed groups `(` and `(` followed by U+1F600 throw, and every other source compiles. The built-in
compiler would refuse Java-valid sources outside its fragment, which the declaration check reports as
invalid patterns, so it cannot separate the Kernel's invalid-pattern class from a host limit here. The
matcher is never run. -/
private def capturedJavaCompilation : StringPatternCompiler := fun source =>
  if source == "(" || source == "(" ++ toString (Char.ofNat 0x1F600) then .rejected else .compiled fun _ => true

private def retainedAdmission : String :=
  include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-review-2026-11-15/admission.json"

private def admissionModels : List (String × String) := [
  ("PAdm", include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/PAdm.json"),
  ("PAdm-AEmoji", include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/PAdm-AEmoji.json"),
  ("PAdm-AMax", include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/PAdm-AMax.json"),
  ("PAdm-AEmojiBad", include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/PAdm-AEmojiBad.json"),
  ("PAdm-ABad", include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/PAdm-ABad.json"),
  ("PAdm-AEmojiClass", include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/PAdm-AEmojiClass.json"),
  ("PAdm-AEmojiEsc", include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-controls-2026-11-14/PAdm-AEmojiEsc.json")]

/-- One retained case's notifications as `(label, element)` pairs. -/
private def retainedCase (name : String) : Option (List (String × String)) := do
  let json ← (Json.parse retainedAdmission).toOption
  let cases ← (json.getObjValAs? (Array Json) "cases").toOption
  let entry ← cases.find? fun c => (c.getObjValAs? String "case").toOption == some name
  let notifications ← (entry.getObjValAs? (Array Json) "notifications").toOption
  notifications.toList.mapM fun n => do
    pure ((← (n.getObjValAs? String "code").toOption), ← (n.getObjValAs? String "at").toOption)

/-- The declaration labels and elements Lean reports for one admission model under Java's decisions. -/
private def labels (model : String) : Option (List (String × String)) := do
  let json ← (parseModelJson model).toOption
  (fieldTypeDeclarationNotifications json capturedJavaCompilation).toOption

/-- Each admission model draws the Kernel's retained notifications, element by element: a supplementary
character in a declared pattern draws the field's repertoire notification and withholds the pattern class,
`U+10FFFF` and the uncompilable `(` before U+1F600 included; the unclosed `(` alone draws the
invalid-pattern class; the escape `\x{1F600}` is admitted. -/
example : admissionModels.all (fun (name, model) =>
      ((labels model).map sortPairs) == ((retainedCase name).map sortPairs)) ∧
    admissionModels.map (fun (name, _) => (name, ((retainedCase name).map List.length))) = [
      ("PAdm", some 5), ("PAdm-AEmoji", some 1), ("PAdm-AMax", some 1), ("PAdm-AEmojiBad", some 1),
      ("PAdm-ABad", some 1), ("PAdm-AEmojiClass", some 1), ("PAdm-AEmojiEsc", some 0)] := by
  native_decide

/-- The rules Lean's rule check refuses in one model, each as its name and Kernel class. -/
private def refusedRules (model request : String) : Option (List (String × Option String)) := do
  let dm ← ((parseModelJson model).bind (readModel ·)).toOption
  let world ← SampleAcceptanceCapture.requestWorld (← (Json.parse request).toOption)
  let language ← Language.ofCode? dm.conditionLanguage
  pure (dm.rules.filterMap fun rule => match checkValidationRule dm language rule world with
    | .ok _ => none
    | .error refusal => some (rule.name, refusal.kernelClass?))

/-- PatFvn's declared `[0-9]+` is what lets `FieldValueAsNumber` read its String: without the pattern the
Kernel's model check refuses `NotTwelve` with the number-conversion class, retained in the review
capture, so the declared pattern is fixed by admission rather than a removable member of the control's
explanation. -/
example :
    refusedRules
        (include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-review-2026-11-15/PatFvn.json")
        (include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-review-2026-11-15/request-PatFvn.json") =
      some [] ∧
    refusedRules
        (include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-review-2026-11-15/PatFvn-noPattern.json")
        (include_str "../../../evidence/kernel-31.3.1/captures/fc8-pattern-review-2026-11-15/request-PatFvn-noPattern.json") =
      some [("NotTwelve", some "MVK_NO_CONVERT_IN_NUMBER")] ∧
    retainedCase "PatFvn-noPattern" = some [("MVK_NO_CONVERT_IN_NUMBER", "/P/NotTwelve")] := by
  native_decide

/-! The [FC8b control capture](../../../docs/sources/fc8b-pattern-probes.md#src-fc8b-pattern-controls) gives each
family FC8b added to the reader a contradiction control over a required String `V` of a root `P`: `PbClassU`
declares `a\hb` against a rule demanding `a\Hb`, `PbFlagU` `a(?i)b` against one demanding a leading `A`,
`PbLookU` `(?=.*\d).{2}` against one demanding lowercase letters, `PbLoopU` `(?:^|a){2}` against one demanding
`a`, and `PbBackU` `(a|b)\1` against one demanding `ab` or `ba`; `PbCondU` declares no pattern and holds a
backreference, a lookahead and a scoped flag in condition literals. Each single removal, the declared pattern
included, accepts the row named for it. -/

private def fc8bControls : List (String × Capture) := [
  ("PbClassU", review (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/PbClassU.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/request-PbClassU.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/artifact-PbClassU.json")),
  ("PbClassU-without-Pattern", review (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/PbClassU-without-Pattern.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/request-PbClassU-without-Pattern.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/artifact-PbClassU-without-Pattern.json")),
  ("PbClassU-without-NeedNonSpace", review (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/PbClassU-without-NeedNonSpace.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/request-PbClassU-without-NeedNonSpace.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/artifact-PbClassU-without-NeedNonSpace.json")),
  ("PbClassU-without-ReqV", review (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/PbClassU-without-ReqV.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/request-PbClassU-without-ReqV.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/artifact-PbClassU-without-ReqV.json")),
  ("PbFlagU", review (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/PbFlagU.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/request-PbFlagU.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/artifact-PbFlagU.json")),
  ("PbFlagU-without-Pattern", review (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/PbFlagU-without-Pattern.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/request-PbFlagU-without-Pattern.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/artifact-PbFlagU-without-Pattern.json")),
  ("PbFlagU-without-NeedUpperA", review (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/PbFlagU-without-NeedUpperA.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/request-PbFlagU-without-NeedUpperA.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/artifact-PbFlagU-without-NeedUpperA.json")),
  ("PbFlagU-without-ReqV", review (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/PbFlagU-without-ReqV.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/request-PbFlagU-without-ReqV.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/artifact-PbFlagU-without-ReqV.json")),
  ("PbLookU", review (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/PbLookU.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/request-PbLookU.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/artifact-PbLookU.json")),
  ("PbLookU-without-Pattern", review (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/PbLookU-without-Pattern.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/request-PbLookU-without-Pattern.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/artifact-PbLookU-without-Pattern.json")),
  ("PbLookU-without-NeedLetters", review (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/PbLookU-without-NeedLetters.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/request-PbLookU-without-NeedLetters.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/artifact-PbLookU-without-NeedLetters.json")),
  ("PbLookU-without-ReqV", review (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/PbLookU-without-ReqV.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/request-PbLookU-without-ReqV.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/artifact-PbLookU-without-ReqV.json")),
  ("PbLoopU", review (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/PbLoopU.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/request-PbLoopU.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/artifact-PbLoopU.json")),
  ("PbLoopU-without-Pattern", review (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/PbLoopU-without-Pattern.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/request-PbLoopU-without-Pattern.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/artifact-PbLoopU-without-Pattern.json")),
  ("PbLoopU-without-NeedOneA", review (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/PbLoopU-without-NeedOneA.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/request-PbLoopU-without-NeedOneA.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/artifact-PbLoopU-without-NeedOneA.json")),
  ("PbLoopU-without-ReqV", review (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/PbLoopU-without-ReqV.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/request-PbLoopU-without-ReqV.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/artifact-PbLoopU-without-ReqV.json")),
  ("PbBackU", review (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/PbBackU.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/request-PbBackU.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/artifact-PbBackU.json")),
  ("PbBackU-without-Pattern", review (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/PbBackU-without-Pattern.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/request-PbBackU-without-Pattern.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/artifact-PbBackU-without-Pattern.json")),
  ("PbBackU-without-NeedMixed", review (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/PbBackU-without-NeedMixed.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/request-PbBackU-without-NeedMixed.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/artifact-PbBackU-without-NeedMixed.json")),
  ("PbBackU-without-ReqV", review (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/PbBackU-without-ReqV.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/request-PbBackU-without-ReqV.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/artifact-PbBackU-without-ReqV.json")),
  ("PbCondU", review (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/PbCondU.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/request-PbCondU.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/artifact-PbCondU.json")),
  ("PbCondU-without-NeedDouble", review (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/PbCondU-without-NeedDouble.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/request-PbCondU-without-NeedDouble.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/artifact-PbCondU-without-NeedDouble.json")),
  ("PbCondU-without-NeedA", review (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/PbCondU-without-NeedA.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/request-PbCondU-without-NeedA.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/artifact-PbCondU-without-NeedA.json")),
  ("PbCondU-without-NoA", review (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/PbCondU-without-NoA.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/request-PbCondU-without-NoA.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/artifact-PbCondU-without-NoA.json")),
  ("PbCondU-without-ReqV", review (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/PbCondU-without-ReqV.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/request-PbCondU-without-ReqV.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/fc8b-pattern-controls-2026-12-04/artifact-PbCondU-without-ReqV.json"))]

/-- Whether the Kernel's codes reject every row of `name`. -/
private def rejectsAll (name : String) : Bool :=
  ((fc8bControls.lookup name).bind codeRows).any (·.all fun entry => !entry.2.1.isEmpty)

/-- Whether the Kernel accepts `name`'s row `row`. -/
private def acceptsRow (name row : String) : Bool :=
  ((fc8bControls.lookup name).bind codeRows).any (·.any fun entry => entry.1 == row && entry.2.1.isEmpty)

/-- Lean's codes equal the Kernel's on every row of the FC8b control capture. -/
example : fc8bControls.all (fun entry => (codeRows entry.2).any (·.all fun row => row.2.1 == row.2.2)) := by
  native_decide

/-- Each control rejects every row, and each model without one member accepts that member's row. -/
example : ["PbClassU", "PbFlagU", "PbLookU", "PbLoopU", "PbBackU", "PbCondU"].all fun control =>
    let dropped := (fc8bControls.map (·.1)).filterMap fun name =>
      (name.dropPrefix? (control ++ "-without-")).map (·.toString)
    !dropped.isEmpty && rejectsAll control &&
      dropped.all fun member => acceptsRow (control ++ "-without-" ++ member) ("for" ++ member) := by
  native_decide

/-- Full validation agrees with `sampleAcceptance` on every row. -/
example : fc8bControls.all fun entry => (SampleAcceptanceCapture.agreed entry.2.model entry.2.request
    entry.2.artifact).isSome := by
  native_decide

end A12Kernel.Dm.PatternControlLocks
