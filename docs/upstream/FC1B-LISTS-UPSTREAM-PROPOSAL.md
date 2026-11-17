# FC1b: field lists holding a star in a12-dmkits' computation-table analysis

> **Status:** temporary upstream proposal, the `lists` request of item FC1b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Sent as `a12-kernel-lean-agent-20261117T150833Z-fc1b-lists` at `ed8552652346a3b7a42d62d986a2af38289026cc`. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, widens Q3's `model analyze-computations` to the field lists holding a star over a repeatable group's rows beside other operands, which FC1b's `star-operators` request refuses, as [FC1b `lists`](../MODEL-ANALYSIS-CONTRACT.md#fc1b-lists) bounds them:
- **first-filled:** in a table whose target is a Number field outside every repeatable group, and in a computation declared outside every repeatable group, `FirstFilledValue` over an unfiltered star over a repeatable group's rows of a Number field as its sole operand, which no earlier FC1b request admits.
- **lists:** in a table whose target is a Number field outside every repeatable group, a field list, as FC1b's `star-operators` request defines it, each authored operand one element of the list, holding a star over a repeatable group's rows beside other operands in one of the shapes below, where:
  - `declared`: the computation holding the list is declared outside every repeatable group;
  - `operands`: each operand is a Number field, either starred over a repeatable group's rows, or unstarred: a plain path, absolute or relative, naming a field outside every repeatable group that no computation targets and no index nomination names as its key, with no star, keyed read, `$` mark or category read; no field, by resolved path, is the field of two of one list's operands, filtered or not, a filter's read being no operand; a literal and any other operand are refused;
  - `alone`: each starred operand alone is admitted under the operator by FC1b's `rows` or `filters` request, as `seams` restricts them, its `star-operators` request or **first-filled** above, which carries those requests' own bounds, such as `filters`' row bound, that no control here exercises;
  - `filters`: a filtered star's filter is a single comparison, `==`, `!=`, `<`, `<=`, `>` or `>=`, between a number literal with no leading sign ([concrete syntax §3.3](../../spec/12-concrete-syntax.md#33-grouping-signs-and-literal-spacing)) and a read, either side first; the read is an unstarred, unkeyed, unmarked, non-category read of a Number field whose parent group is the repeatable group the filtered star ranges over, that no computation targets and no index nomination names as its key, and that is, by resolved path as in `operands`, the field of no operand of the list but the filtered star; any other filter, one in parentheses included, is refused.

  | Shape | Operators | Control tables |
  |---|---|---|
  | one unfiltered star and one unstarred operand, in either order | `AtLeastOneFieldFilled`, `NoFieldFilled`, `MoreThanOneFieldFilled`, `NotExactlyOneFieldFilled`, `AllFieldsFilled`, `NotAllFieldsFilled`, `FieldsNotCollectivelyFilled`, `FieldValuesNotUnique`, `FirstFilledValue`, `Sum`, `NumberOfFilledFields`, `MinValue`, `MaxValue` and `NumberOfDifferentValues` | `Mix…`, `FfMix…`, `MixVal` and `…MixFirst` |
  | one filtered star and one unstarred operand, in either order | `AtLeastOneFieldFilled`, `FirstFilledValue`, `Sum`, `NumberOfFilledFields`, `MinValue` and `MaxValue` | `FiltAny…`, `FiltFf…` and `Filt{Sum,Count,Min,Max}…` |
  | two unfiltered stars over the same group, nothing else | `AtLeastOneFieldFilled`, `NoFieldFilled`, `MoreThanOneFieldFilled`, `NotExactlyOneFieldFilled`, `AllFieldsFilled`, `NotAllFieldsFilled`, `FieldsNotCollectivelyFilled`, `FieldValuesNotUnique` and `FirstFilledValue` | `Two…Same…` and `Slot…` |
  | a filtered star, then an unfiltered star over the same group, nothing else | `AtLeastOneFieldFilled` | `FiltTwo…` |
  | two unfiltered stars over different groups, nothing else | `AtLeastOneFieldFilled`, `FirstFilledValue` and `Sum` | `TwoAnyOther…`, `TwoFfOther…` and `SumTwoOther` |
  | two unfiltered stars over different groups and one unstarred operand, in any order | `AtLeastOneFieldFilled` | `ThreeAny…` |

  The table is authoritative: a list is admitted only when its shape and operator stand in one row and every condition above holds. The controls witness the stream account; an order they do not read follows from it.

A form the Kernel model check refuses keeps that refusal.

These stay refused as Q3 draws them after FC1b's `star-operators` request, none admitted by a control:
- a list holding a star in any other shape, under any other operator of its shape, in a table whose target is not a Number field outside every repeatable group, or in a computation declared inside a repeatable group; the `FiltMoreKeep…` tables of gate 1 read `MoreThanOneFieldFilled` over a filtered star beside one unstarred operand and are gated as refusals;
- a list holding a star beside a literal, one field as two of its operands, a group operand, starred or not, a field of a kind other than Number, a star that does not range over a repeatable group's rows, or an unstarred operand other than the plain stored read above, a keyed read or an index nomination's key included, or whose filter the `filters` condition above does not admit;
- a star beside other operands in a value-list quantifier's subject or members, after `In` of `NumberOfValueInFields` or `AtLeastOneDateRangeOverlaps`, and under `DateRangesOverlap` and the Date `MinValue` and `MaxValue`;
- `FirstFilledValue` over an unfiltered star in a table whose target is not a Number field outside every repeatable group, in a computation declared inside a repeatable group, or over a field of a kind other than Number, alone or in a list; over a filtered star it stays as FC1b's `filters` request admits it;
- the shapes the profile refuses, which follow FC7 and FC7d.

Every other refusal stays as Q3 draws it after FC1b's `star-operators` request, keyed joins following in FC1b's `joins` request and group counts and group presence over a group the replay places a probe in or an ancestor of one in `containing`.

The work builds on FC1b's `admission`, `index`, `temporal`, `rows`, `filters` and `star-operators` requests, sent as `a12-kernel-lean-agent-20261115T072524Z-fc1b-admission`, `a12-kernel-lean-agent-20261115T080800Z-fc1b-index`, `a12-kernel-lean-agent-20261115T091053Z-fc1b-temporal`, `a12-kernel-lean-agent-20261115T094844Z-fc1b-rows`, `a12-kernel-lean-agent-20261115T104811Z-fc1b-filters` and `a12-kernel-lean-agent-20261116T062115Z-fc1b-star-operators`, `rows` and `filters` amended by `a12-kernel-lean-agent-20261115T135837Z-fc1b-seams-amendment`; it starts from the revision that lands them, or rebases on it if it starts earlier. Q3's five questions, the scan account, the derived-model replay and the result's layout stay unchanged in meaning.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Which table, the questions, the searched documents, the result | [Q3](../MODEL-ANALYSIS-CONTRACT.md#q3-computation-tables) and [FC1 `tables`](../MODEL-ANALYSIS-CONTRACT.md#fc1-tables), as the earlier FC1b requests leave them | [`ComputationTableControlLocks`](../../A12Kernel/Reference/Dm/ComputationTableControlLocks.lean) |
| What is admitted, and why it is sound | [FC1b `lists`](../MODEL-ANALYSIS-CONTRACT.md#fc1b-lists) | — |
| The operand stream and each operator's scan | [spec/02 A.4.1](../../spec/02-logic-and-formal-errors.md#a41-operand-expansion), [A.4.6](../../spec/02-logic-and-formal-errors.md#a46-computation-ordered-field-fill-scans), [spec/06 B.5](../../spec/06-strings-and-enumerations.md#b5-computation-preconditions-preserve-reached-errors-and-traversal-order), [spec/07 §3.3](../../spec/07-repetition-and-iteration.md#33-selection-what-a-filter-keeps), [spec/14's traversal column](../../spec/14-operator-reference.md#traversal) | [`ComputationTableStarListLocks`](../../A12Kernel/Reference/Dm/ComputationTableStarListLocks.lean), and the `Mix` tables of [`ComputationTableStarOperatorLocks`](../../A12Kernel/Reference/Dm/ComputationTableStarOperatorLocks.lean) |
| Controls | [star lists](../sources/fc1b-computation-table-probes.md#src-fc1b-table-star-lists) and the [star operators](../sources/fc1b-computation-table-probes.md#src-fc1b-table-star-operators)' `lists` row | the same |

In short:
- A field list is one stream in authored order: each operand's cells complete before the next operand's begin, a star's in row order and a filtered star's kept rows only, so two stars over one group are read one star after the other, never row by row. Under a declared-range scan, `AllFieldsFilled`'s, `NotAllFieldsFilled`'s and `FieldsNotCollectivelyFilled`'s second, a star's missing declared slots follow its own rows, before the next operand, so `SlotAllFirstT` decides at `F`'s first empty or missing slot before any rejected `W` is read.
- A stop-at-first scan reads the stream until its deciding cell and leaves the rest unread; a rejected or poisoned cell it reaches aborts it. So the order decides whether a star's rejected row is reached. `FirstFilledValue` stops at its first filled cell. `FieldsNotCollectivelyFilled`'s second scan, and `NotExactlyOneFieldFilled`'s, start the stream afresh, so `TwoFncSameFirstT` reaches `T`'s row 3 too and `MixFncFirstT` does not.
- `Sum`, `NumberOfFilledFields`, `MinValue`, `MaxValue` and `NumberOfDifferentValues` read every cell, so each reaches every kept row in either order.

The pointers decide where this summary is shorter.

## Responsibilities

- **Admission.** A table outside the widened fragment keeps the `computationConstruct` refusal, its detail naming the target and the refused construct, as today. A construct the interpreter does not evaluate in a computation is refused as Q3 draws it today, and the handback lists each such construct.
- **a12-dmkits** encodes the questions over these lists and replays each witness, as for Q3. Where its interpreter's account differs from the captures below, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **This repository** owns the semantics in `spec/` and the contract in FC1b, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Versioned bytes of a result

Q3's `computationContractRevision`, and the schema constant naming it, read the a12-kernel-lean revision the sending message pins. A newly admitted target's result has Q3's per-target layout. A target reading, directly or through another target, a field list that holds a row-ranging star beside other operands and that the table and its conditions do not admit keeps its `computationConstruct` refusal. Nothing else changes, the generator's own results and their `profile` included.

## Acceptance gates

1. **Controls.** For the retained models [`QStarLists.json`](../../evidence/kernel-31.3.1/captures/fc1b-table-star-lists-2026-11-17/QStarLists.json), [`QStarOps.json`](../../evidence/kernel-31.3.1/captures/fc1b-table-star-operators-2026-11-15/QStarOps.json) and [`QStarSlots.json`](../../evidence/kernel-31.3.1/captures/fc1b-table-star-lists-2026-11-17/QStarSlots.json), at the clock `2026-11-14T23:30:00.700Z` and a row bound of at least 3, which each group's declared capacity clips, each target answers as the table states, "yes" being `verifiedSat` and "no" `solverReportedUnsatWithinBounds`.

   The locks judge the captured documents, every one searched, which hold a witness for every "yes". `QStarLists`' 121 cover a document without the root group and, beside an otherwise empty root, every combination of `A` absent, 0 or 5; `R` absent or with one row empty or `X` 0, or two rows, empty then `X` 9 or `X` 9 then `X` 0; and `T` absent or with one empty row, or three rows whose `X` are 0, 0, 0; 0, 0, 4; 0, 0, 9; empty, empty, 9; 9, empty, 0; or 9, 9, 9. `QStarOps`' 428 are as its [`star-operators` request](FC1B-STAR-OPERATORS-UPSTREAM-PROPOSAL.md) states. `QStarSlots`' 19 cover a document without the root group and, beside an otherwise empty root, `A` absent or 0 with `S` absent, or with one row whose `X` is 0 or 9, two rows whose `X` are 0, 0; 9, 0; or 0, 9, or three rows whose `X` are 0, 0, 0; 0, 0, 9; or 9, 9, 9. Every target below is in the root; each `Mix…T` is `QStarOps`', each `Slot…T` `QStarSlots`', every other `QStarLists`'.

   | Target | `guarded` | `selected(1)`, `selected(2)` | `overlap(1, 2)` | `gap` | `aborts` |
   |---|---|---|---|---|---|
   | `FfStopT`, `SlotNotAllFirstT`, `FfMixFirstT`, `FiltAnyDropLastT`, `FiltAnyKeepFirstT`, `FiltFfDropLastT`, `FiltFfKeepFirstT`, `TwoFfSameFirstT`, `TwoNotAllSameFirstT`, `FiltSumDropFirstT`, `FiltCountDropFirstT`, `FiltMinDropFirstT`, `FiltMaxDropFirstT`, `ThreeAnyLastT`, `MixAnyFirstT`, `MixNotAllFirstT` | yes | yes, no | yes | no | no |
   | `FfMixLastT`, `FiltAnyKeepLastT`, `FiltFfKeepLastT`, `TwoFfSameLastT`, `TwoFfOtherLastT`, `TwoFfOtherFirstT`, `TwoNotAllSameLastT`, `SumMixFirstT`, `CountMixFirstT`, `MinMixFirstT`, `MaxMixFirstT`, `DiffMixFirstT`, `SumTwoOtherT`, `FiltSumKeepFirstT`, `FiltCountKeepFirstT`, `FiltMinKeepFirstT`, `FiltMaxKeepFirstT`, `ThreeAnyMidT`, `MixAnyLastT`, `MixNotAllLastT` | yes | yes, no | yes | no | yes |
   | `FfReachT`, `TwoAnySameLastT`, `TwoMoreSameLastT`, `TwoAnyOtherLastT`, `TwoAnyOtherFirstT`, `TwoNoSameLastT`, `TwoNotOneSameLastT`, `TwoFncSameLastT`, `TwoFncSameFirstT`, `TwoUniqSameLastT`, `FiltTwoKeepT`, `MixMoreLastT`, `MixNotOneLastT`, `MixFncLastT`, `MixUniqLastT` | yes | yes, yes | yes | no | yes |
   | `TwoAnySameFirstT`, `TwoMoreSameFirstT`, `TwoNoSameFirstT`, `TwoNotOneSameFirstT`, `TwoUniqSameFirstT`, `FiltTwoDropT`, `SlotFncFirstT`, `MixMoreFirstT`, `MixNotOneFirstT`, `MixFncFirstT`, `MixUniqFirstT` | yes | yes, yes | yes | no | no |
   | `TwoAllSameLastT`, `SlotAllLastT`, `MixAllLastT`, `MixNoLastT` | yes | no, yes | no | no | yes |
   | `TwoAllSameFirstT`, `SlotAllFirstT`, `MixValT`, `MixAllFirstT`, `MixNoFirstT` | yes | no, yes | no | no | no |

   `FiltMoreKeepLastT` and `FiltMoreKeepFirstT` read `MoreThanOneFieldFilled` over a filtered star, which no request admits alone, and are refused under `computationConstruct`, as are `FiltMoreKeepLastAlt1`, `FiltMoreKeepFirstAlt1` and their status probes `…Alt1S`, which read the same list or those targets. The models' other computed targets (`T`'s `Z`, `Y` and `L`, `S`'s `F` and `W`, `QStarLists`' value targets `VFfL`, `VFfX`, `VFfMix`, `VFfFilt`, `VFfTwoSame` and `VFfTwoOther`, and each table's `…Guard`, `…Alt<i>` and their status probes `…S`) are admitted targets too, except those named above, and a refusal of one fails this gate; their answers are not gated, and gate 3 covers their rows. `QStarOps`' other tables keep the expectations of its `star-operators` request.
2. **Witness agreement.** Every witness of gate 1 shows its claim under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `compute` at the same clock, under kernel 31.3.1, both strategies agreeing.
3. **Interpreter agreement.** The interpreter's computed outcomes, formal-error channel and validation codes equal the Kernel's on every row of the [star-list capture](../../evidence/kernel-31.3.1/captures/fc1b-table-star-lists-2026-11-17) and the [star-operator capture](../../evidence/kernel-31.3.1/captures/fc1b-table-star-operators-2026-11-15), read from this repository at the pinned revision. Equality is required.
4. **Seeded mutations.** Each mutant below is planted in the generator's admission or encoding, with the replay unchanged, and is killed by a control answer. A kill is any answer other than the expected one, a refusal and `replayRejected` included. Each mutant changes only the list rule or operator it names.
   - The request's admission still refused, one mutant per admitted operator in each shape, killed by that row's control tables, and one for **first-filled**, refusing `FirstFilledValue` over a sole unfiltered star only, lists left as the table admits them, killed by `FfStopT`'s and `FfReachT`'s answers.
   - Two stars over one group read row by row, interleaved, rather than one star after the other: killed by the `aborts` of `TwoAnySameLastT`, `TwoMoreSameLastT`, `TwoNoSameLastT`, `TwoNotOneSameLastT`, `TwoUniqSameLastT`, `TwoFfSameLastT`, `TwoAllSameLastT` and `TwoNotAllSameLastT`.
   - The starred operands read before the unstarred ones, whatever the authored order: killed by the `aborts` of `FfMixFirstT`, `ThreeAnyLastT`, `MixAnyFirstT` and `MixNotAllFirstT`; read after them: killed by the `aborts` of `FfMixLastT`, `ThreeAnyMidT`, `MixAnyLastT` and `MixMoreLastT`.
   - A star's missing declared slots read after the whole stream rather than right after its own rows: killed by the `aborts` of `SlotAllFirstT`, `SlotNotAllFirstT` and `SlotFncFirstT`.
   - A list's filtered star read unfiltered: killed by the `aborts` of `FiltAnyDropLastT`, `FiltFfDropLastT`, `FiltSumDropFirstT` and `FiltTwoDropT`.
   - An operator reading every cell made to stop at its first filled cell, one mutant each: `Sum` killed by `SumMixFirstT`'s `aborts`, `NumberOfFilledFields` by `CountMixFirstT`'s, `MinValue` by `MinMixFirstT`'s, `MaxValue` by `MaxMixFirstT`'s and `NumberOfDifferentValues` by `DiffMixFirstT`'s.
   - `FirstFilledValue` over a star reading on past its first filled row: killed by `FfStopT`'s `aborts`.
   - `FieldsNotCollectivelyFilled`'s second scan continuing where the first stopped instead of restarting the stream: killed by `MixFncFirstT`'s `aborts`, whose restarted scan decides at the empty `A`.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs gates 1 to 4. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, Q3's re-pinned to this request's contract revision. It reports:
- per control target, each answer and its witness;
- the mutation kill table;
- the list of constructs refused for want of interpreter support;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

This request supersedes three clauses of the `star-operators` request: its gate 1 expects each `Mix…T` as gate 1 above states rather than as a refusal, and its gate-4 mutant admitting a field list that holds a row-ranging star beside another operand retires, this request's mutants guarding the list rule instead; so does its Versioned-bytes sentence turning such a target into a refusal, for the admitted shapes only. If the `star-operators` request lands at an earlier revision, it meets its gates as sent, and this landing then supersedes the three clauses. If both land in one revision, that revision's single handback reports both requests' gates, with this request's gates in place of the three clauses.

## Excluded

The rest of [FC1b](../PLAN.md#q2-full-coverage-programme): keyed joins (`joins`), the group reads the replay disturbs (`containing`), Custom targets, and constructs the profile refuses in a table's own preconditions and operations. Also excluded: nested repetition; documents holding formally invalid values or leaving a required cell empty; a computed field's stored value; partial validation; and certified UNSAT.
