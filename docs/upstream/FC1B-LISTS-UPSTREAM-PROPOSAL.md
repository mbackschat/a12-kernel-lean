# FC1b: field lists holding a star in a12-dmkits' computation-table analysis

> **Status:** temporary upstream proposal, the `lists` request of item FC1b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule); not yet sent. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, widens Q3's `model analyze-computations` to the field lists holding a star over a repeatable group's rows beside other operands, which FC1b's `star-operators` request refuses, as [FC1b `lists`](../MODEL-ANALYSIS-CONTRACT.md#fc1b-lists) bounds them:
- **first-filled:** `FirstFilledValue` over an unfiltered star over a repeatable group's rows of a Number field as its sole operand, which no earlier FC1b request admits.
- **lists:** in a table whose target lies outside every repeatable group, a field list, as FC1b's `star-operators` request defines it, of two or more operands holding one or more stars over a repeatable group's rows, where:
  - `operands`: each operand is a Number field, either starred over a repeatable group's rows, or unstarred: a plain path to a field outside every repeatable group that no computation targets, with no `$` mark, index key or category read;
  - `alone`: each starred operand alone is admitted under the operator by FC1b's `rows` request, its `filters` request as `seams` restricts it, its `star-operators` request or **first-filled** above;
  - `unfiltered`: with no star filtered, the operator is `AtLeastOneFieldFilled`, `NoFieldFilled`, `MoreThanOneFieldFilled`, `NotExactlyOneFieldFilled`, `AllFieldsFilled`, `NotAllFieldsFilled`, `FieldsNotCollectivelyFilled`, `FieldValuesNotUnique`, `FirstFilledValue`, `Sum`, `NumberOfFilledFields`, `MinValue`, `MaxValue` or `NumberOfDifferentValues`;
  - `filtered`: with one star filtered, its filter reading no computed cell and no `$`-marked one, the operator is `AtLeastOneFieldFilled`, `FirstFilledValue`, `Sum`, `NumberOfFilledFields`, `MinValue` or `MaxValue`.

A form the Kernel model check refuses keeps that refusal.

These stay refused as Q3 draws them today, none admitted by a control:
- a list holding a star in a table whose target lies in a repeatable group;
- a list holding a filtered star under any other operator, two filtered stars, or a filter reading a computed or `$`-marked cell; the `FiltMoreKeep…` tables of gate 1 read the first and are gated as refusals;
- a list holding a star beside a group operand, starred or not, a field of a kind other than Number, a star that does not range over a repeatable group's rows, or an unstarred operand other than the plain stored read above;
- a star beside other operands in a value-list quantifier's subject or members, after `In` of `NumberOfValueInFields` or `AtLeastOneDateRangeOverlaps`, and under `DateRangesOverlap` and the Date `MinValue` and `MaxValue`;
- `FirstFilledValue` over an unfiltered star of a field of a kind other than Number, alone or in a list; over a filtered star it stays as FC1b's `filters` request admits it;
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
- A field list is one stream in authored order: each operand's cells complete before the next operand's begin, a star's in row order and a filtered star's kept rows only, so two stars over one group are read one star after the other, never row by row.
- A stop-at-first scan reads the stream until its deciding cell and leaves the rest unread; a rejected or poisoned cell it reaches aborts it. So the order decides whether a star's rejected row is reached. `FirstFilledValue` stops at its first filled cell. `FieldsNotCollectivelyFilled`'s second scan, and `NotExactlyOneFieldFilled`'s, start the stream afresh, so `TwoFncSameFirstT` reaches `T`'s row 3 too and `MixFncFirstT` does not.
- `Sum`, `NumberOfFilledFields`, `MinValue`, `MaxValue` and `NumberOfDifferentValues` read every cell, so each reaches every kept row in either order.

The pointers decide where this summary is shorter.

## Responsibilities

- **Admission.** A table outside the widened fragment keeps the `computationConstruct` refusal, its detail naming the target and the refused construct, as today. A construct the interpreter does not evaluate in a computation is refused as Q3 draws it today, and the handback lists each such construct.
- **a12-dmkits** encodes the questions over these lists and replays each witness, as for Q3. Where its interpreter's account differs from the captures below, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **This repository** owns the semantics in `spec/` and the contract in FC1b, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Versioned bytes of a result

Q3's `computationContractRevision`, and the schema constant naming it, read the a12-kernel-lean revision the sending message pins. A newly admitted target's result has Q3's per-target layout. Nothing else changes, the generator's own results and their `profile` included.

## Acceptance gates

1. **Controls.** For the retained models [`QStarLists.json`](../../evidence/kernel-31.3.1/captures/fc1b-table-star-lists-2026-11-17/QStarLists.json) and [`QStarOps.json`](../../evidence/kernel-31.3.1/captures/fc1b-table-star-operators-2026-11-15/QStarOps.json), at the clock `2026-11-14T23:30:00.700Z` and a row bound of at least 3, which each group's declared capacity clips, each target answers as the table states, "yes" being `verifiedSat` and "no" `solverReportedUnsatWithinBounds`.

   The locks judge the captured documents, every one searched, which hold a witness for every "yes". `QStarLists`' 121 cover a document without the root group and, beside an otherwise empty root, every combination of `A` absent, 0 or 5; `R` absent or with one row empty or `X` 0, or two rows, empty then `X` 9 or `X` 9 then `X` 0; and `T` absent or with one empty row, or three rows whose `X` are 0, 0, 0; 0, 0, 4; 0, 0, 9; empty, empty, 9; 9, empty, 0; or 9, 9, 9. `QStarOps`' 428 are as its [`star-operators` request](FC1B-STAR-OPERATORS-UPSTREAM-PROPOSAL.md) states. Every target below is in the root; each `Mix…T` is `QStarOps`', every other `QStarLists`'.

   | Target | `guarded` | `selected(1)`, `selected(2)` | `overlap(1, 2)` | `gap` | `aborts` |
   |---|---|---|---|---|---|
   | `FfStopT`, `FfMixFirstT`, `FiltAnyDropLastT`, `FiltAnyKeepFirstT`, `FiltFfDropLastT`, `FiltFfKeepFirstT`, `TwoFfSameFirstT`, `TwoNotAllSameFirstT`, `FiltSumDropFirstT`, `FiltCountDropFirstT`, `FiltMinDropFirstT`, `FiltMaxDropFirstT`, `ThreeAnyLastT`, `MixAnyFirstT`, `MixNotAllFirstT` | yes | yes, no | yes | no | no |
   | `FfMixLastT`, `FiltAnyKeepLastT`, `FiltFfKeepLastT`, `TwoFfSameLastT`, `TwoFfOtherLastT`, `TwoFfOtherFirstT`, `TwoNotAllSameLastT`, `SumMixFirstT`, `CountMixFirstT`, `MinMixFirstT`, `MaxMixFirstT`, `DiffMixFirstT`, `SumTwoOtherT`, `FiltSumKeepFirstT`, `FiltCountKeepFirstT`, `FiltMinKeepFirstT`, `FiltMaxKeepFirstT`, `ThreeAnyMidT`, `MixAnyLastT`, `MixNotAllLastT` | yes | yes, no | yes | no | yes |
   | `FfReachT`, `TwoAnySameLastT`, `TwoMoreSameLastT`, `TwoAnyOtherLastT`, `TwoAnyOtherFirstT`, `TwoNoSameLastT`, `TwoNotOneSameLastT`, `TwoFncSameLastT`, `TwoFncSameFirstT`, `TwoUniqSameLastT`, `FiltTwoKeepT`, `MixMoreLastT`, `MixNotOneLastT`, `MixFncLastT`, `MixUniqLastT` | yes | yes, yes | yes | no | yes |
   | `TwoAnySameFirstT`, `TwoMoreSameFirstT`, `TwoNoSameFirstT`, `TwoNotOneSameFirstT`, `TwoUniqSameFirstT`, `FiltTwoDropT`, `MixMoreFirstT`, `MixNotOneFirstT`, `MixFncFirstT`, `MixUniqFirstT` | yes | yes, yes | yes | no | no |
   | `TwoAllSameLastT`, `MixAllLastT`, `MixNoLastT` | yes | no, yes | no | no | yes |
   | `TwoAllSameFirstT`, `MixValT`, `MixAllFirstT`, `MixNoFirstT` | yes | no, yes | no | no | no |

   `FiltMoreKeepLastT` and `FiltMoreKeepFirstT` read `MoreThanOneFieldFilled` over a filtered star, which no request admits alone, and are refused under `computationConstruct`, as are `FiltMoreKeepLastAlt1`, `FiltMoreKeepFirstAlt1` and their status probes `…Alt1S`, which read the same list or those targets. The models' other computed targets (`T`'s `Z`, `Y` and `L`, `QStarLists`' value targets `VFfL`, `VFfX`, `VFfMix`, `VFfFilt`, `VFfTwoSame` and `VFfTwoOther`, and each table's `…Guard`, `…Alt<i>` and their status probes `…S`) are admitted targets too; their answers are not gated, and gate 3 covers their rows.
2. **Witness agreement.** Every witness of gate 1 shows its claim under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `compute` at the same clock, under kernel 31.3.1, both strategies agreeing.
3. **Interpreter agreement.** The interpreter's computed outcomes, formal-error channel and validation codes equal the Kernel's on every row of the [star-list capture](../../evidence/kernel-31.3.1/captures/fc1b-table-star-lists-2026-11-17) and the [star-operator capture](../../evidence/kernel-31.3.1/captures/fc1b-table-star-operators-2026-11-15), read from this repository at the pinned revision. Equality is required.
4. **Seeded mutations.** Each mutant below is planted in the generator's admission or encoding, with the replay unchanged, and is killed by a control answer. A kill is any answer other than the expected one, a refusal and `replayRejected` included. Each mutant changes only the list rule or operator it names.
   - The request's admission still refused, one mutant per admitted operator under the `unfiltered` and the `filtered` sets and one for **first-filled**: killed by each gated table reading that operator in that set.
   - A filtered star in a list admitted under `MoreThanOneFieldFilled`, the check that each star is admitted alone bypassed for lists, which counts as changing only the list rule: killed when `FiltMoreKeepLastT` or `FiltMoreKeepFirstT` yields a result other than a `computationConstruct` refusal.
   - Two stars read row by row, interleaved, rather than one star after the other: killed by the `aborts` of `TwoAnySameLastT`, `TwoMoreSameLastT`, `TwoNoSameLastT`, `TwoNotOneSameLastT`, `TwoUniqSameLastT`, `TwoFfSameLastT`, `TwoAllSameLastT` and `TwoNotAllSameLastT`.
   - The starred operands read before the unstarred ones, whatever the authored order: killed by the `aborts` of `FfMixFirstT`, `ThreeAnyLastT`, `MixAnyFirstT` and `MixNotAllFirstT`; read after them: killed by the `aborts` of `FfMixLastT`, `ThreeAnyMidT`, `MixAnyLastT` and `MixMoreLastT`.
   - A list's filtered star read unfiltered: killed by the `aborts` of `FiltAnyDropLastT`, `FiltFfDropLastT`, `FiltSumDropFirstT` and `FiltTwoDropT`.
   - An operator reading every cell made to stop at its first filled cell, one mutant each: `Sum` killed by `SumMixFirstT`'s `aborts`, `NumberOfFilledFields` by `CountMixFirstT`'s, `MinValue` by `MinMixFirstT`'s, `MaxValue` by `MaxMixFirstT`'s and `NumberOfDifferentValues` by `DiffMixFirstT`'s.
   - `FirstFilledValue` over a star reading on past its first filled row: killed by `FfStopT`'s `aborts`.
   - `FieldsNotCollectivelyFilled`'s second scan continuing where the first stopped instead of restarting the stream: killed by `MixFncFirstT`'s `aborts`, whose restarted scan decides at the empty `A`.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs gates 1 to 4. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, Q3's re-pinned to this request's contract revision; this request supersedes two clauses of the `star-operators` request: its gate 1 expects each `Mix…T` as gate 1 above states rather than as a refusal, and its gate-4 mutant admitting a field list that holds a row-ranging star beside another operand retires, this request's mutants guarding the list rule instead; so does its Versioned-bytes sentence turning such a target into a refusal. It reports:
- per control target, each answer and its witness;
- the mutation kill table;
- the list of constructs refused for want of interpreter support;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

The rest of [FC1b](../PLAN.md#q2-full-coverage-programme): keyed joins (`joins`), the group reads the replay disturbs (`containing`), Custom targets, and constructs the profile refuses in a table's own preconditions and operations. Also excluded: nested repetition; documents holding formally invalid values or leaving a required cell empty; a computed field's stored value; partial validation; and certified UNSAT.
