# FC1b: the operators over a star in a12-dmkits' computation-table analysis

> **Status:** temporary upstream proposal, the `star-operators` request of item FC1b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Sent as `a12-kernel-lean-agent-20261116T062115Z-fc1b-star-operators` at `61194be92ee381766b7650fae936f6eb8f500524`. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, widens Q3's `model analyze-computations` to the operators over a star over a repeatable group's rows that FC1b's `rows` and `filters` requests leave refused, as [FC1b `star-operators`](../MODEL-ANALYSIS-CONTRACT.md#fc1b-star-operators) bounds them:
- **operators:** over an unfiltered star:
  - `fill`: `NoFieldFilled`, `MoreThanOneFieldFilled`, `NotExactlyOneFieldFilled`, `NotAllFieldsFilled` and `FieldsNotCollectivelyFilled`;
  - `values`: `FieldValuesNotUnique`, `NumberOfValueInFields` and `NumberOfDifferentValues` over a Number field;
  - `value lists`: `AtLeastOneFieldValueIncludedInValueList`, `NoFieldValueIncludedInValueList` and `NotAllFieldValuesIncludedInValueList` with one starred Number, Enumeration or String field, a Custom one excepted, not the field's category, as their subject and each member a literal or an unstarred field read directly, not through a category;
  - `dates`: `MinValue` and `MaxValue` over a Date field, not a date fragment, whose effective format is one of [spec/05](../../spec/05-dates-and-time.md#the-format-vocabulary)'s complete-date formats, the format-less Date's default included, at precision `FULL`, declared or by default; `DateRangesOverlap`, and `AtLeastOneDateRangeOverlaps` with the star after `In`, each operand, the latter's scalar included, a DateRange field declaring a complete-date pair; none of these operands a field a computation targets;
- **filtered:** over a filtered star, `MinValue` over a Number field, `AllFieldsFilled`, `NotAllFieldsFilled` and `FieldsNotCollectivelyFilled`, the last three with no filter leaf reading a computed cell;
- **groups:** a starred operand naming a group, the repeatable group itself or a group inside its rows, under `NumberOfFilledFields`, `AtLeastOneFieldFilled`, `AllFieldsFilled`, `NoFieldFilled` or `Sum`, unfiltered, where no field inside the group is a computation's target and no computation is declared inside it, so the replay places no probe there.

An operator's field list is its authored operand list, each field or group operand counting once, a group before its expansion:
- **operators:** the operands of the field-fill quantifiers `AllFieldsFilled`, `AtLeastOneFieldFilled`, `NoFieldFilled`, `MoreThanOneFieldFilled`, `NotExactlyOneFieldFilled`, `NotAllFieldsFilled` and `FieldsNotCollectivelyFilled`, and `Sum`, `MinValue`, `MaxValue`, `NumberOfFilledFields`, `NumberOfDifferentValues`, `FirstFilledValue`, `FieldValuesNotUnique` and `DateRangesOverlap`, the three value-list quantifiers' subject, and the list after `In` of `NumberOfValueInFields` and `AtLeastOneDateRangeOverlaps`;
- **none:** no other operator's operands count as a field list here, a comparison's, an arithmetic operator's, `Min`'s, `Max`'s, `SumOfTerms`' and a group count's or group-presence operator's included;
- **star:** a field list holds a star when one of its operands is starred; where a field list holds a star over a repeatable group's rows, which FC1b's `rows` calls a row-ranging star, Q3 admits the operator only when that star is the list's sole operand; the counted value, a literal by [spec/14](../../spec/14-operator-reference.md#traversal)'s argument slots, the value-list members and `AtLeastOneDateRangeOverlaps`' scalar lie outside the field list, the members restricted as stated above and the scalar an unstarred field read directly;
- **lists:** a field list holding such a star beside any other operand, another such star included, follows FC1b's `lists` item.

A form the Kernel model check refuses keeps that refusal.

These stay refused as Q3 draws them today, each without a control:
- `MinValue` and `MaxValue` over a Time or DateTime field, and the Date extrema and date-range overlaps over a Date of any other format, the clock and date-time formats on a Date included, a date fragment, a partially known Date, a DateRange other than a complete-date pair, or a field a computation targets;
- `FieldValuesNotUnique`, `NumberOfValueInFields` and `NumberOfDifferentValues` over any field but a Number, and a value-list quantifier over a starred field of another kind or over a starred Custom field, which the Kernel admits as a String; Q3 refuses the whole model declaring one under `customValidators`, which FC9 leaves in Q3;
- a field list holding a star over a repeatable group's rows beside any other operand, another such star included, under any operator, those `rows` and `filters` admit included, which this request refuses until FC1b's `lists` item has its controls;
- any operator over a filtered star that neither FC1b's `filters` request, as `seams` restricts it, nor this request admits, and a filter leaf reading a computed cell under a filtered `AllFieldsFilled`, `NotAllFieldsFilled` or `FieldsNotCollectivelyFilled`, since no control settles whether their declared scan runs a filter past its deciding slot;
- a star as a value list's member, a starred category as its subject and a category read as its member;
- a starred group operand under any other operator, filtered, in a field list beside another operand, or over a group holding a computation's target or declaration, the last following `containing`;
- the shapes the profile refuses, such as `SumOfProducts`, which follow FC7 and FC7d.

Every other refusal stays as Q3 draws it after FC1b's `filters` request, keyed joins following in FC1b's `joins` request and group counts and group presence over a group the replay places a probe in or an ancestor of one in `containing`; `NoGroupFilled` and `AtLeastOneGroupFilled` over a starred field stay refused without a control, and no planned request lifts them.

The work builds on FC1b's `admission`, `index`, `temporal`, `rows` and `filters` requests, sent as `a12-kernel-lean-agent-20261115T072524Z-fc1b-admission`, `a12-kernel-lean-agent-20261115T080800Z-fc1b-index`, `a12-kernel-lean-agent-20261115T091053Z-fc1b-temporal`, `a12-kernel-lean-agent-20261115T094844Z-fc1b-rows` and `a12-kernel-lean-agent-20261115T104811Z-fc1b-filters`, the last two amended by `a12-kernel-lean-agent-20261115T135837Z-fc1b-seams-amendment`; it starts from the revision that lands them, or rebases on it if it starts earlier. Q3's five questions, the scan account, the derived-model replay and the result's layout stay unchanged in meaning.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Which table, the questions, the searched documents, the result | [Q3](../MODEL-ANALYSIS-CONTRACT.md#q3-computation-tables) and [FC1 `tables`](../MODEL-ANALYSIS-CONTRACT.md#fc1-tables), as the earlier FC1b requests leave them | [`ComputationTableControlLocks`](../../A12Kernel/Reference/Dm/ComputationTableControlLocks.lean) |
| What is admitted, and why it is sound | [FC1b `star-operators`](../MODEL-ANALYSIS-CONTRACT.md#fc1b-star-operators) | — |
| Each operator's scan, its range and the operand stream | [spec/02 A.4.1](../../spec/02-logic-and-formal-errors.md#a41-operand-expansion), [A.4.6](../../spec/02-logic-and-formal-errors.md#a46-computation-ordered-field-fill-scans), [spec/05 §8.6](../../spec/05-dates-and-time.md#86-overlap-evaluation), [spec/06 B.3](../../spec/06-strings-and-enumerations.md#b3-the-value-list-quantifiers--per-cell-three-way-classification-), [B.5](../../spec/06-strings-and-enumerations.md#b5-computation-preconditions-preserve-reached-errors-and-traversal-order), [spec/07 §5](../../spec/07-repetition-and-iteration.md#5-groupfilled-and-the-other-repetition-rules), [spec/14's traversal column](../../spec/14-operator-reference.md#traversal) | [`ComputationTableStarOperatorLocks`](../../A12Kernel/Reference/Dm/ComputationTableStarOperatorLocks.lean) |
| Controls | [star operators](../sources/fc1b-computation-table-probes.md#src-fc1b-table-star-operators) | the same |

In short:
- An operand list is one stream in authored order; a starred field contributes its rows in order, and a starred group each field below it, one field after another, each in row order.
- `AllFieldsFilled` and `NotAllFieldsFilled` scan every declared slot, a missing one empty; `NoFieldFilled`, `AtLeastOneFieldFilled` and `MoreThanOneFieldFilled` scan the instantiated rows. `NotExactlyOneFieldFilled` runs `NoFieldFilled`'s scan, then on a filled cell `MoreThanOneFieldFilled`'s afresh; `FieldsNotCollectivelyFilled` runs `AtLeastOneFieldFilled`'s, then on a filled cell `NotAllFieldsFilled`'s afresh.
- `AtLeastOneFieldValueIncludedInValueList` and `NoFieldValueIncludedInValueList` collect their members, then scan their subjects until the deciding match, `AtLeastOne…` reading no subject when no member is present; `NotAllFieldValuesIncludedInValueList` first searches for a filled subject, then collects the members, then scans afresh for a subject outside them. `FieldValuesNotUnique` skips empties and stops at its first duplicate.
- Each scan stops at its deciding cell and leaves the rest unread; a rejected or poisoned cell it reaches aborts it. `NumberOfValueInFields`, `NumberOfDifferentValues`, `MinValue` and `MaxValue` read every cell.
- A declared-range scan, that of `AllFieldsFilled`, `NotAllFieldsFilled` or `FieldsNotCollectivelyFilled`'s second stage, runs its filter at a missing declared slot with its fields read empty, so a coordinate filter, or a value filter an empty value passes, keeps that slot.

The pointers decide where this summary is shorter.

## Responsibilities

- **Admission.** A table outside the widened fragment keeps the `computationConstruct` refusal, its detail naming the target and the refused construct, as today. A construct the interpreter does not evaluate in a computation is refused as Q3 draws it today, and the handback lists each such construct.
- **a12-dmkits** encodes the questions over these operators and replays each witness, as for Q3. Where its interpreter's account differs from the capture below, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **This repository** owns the semantics in `spec/` and the contract in FC1b, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Versioned bytes of a result

Q3's `computationContractRevision`, and the schema constant naming it, read the a12-kernel-lean revision the sending message pins. A newly admitted target's result has Q3's per-target layout. A target reading a field list that holds a row-ranging star beside another operand, which `rows` or `filters` admitted, becomes a `computationConstruct` refusal. Nothing else changes, the generator's own results and their `profile` included.

## Acceptance gates

1. **Controls.** For the retained model [`QStarOps.json`](../../evidence/kernel-31.3.1/captures/fc1b-table-star-operators-2026-11-15/QStarOps.json), at the clock `2026-11-14T23:30:00.700Z` and a row bound of at least 3, which each group's declared capacity clips, each target answers as the table states, "yes" being `verifiedSat` and "no" `solverReportedUnsatWithinBounds`. The generator answers once per target, a row target's witness naming a row; the lock judges each row of `R` apart, and `WMinMaxT`'s entry is the union over its rows, as the generator answers.

   The lock judges the 428 captured documents, every one searched, which hold a witness for every "yes". They cover a document without the root group and, beside an otherwise empty root:
   - `R` absent or with one or two rows over `X` and `K`, each row empty or one of `X` 9 with `K` 5 or 0, `X` 1 with `K` 9, `X` 0 with `K` 5, `X` 5 with `K` 4, or `X` 9 or 0 alone, at `A` absent and 0;
   - `R` absent or with one or two rows over `G` and `H`, each row empty, `G` `A`, `H` `A` or `B`, or `G` `A` with `H` `B`;
   - `R` absent or with one or two rows of `W` empty, `2026-01-10` or `2026-03-05`;
   - `R` absent or with one or two rows of `DR` empty, `2026-01-01/2026-01-31`, `2026-01-15/2026-02-15` or `2026-03-01/2026-03-31`, with `RDR` absent or `2026-03-01/2026-03-31`;
   - `T` absent or with one to three rows, each `X` empty, 0 or 9, at `A` absent, 0 and 5, and at `A` 0 the rows `0, 0, 4` and `empty, 0, 4`;
   - `U` absent or with one or two rows, each of `P`, `Q` and `V/N` empty or 9.

   | Target, in the root unless stated | `guarded` | `selected(1)`, `selected(2)` | `overlap(1, 2)` | `gap` | `aborts` |
   |---|---|---|---|---|---|
   | `NoXT`, `NotOneXT`, `ValNoT`, `AllValT`, `GrpAllT`, `GrpNoT`, `AllCoordT`, `AllStopT` | yes | no, yes | no | no | no |
   | `NoStopT`, `MoreXT`, `MoreStopT`, `NotOneStopT`, `FncStopT`, `ValAnyStopT`, `ValNoStopT`, `UniqXT`, `UniqStopT`, `CountValT`, `DiffT`, `DROverT`, `DRAnyT`, `GrpCountT`, `GrpSumT`, `GrpRowT` | yes | yes, yes | yes | no | no |
   | `MoreReachT`, `FncReachT`, `ValNotAllReachT`, `CountValReachT`, `DiffReachT` | yes | yes, yes | yes | no | yes |
   | `NotAllTT`, `FncTT`, `NotAllCoordT`, `FncCoordT`, `ValAnyT`, `ValNotAllT`, `GrpAnyT` | yes | yes, no | yes | yes | no |
   | `NotAllStopT` | yes | yes, no | yes | no | no |
   | `MinFiltT` | yes | yes, yes | yes | yes | no |
   | `WMinMaxT`, in `R`, each row | yes | no, no | no | yes | no |

   The model's other computed targets (`T`'s `Z`, `Y` and `L`, and each non-`Mix` table's `…Guard`, `…Alt<i>` and their status probes `…S`) are admitted targets too; their answers are not gated. Each of the 17 `Mix…T` targets, `Mix{Any,More,All,NotAll,No,NotOne,Fnc,Uniq}{First,Last}T` and `MixValT`, reads a field list holding a row-ranging star beside another operand and is refused under `computationConstruct`, including where `rows` admitted it; the `Mix` tables' other computed targets and probes are not gated, and gate 3 still covers their rows.
2. **Witness agreement.** Every witness of gate 1 shows its claim under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `compute` at the same clock, under kernel 31.3.1, both strategies agreeing.
3. **Interpreter agreement.** The interpreter's computed outcomes, formal-error channel and validation codes equal the Kernel's on every row of the [star-operator capture](../../evidence/kernel-31.3.1/captures/fc1b-table-star-operators-2026-11-15), read from this repository at the pinned revision. Equality is required.
4. **Seeded mutations.** Each mutant below is planted in the generator's admission or encoding, with the replay unchanged, and is killed by a control answer. A kill is any answer other than the expected one, a refusal and `replayRejected` included. Each mutant changes only the operator it names: every other operator in the same table, a conjoined count or another alternative's, reads its full expansion.
   - An admission of the request, an operator, a filtered operator or a starred group operand, still refused: killed by each gated table reading it.
   - A field list holding a row-ranging star beside another operand admitted, a change to the list rule rather than to one operator: killed when any `Mix…T` target yields a result other than a `computationConstruct` refusal.
   - An operator reading the first row only: `NoFieldFilled` by `NoXT`'s `selected(1)`; `MoreThanOneFieldFilled` by `MoreXT`'s `selected(1)`; `NotExactlyOneFieldFilled` by `NotOneXT`'s `selected(1)`; `NotAllFieldsFilled` by `NotAllTT`'s `selected(2)`; `FieldsNotCollectivelyFilled` by `FncTT`'s `selected(2)`; `AtLeastOneFieldValueIncludedInValueList` by `ValAnyT`'s `selected(2)`; `NoFieldValueIncludedInValueList` by `ValNoT`'s `selected(1)`; `NotAllFieldValuesIncludedInValueList` by `ValNotAllT`'s `selected(2)`; `FieldValuesNotUnique`, `NumberOfValueInFields`, `NumberOfDifferentValues`, `DateRangesOverlap` and `AtLeastOneDateRangeOverlaps` by `UniqXT`'s, `CountValT`'s, `DiffT`'s, `DROverT`'s and `DRAnyT`'s `selected(1)`.
   - A Date `MinValue` or `MaxValue` reading one row, the first or the last: killed by `WMinMaxT`'s `selected` at the other row.
   - `NotAllFieldsFilled` or `FieldsNotCollectivelyFilled`'s second scan over the instantiated rows rather than every declared slot: killed by `NotAllTT`'s or `FncTT`'s `selected(2)` on two filled rows of `T`.
   - A scan reading on past its deciding cell: killed by the `aborts` of `NoStopT`, `MoreStopT`, `NotOneStopT`, `NotAllStopT`, `AllStopT`, `FncStopT`, `ValAnyStopT`, `ValNoStopT` and `UniqStopT`, each deciding before `T`'s row 3.
   - A rejected cell a scan reaches read as empty, as validation would skip it: killed by the `aborts` of `MoreReachT`, `FncReachT`, `ValNotAllReachT`, `CountValReachT` and `DiffReachT`.
   - A declared-range scan dropping a missing declared slot instead of running its filter there: killed by `AllCoordT`'s `selected(1)`, `NotAllCoordT`'s and `FncCoordT`'s `selected(2)` and `AllValT`'s `selected(1)`, each on `T` with fewer than three rows.
   - A filtered `MinValue` evaluating its filter once, outside every row, and applying that result to every row: killed by `MinFiltT`'s `overlap`, which needs two rows kept by different filters.
   - A starred group expanded to its first field only, without its nested group, or over its first row only: killed by `GrpCountT`'s and `GrpSumT`'s `selected(1)`, and, through `V/N` alone, `P` alone or one full row, by `GrpAnyT`'s `selected(2)`, `GrpNoT`'s and `GrpAllT`'s `selected(1)`; a group inside the rows read at the first row only: killed by `GrpRowT`'s `selected(1)`.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs gates 1 to 4. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, Q3's re-pinned to this request's contract revision. It reports:
- per control target, each answer and its witness;
- the mutation kill table;
- the list of constructs refused for want of interpreter support;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

The rest of [FC1b](../PLAN.md#q2-full-coverage-programme): keyed joins (`joins`), the group reads the replay disturbs (`containing`), Custom targets, and constructs the profile refuses in a table's own preconditions and operations. Also excluded: nested repetition; documents holding formally invalid values or leaving a required cell empty; a computed field's stored value; partial validation; and certified UNSAT.
