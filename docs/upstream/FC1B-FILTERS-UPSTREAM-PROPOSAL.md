# FC1b: filtered stars and `SumOfTerms` in a12-dmkits' computation-table analysis

> **Status:** temporary upstream proposal, the `filters` request of item FC1b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Sent as `a12-kernel-lean-agent-20261115T104811Z-fc1b-filters`, amended by `a12-kernel-lean-agent-20261115T135837Z-fc1b-seams-amendment` at `ef99287790db56aa6e5ed25fab077f646a5850cc`. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, widens Q3's `model analyze-computations` to filtered stars and `SumOfTerms` over a repeatable group's rows, as [FC1b `filters`](../MODEL-ANALYSIS-CONTRACT.md#fc1b-filters) bounds them:
- **filters:** a star over a repeatable group's rows, another group's or the table's own, carrying a `Having` filter, which FC1b's `rows` request leaves refused, read by `Sum`, `MaxValue`, `NumberOfFilledFields`, `AtLeastOneFieldFilled` or `FirstFilledValue`, each of which a control below reads, `MaxValue` over a Number field only;
- **terms:** `SumOfTerms` over such a star, filtered or not, refused at a12-dmkits `05f7fa490` as `row-ranging star`, `outside-row read` or, filtered, by the profile's `filteredSumOfTerms`. Once `rows` lands, an unfiltered `SumOfTerms` over the table's own group passes its row-scope check; this request owns its encoding, the term added for every row.

As [spec/07 §3.2](../../spec/07-repetition-and-iteration.md#32-correlation--and-currentrepetition)'s level table states, an unmarked filter leaf reads the candidate row only at the level the star reopens and the same cell for every candidate elsewhere, and a `$`-marked leaf, `CurrentRepetition($G)` included, reads the target's row. So Q3 admits in a filter, beside the leaves `rows` admits, an unmarked read or `CurrentRepetition` of the level the star reopens and a `$`-marked read of the target's row scope. A term reads the row it is added for. A placement, filter or term the Kernel model check refuses keeps that refusal.

These stay refused as Q3 draws them today, each without a control:
- a filter leaf reading a computed cell outside the level the star reopens, since the filter also runs at a coordinate with no stored row;
- a filtered star whose group's row bound exceeds 100, where [spec/07 §3.9](../../spec/07-repetition-and-iteration.md#39-filter-traversal)'s sparse scan can begin;
- a filtered group count or group-presence operator, such as `NumberOfFilledGroups(R* Having …)`, and the profile's `filteredGroupQuantifier`;
- a starred operand naming a group, the repeatable group itself or a group inside its rows, which expands to that group's fields, whatever operator reads it, since its expansion order decides which cell a stop-at-first scan reaches and no control reads it, following FC1b's `star-operators` item; neither `SumOfTerms`' iteration entity, such as `R*`, which names the rows its term reads, nor a group count's or group-presence operator's operand, which follows `containing`, is one;
- any other operator over a filtered star, following FC1b's `star-operators` item once each has a control.

Every other refusal stays as Q3 draws it after FC1b's `rows` request, keyed joins following in FC1b's `joins` request.

The work builds on FC1b's `admission`, `index`, `temporal` and `rows` requests, sent as `a12-kernel-lean-agent-20261115T072524Z-fc1b-admission`, `a12-kernel-lean-agent-20261115T080800Z-fc1b-index`, `a12-kernel-lean-agent-20261115T091053Z-fc1b-temporal` and `a12-kernel-lean-agent-20261115T094844Z-fc1b-rows`; it starts from the revision that lands them, or rebases on it if it starts earlier. Q3's five questions, the scan account, the derived-model replay and the result's layout stay unchanged in meaning.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Which table, the questions, the searched documents, the result | [Q3](../MODEL-ANALYSIS-CONTRACT.md#q3-computation-tables) and [FC1 `tables`](../MODEL-ANALYSIS-CONTRACT.md#fc1-tables), as the earlier FC1b requests leave them | [`ComputationTableControlLocks`](../../A12Kernel/Reference/Dm/ComputationTableControlLocks.lean) |
| What is admitted, and why it is sound | [FC1b `filters`](../MODEL-ANALYSIS-CONTRACT.md#fc1b-filters) and [`seams`](../MODEL-ANALYSIS-CONTRACT.md#fc1b-seams) | — |
| What a filter keeps, `$`, the coordinates it visits, the kept-successor lookahead and `SumOfTerms` | [spec/07 §3.2](../../spec/07-repetition-and-iteration.md#32-correlation--and-currentrepetition), [§3.3](../../spec/07-repetition-and-iteration.md#33-selection-what-a-filter-keeps), [§3.4](../../spec/07-repetition-and-iteration.md#34-aggregation-consumes-an-ordered-stream), [§3.9](../../spec/07-repetition-and-iteration.md#39-filter-traversal) with [spec/14's traversal column](../../spec/14-operator-reference.md#traversal), [§3.10](../../spec/07-repetition-and-iteration.md#310-sumofterms), [SPEC-2026-11-15-05](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-15-05) | [`ComputationTableFilterLocks`](../../A12Kernel/Reference/Dm/ComputationTableFilterLocks.lean) |
| Controls | [filter tables](../sources/fc1b-computation-table-probes.md#src-fc1b-table-filters), [unequal rows](../sources/fc1b-computation-table-probes.md#src-fc1b-table-seams) | the same, and [`ComputationTableSeamLocks`](../../A12Kernel/Reference/Dm/ComputationTableSeamLocks.lean) |

In short:
- A filter decides each candidate in row order over the coordinates §3.9 and spec/14 give its operator, coordinate 1 included where the group holds no row, a cell missing there reading as absent. A row is kept only where the filter is known true; an absent operand reads as its kind's empty value.
- In a computation a rejected or poisoned cell the filter reaches aborts the scan, where validation would drop the row. A dropped row's target or term is never read; a kept row's is read as an unfiltered star reads it.
- A stop-at-first consumer such as `FirstFilledValue` reads its kept successor's filter before the current row's target, so a poisoned filter in the next kept row aborts even when the current row's target is filled.
- `SumOfTerms` adds its term for each kept row, the term reading that row.

The pointers decide where this summary is shorter.

## Responsibilities

- **Admission.** A table outside the widened fragment keeps the `computationConstruct` refusal, its detail naming the target and the refused construct, as today. A construct the interpreter does not evaluate in a computation is refused as Q3 draws it today, and the handback lists each such construct.
- **a12-dmkits** encodes the questions over filtered stars and `SumOfTerms` and replays each witness, as for Q3. Where its interpreter's account differs from the capture below, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **This repository** owns the semantics in `spec/` and the contract in FC1b, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Versioned bytes of a result

Q3's `computationContractRevision`, and the schema constant naming it, read the a12-kernel-lean revision the sending message pins. A newly admitted target's result has Q3's per-target layout. Nothing else changes, the generator's own results and their `profile` included.

## Acceptance gates

1. **Controls.** For the retained models [`QFilters.json`](../../evidence/kernel-31.3.1/captures/fc1b-table-filters-2026-11-15/QFilters.json) and [`QSeams.json`](../../evidence/kernel-31.3.1/captures/fc1b-table-seams-2026-11-15/QSeams.json), at the clock `2026-11-14T23:30:00.700Z` and a row bound of at least 3, which each group's declared capacity clips, each target answers as the tables state, "yes" being `verifiedSat` and "no" `solverReportedUnsatWithinBounds`. The generator answers once per target, a row target's witness naming a row; the lock judges each row of `R` apart, and a table entry is the union over its rows, as the generator answers.

   The lock judges the 365 captured documents, every one searched, which hold a witness for every "yes"; they cover a document without the root group, `A` absent and at 0, 5 and 9, and `R` absent or with one or two rows, each row an empty one or one of `X` 9 with `K` 5, 0 or 9, `X` 1 with `K` 9, `X` 5 with `K` 4, `X` 9 or 0 alone, or `K` 9 alone. `QSeams`' 329 documents are described with [FC1b `rows`](../MODEL-ANALYSIS-CONTRACT.md#fc1b-rows)' request's gate 1, which gates its other tables.

   | Target, in the root unless stated | `guarded` | `selected(1)`, `selected(2)` | `overlap(1, 2)` | `gap` | `aborts` |
   |---|---|---|---|---|---|
   | `RootFiltT` | yes | yes, yes | yes | yes | no |
   | `RowCorrT`, in `R` | yes | yes, yes | no | no | no |
   | `FiltPoisonT` | yes | yes, yes | no | no | yes |
   | `SumDropT` | yes | yes, yes | no | no | no |
   | `TermsT` | yes | yes, yes | no | no | no |
   | `TermsFiltT` | yes | yes, yes | no | no | yes |
   | `TermsDropT` | yes | yes, yes | no | no | no |
   | `FirstLookT` | yes | yes, yes | no | no | yes |
   | `CorrRowT`, `QSeams`, in `R`, row 2 only | yes | yes, yes | no | no | no |
   | `FirstOneT`, `QSeams` | yes | yes, yes | no | no | no |
   | `MaxFiltT`, `QSeams` | yes | yes, yes | yes | yes | no |
   | `CountFiltT`, `QSeams` | yes | yes, yes | yes | yes | no |
   | `AnyFiltT`, `QSeams` | yes | yes, yes | yes | yes | no |
   | `FirstFiltT`, `QSeams` | yes | yes, yes | yes | yes | no |
   | `AnyLookT`, `QSeams` | yes | yes, yes | yes | no | no |
   | `AnyRow2T`, `QSeams` | yes | yes, yes | yes | no | yes |

   The models' other computed targets (`C`, `D`, `QSeams`' `E`, and each gated table's `…Guard`, `…Alt<i>` and their status probes `…S`) are admitted targets too; their answers are not gated.
2. **Witness agreement.** Every witness of gate 1 shows its claim under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `compute` at the same clock, under kernel 31.3.1, both strategies agreeing.
3. **Interpreter agreement.** The interpreter's computed outcomes, formal-error channel and validation codes equal the Kernel's on every row of the [filter capture](../../evidence/kernel-31.3.1/captures/fc1b-table-filters-2026-11-15) and of `QSeams` in the [unequal-rows capture](../../evidence/kernel-31.3.1/captures/fc1b-table-seams-2026-11-15), read from this repository at the pinned revision. Equality is required. For these rows this is the acceptance of [SPEC-2026-11-15-05](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-15-05).
4. **Seeded mutations.** Each mutant below is planted in the generator's admission or encoding, with the replay unchanged, and is killed by a control answer. A kill is any answer other than the expected one, a refusal and `replayRejected` included.
   - A filtered star over a repeatable group's rows still refused: killed by `RootFiltT`; `SumOfTerms` over one still refused: killed by `TermsT`.
   - A filter evaluated once for every row, at the first row or outside every row: killed by `RootFiltT`'s `overlap`, which needs two rows kept by different filters.
   - A `$`-marked read taken from the candidate row: killed by `RowCorrT`'s `selected(1)`, since no row's `K` exceeds itself.
   - A rejected cell the filter reads dropping its row, as validation drops it: killed by `FiltPoisonT`'s `aborts`.
   - A dropped row's target read: killed by `SumDropT`'s `aborts`; a dropped row's term read: killed by `TermsDropT`'s `aborts`. Each filter drops every row whose `C` can be rejected.
   - A kept row's rejected term read as empty: killed by `TermsFiltT`'s `aborts`.
   - A term added for the first row only: killed by `TermsT`'s `selected(1)`, which only two rows reach.
   - A stop-at-first consumer reading the current row's target before its kept successor's filter: killed by `FirstLookT`'s `aborts`. Its filter keeps row 1 without reading `C`, and its `D` is always filled, so only that lookahead reaches row 2's `C`.
   - A `$`-marked read taken from the first row rather than the target's row: killed by `CorrRowT`'s `selected(1)`, which only row 2's `$` reaches.
   - Every filter evaluated up front rather than through the one kept successor: killed by `FirstOneT`'s and `AnyLookT`'s `aborts`, since `T`'s rows 1 and 2 are kept without reading `C` and only an eager scan reaches row 3's rejected `C`.
   - `MaxValue`, `NumberOfFilledFields`, `AtLeastOneFieldFilled` or `FirstFilledValue` evaluating its filter once for every row: killed by `MaxFiltT`'s, `CountFiltT`'s, `AnyFiltT`'s or `FirstFiltT`'s `overlap`.
   - A rejected cell a filtered quantifier reaches read as unfilled: killed by `AnyRow2T`'s `aborts`.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs gates 1 to 4. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, Q3's re-pinned to this request's contract revision. It reports:
- per control target, each answer and its witness;
- the mutation kill table;
- the list of constructs refused for want of interpreter support;
- per SPEC entry of gate 3, the interpreter's agreement or correction;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

The rest of [FC1b](../PLAN.md#q2-full-coverage-programme): keyed joins (`joins`), the group reads the replay disturbs (`containing`), Custom targets, and constructs the profile refuses in a table's own preconditions and operations, `filteredSumOfTerms` aside. Also excluded: nested repetition; documents holding formally invalid values or leaving a required cell empty; a computed field's stored value; partial validation; and certified UNSAT.
