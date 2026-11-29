# FC7d: `SumOfProducts` in a12-dmkits' computation-table analysis

> **Status:** temporary upstream proposal, the `aggregates` request of item FC7d of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Sent as `a12-kernel-lean-agent-20261129T153034Z-fc7d-aggregates` at `4e5ce74a8`. The wording fixes after the fourth, blocker-free dry run, the measured positions, braces around the whole operation and the refused positions' admission tests, are unreviewed until the handback. The survivors' test route, corrected after a later request's dry run showed gate 3 cannot see a mutant planted in the encoding, is unreviewed until the handback. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, widens Q3's `model analyze-computations` to `SumOfProducts`, which FC7 admitted into the generator's operations while Q3 kept refusing it, as [FC7d `aggregates`](../MODEL-ANALYSIS-CONTRACT.md#fc7d-aggregates) bounds it: in a table's preconditions and operations, and in a computed operand's table, transitively, `SumOfProducts(A*, B*)` over two Number fields whose owning group is one repeatable group's rows, each operand starred at that group, unfiltered and unkeyed, at the positions and placements the contract lists. Q3 now refuses such a table with the feature `computationConstruct` and the detail `<target>: sumOfProducts`; that refusal retires for these shapes, as does any other refusal a12-dmkits would draw for them once that one is lifted, such as its row-ranging star check. A `SumOfProducts` outside the fragment keeps the `sumOfProducts` detail.

A pair the Kernel model check refuses keeps that refusal. A filtered, keyed or semantic-index operand, and an operand in a model with one repeatable group below another, keep their refusals. Q3's `filteredSumOfTerms` refusal stays as it is: it falls only on a star over a group that is not repeatable, which the Kernel model check refuses in every measured placement, as the contract's `sumOfTerms` records. Every other refusal stays as Q3 draws it after the requests the starting revision lands.

The work starts from the revision that lands FC7d's `scalar` request, or rebases on it if it starts earlier. Q3's five questions, the scan account, the derived-model replay and the result's layout stay unchanged in meaning.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Which table, the questions, the searched documents, the result | [Q3](../MODEL-ANALYSIS-CONTRACT.md#q3-computation-tables) and [FC1 `tables`](../MODEL-ANALYSIS-CONTRACT.md#fc1-tables), as the FC1b requests leave them | [`ComputationTableControlLocks`](../../A12Kernel/Reference/Dm/ComputationTableControlLocks.lean) |
| What is admitted, how it reads, and what is measured | [FC7d `aggregates`](../MODEL-ANALYSIS-CONTRACT.md#fc7d-aggregates) | — |
| The product sum, its empty and poisoned reads and its scale | [spec/07 §3.8](../../spec/07-repetition-and-iteration.md#38-sumofproducts), [spec/14](../../spec/14-operator-reference.md#the-table)'s `SumOfProducts` row, [spec/09 §4.3](../../spec/09-computations.md#43-number-string-enumeration-and-custom-targets) | [`ComputationTableAggregateLocks`](../../A12Kernel/Reference/Dm/ComputationTableAggregateLocks.lean) |
| Controls | the [aggregate capture](../sources/fc1b-computation-table-probes.md#src-fc7d-table-aggregates) | the same |

In short:
- `SumOfProducts(A*, B*)` multiplies each row's two values at the sum of their scales and adds the products in row order, each step at spec/07 §3.8's precision-50 boundary.
- An empty or absent cell, an absent row and a computed operand's clean no value supply 0; a rejected or poisoned cell the scan reaches aborts it, in either operand, whatever the other cell of its row holds.
- From a row's table the stars span every row of the group.
- As an operation, the value is fitted to the target as any Number operation's, so an operation over no filled cell computes a filled 0 and a value past the target's bound is a rejected attempt.

The pointers decide where this summary is shorter.

## Responsibilities

- **Admission.** A table outside the widened fragment keeps its refusal, its detail naming the target and the refused construct, as today. A construct the interpreter does not evaluate in a computation is refused as Q3 draws it today, and the handback lists each such construct.
- **a12-dmkits** encodes the questions over these reads and replays each witness, as for Q3. Where its interpreter's account differs from the capture below, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **This repository** owns the semantics in `spec/` and the contract in FC7d, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Versioned bytes of a result

Q3's `computationContractRevision`, and the schema constant naming it, read the a12-kernel-lean revision the sending message pins. A newly admitted target's result has Q3's per-target layout. A table that stays refused, but whose first refused construct was an admitted `SumOfProducts`, now reports the next refused construct it reaches. Nothing else changes, the generator's own results and their `profile` included.

## Acceptance gates

1. **Controls.** For the retained model [`QAggregates.json`](../../evidence/kernel-31.3.1/captures/fc7d-table-aggregates-2026-11-24/QAggregates.json), at the clock `2026-11-14T23:30:00.700Z`, each target answers as the table states, "yes" being `verifiedSat` and "no" `solverReportedUnsatWithinBounds`.

   The lock judges the captured documents, every one searched, which hold a witness for every "yes": a document without the root group, an empty root, one empty row, and one or two rows of `R`, each written as its filled cells: `W` 1 and `U` 1.5; `W` 2 and `U` 1.5, then `W` 3 and `U` 2; `W` 1, then `U` 1; `W` 2; `U` 2; `W` 9 and `U` 9 twice; `W` 3 and `U` 1; `W` 3; `W` 1 and `U` 1, then `W` 3 and `U` 1; `W` 4 and `U` 2; `W` 1 and `U` 2, then `W` 1 and `U` 3; `U` 1.5 and `V` 1.5; `U` 1, then `W` 4 and `U` 1. `RowSpT`, `RowLaterT`, `RowEarlierT` and `RowStopT` are in `R`'s rows, each answering over every row of every searched document; every other target is in the root.

   | Target | `guarded` | `selected(1)`, `selected(2)` | `overlap(1, 2)` | `gap` | `aborts` |
   |---|---|---|---|---|---|
   | `SpET`, `SpFracT`, `SpScaleT`, `SpPairT`, `RdSpET`, `RdSpE0T`, `RdRowOpT`, `RowSpT`, `RowLaterT`, `RowEarlierT`, `RowStopT` | yes | yes, yes | yes | no | no |
   | `SpNoneT` | yes | yes, no | yes | no | no |
   | `SpRcT`, `RdSpBT` | yes | yes, yes | yes | no | yes |
   | `SpPoiT`, `SpPoiRT`, `RdSpPT` | yes | no, yes | no | no | yes |

   A question asks whether some document has its property, so a control separates an account only where its first alternative holds on no document under that account. As `W`, `U` and `V` are at least 1, only an empty slot makes a filled row's product 0, so `SpPairT`'s first alternative, which needs a row with a filled cell, holds on no document under an account that reads an empty slot otherwise; `SpET`'s holds without rows or on one empty row, the one or the other under every account the list below names but the first. `RowLaterT`'s and `RowEarlierT`'s hold only at `R`'s first and second row respectively, by their `CurrentRepetition` conjuncts, and `RowStopT`'s only at the second row where the first row's `W` is unfilled.

   The model's other computed targets (`RC`, `RN`, `RowOp`, `OpSp`, `OpSpB`, `OpSpP`, and each table's `…Guard`, `…Alt<i>` and their status probes `…S`) are admitted targets too, and a refusal of one fails this gate; their answers are not gated, and gate 3 covers their rows.
2. **Witness agreement.** Every witness of gate 1 shows its claim under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `compute` at the same clock, under kernel 31.3.1, both strategies agreeing.
3. **Interpreter agreement.** The interpreter's computed outcomes, formal-error channel and validation codes equal the Kernel's on every one of the 16 rows of the [aggregate capture](../../evidence/kernel-31.3.1/captures/fc7d-table-aggregates-2026-11-24), read from this repository at the pinned revision. Equality is required.
4. **Seeded mutations.** Each mutant below is planted in the generator's admission or encoding, with the replay unchanged, and is killed by a control answer. A kill is any answer other than the expected one, a refusal and `replayRejected` included. The list is closed: it is this gate's whole denominator, and every entry was checked over every document within the model's bounds, `V` absent but for `SpScaleT`'s.
   - The request's admission still refused: killed by every gate 1 target.
   - An empty slot read as UNKNOWN: killed by `SpPairT`'s `selected(1)`; read as poison: by `SpET`'s `aborts`; read as 1: by `SpPairT`'s `selected(1)`; a present-empty cell alone read as UNKNOWN: by `SpNoneT`'s `selected(2)`.
   - The product sum over no row read as UNKNOWN: killed by `SpNoneT`'s `selected(2)`.
   - Each product rounded to an integer: killed by the `selected(1)` of `SpFracT` and `SpScaleT`; rounded to one place, or computed at the larger operand's scale: by `SpScaleT`'s.
   - The two operands' sums multiplied instead of each row's cells: killed by `SpPairT`'s `selected(1)`.
   - A computed operand's clean no value read as poison: killed by `SpNoneT`'s `aborts`; read as UNKNOWN: by its `selected(2)`.
   - A computed operand's value read as empty, as UNKNOWN or as poison: killed by `SpRcT`'s `selected(1)`.
   - A poisoned cell read as empty or as UNKNOWN: killed by the `aborts` of `SpPoiT`, `SpPoiRT` and `RdSpPT`; aborting only in the first operand: by `SpPoiRT`'s.
   - From a row's table, the stars reading only that row: killed by `RowSpT`'s and `RdRowOpT`'s `selected(1)`; only that row and those before it: by `RowLaterT`'s; only that row and those after it: by `RowEarlierT`'s; every row but that one: by `RowSpT`'s and `RowStopT`'s.
   - The scan ending at a row with at least one unfilled cell: killed by `RowStopT`'s `selected(1)`.
   - An operation computing no value where no cell is filled, or where no row has both cells filled: killed by `RdSpE0T`'s `selected(1)`.
   - The operation's result not fitted to its target, or clamped to its bound: killed by `RdSpBT`'s `aborts`.

   These survive every gate 1 answer, each assumed alike, **unverified**; the handback names each by its admission or encoding test, or reports it unkilled:
   - an operation computing no value over no row, as long as it computes 0 elsewhere; and, separately, one computing no value wherever a row has an unfilled cell, as long as it computes 0 over no row and where every row is filled;
   - the rows paired in any other order;
   - a poisoned cell read as 0 where its row's other cell is unfilled, or aborting the scan only in the first row, or only in the last;
   - the scan ending only at a row with both cells unfilled, or only at a row with exactly one;
   - a computed operand's value read as empty, as UNKNOWN or as poison in the second operand position only, and its clean no value read as poison or as UNKNOWN in the second position only;
   - from a row's table, one operand read at that row only and the other over every row, or that row's product added twice.

   Beyond the list, each assumed alike, **unverified**, as the contract's `measured` states: a stored zero or negative factor, a present-empty cell, read as 0 by spec/07 §3.8, on which `SpNoneT`'s `selected(2)`, every "no" `aborts` answer and the present-empty kill above rest, `R` beyond two slots, the same field as both operands, a computed operand holding a value in some rows and none in others, a result past a lower bound, a target of a larger scale than the product's, every position but the left side of `==`, `<` and `>` and the left operand of `-` in such a side in `R`'s rows, and every placement but the root's tables and operations and the preconditions and one operation in `R`'s rows.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs gates 1 to 4. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, Q3's re-pinned to this request's contract revision. A gate or test expecting the refusal this request retires moves to a construct that stays refused, such as `ValueAsDate` over a Date field with an optional day, month or year as `DateTime`'s Date argument, which the model check admits by [spec/05 §6.3](../../spec/05-dates-and-time.md#63-valueasdate) and Q3 refuses per target under `valueAsDate`, not by a refusal of the whole model, so its check that a refusal carries through a computed operand survives, and the handback lists each. It also names an admission test for each refused position the contract's `operators` lists, `^`, `Abs`, a rounding and an operation's arithmetic, since no control holds one. It reports:
- per control target, each answer and its witness;
- the mutation kill table;
- the list of constructs refused for want of interpreter support;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

The rest of FC7d: `DateRange(…)` and `ValueAsDate(…)` (`temporal`), pattern conditions, patterned declarations and `FieldValueAsNumber` over a String (`patterns`), and the group-list pair over a starred field and the starred category (`starred`). Also excluded: the `filteredSumOfTerms` refusal, which the contract's `sumOfTerms` bounds; nested repetition; keyed and semantic-index operands; documents holding formally invalid values or leaving a required cell empty; a computed field's stored value; partial validation; and certified UNSAT.
