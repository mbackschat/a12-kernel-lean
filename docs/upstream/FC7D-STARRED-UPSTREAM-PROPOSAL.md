# FC7d: the starred category and the group-list pair over a starred field in a12-dmkits' computation-table analysis

> **Status:** temporary upstream proposal, the `starred` request of item FC7d of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Sent as `a12-kernel-lean-agent-20261129T212957Z-fc7d-starred` at `1f7e383ee`. The first dry run's blocker, the pair over a starred group, which `containing` admits, is fixed and dry-run again; the wording fixes after the second, blocker-free dry run, the placement phrase, the survivors' test route, four further survivors, the zero-filled survivor's reason and the operation's target kind, are unreviewed until the handback. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, widens Q3's `model analyze-computations` to the two starred shapes FC7 admitted into the generator's rules while Q3 kept refusing them, as [FC7d `starred`](../MODEL-ANALYSIS-CONTRACT.md#fc7d-starred) bounds them: the category read of one starred Enumeration field as the subject of the three value-list quantifiers and as the operand of `FirstFilledValue`, and `NoGroupFilled` and `AtLeastOneGroupFilled` over one starred field, with an admitted `Having` filter or without one, in a table's preconditions, the category's `FirstFilledValue` also as the operation, and in a computed operand's table, transitively, from a table outside every repeatable group or inside one repeatable group's rows.

Read at a12-dmkits `1397fd3e27080bf19e12b4dde17f8debcc9acbba`, not executed, Q3 now refuses each per target under `computationConstruct`: a table holding the starred category with the detail `<target>: starredCategory`, one holding the filtered pair with `<target>: filteredGroupQuantifier`, and one holding the unfiltered pair with `<target>: row-ranging star <path>`. All three retire for the shapes the contract admits.

The category of a filtered star, of a starred group, of a computed field or beside another field-list operand, a category as a value list's member or inside a `Having` filter, and a starred category under any other operator keep their refusals; so do the pair over a field list beside another operand, and `FirstFilledValue` over a starred field's raw value of any kind but Number. The pair over a starred group keeps the group-list reading [FC1b `containing`](../MODEL-ANALYSIS-CONTRACT.md#fc1b-containing) admits unfiltered; with a `Having` filter the model check refuses it. A shape the Kernel model check refuses keeps that refusal. Every other refusal stays as Q3 draws it after the requests the starting revision lands.

The work starts from a revision that lands every FC7d request sent before this one. Q3's five questions, the scan account, the derived-model replay and the result's layout stay unchanged in meaning.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Which table, the questions, the searched documents, the result | [Q3](../MODEL-ANALYSIS-CONTRACT.md#q3-computation-tables) and [FC1 `tables`](../MODEL-ANALYSIS-CONTRACT.md#fc1-tables), as the FC1b requests leave them | [`ComputationTableControlLocks`](../../A12Kernel/Reference/Dm/ComputationTableControlLocks.lean) |
| What is admitted, how it reads, and what is measured | [FC7d `starred`](../MODEL-ANALYSIS-CONTRACT.md#fc7d-starred) | — |
| The category read, the value-list scans and the pair as the field-fill quantifier | [spec/08 §3.4](../../spec/08-paths-and-references.md#34-category-reads-and-category-operands), [spec/06](../../spec/06-strings-and-enumerations.md), [spec/02 A.4.9](../../spec/02-logic-and-formal-errors.md#a49-static-admission-of-group-and-field-slot-operands) | [`ComputationTableStarredLocks`](../../A12Kernel/Reference/Dm/ComputationTableStarredLocks.lean) |
| Controls | the [starred capture](../sources/fc1b-computation-table-probes.md#src-fc7d-table-starred) | the same |

In short:
- Each filled row reads its value's category; an unfilled row is not evaluated. `No` holds over no filled row, and `NotAll` skips an unfilled row.
- `FirstFilledValue` of the category reads the first row in row order whose field is filled; with none filled it has no value, and as the operation computes no value.
- The pair reads its starred field as the field-fill quantifier over the rows its filter selects, a row the filter rejects or reads unknown counting as unfilled, so `NoGroupFilled` holds where the filter selects no row.

The pointers decide where this summary is shorter.

## Responsibilities

- **Admission.** A table outside the widened fragment keeps its refusal, its detail naming the target and the refused construct, as today. A construct the interpreter does not evaluate in a computation is refused as Q3 draws it today, and the handback lists each such construct.
- **a12-dmkits** encodes the questions over these reads and replays each witness, as for Q3. Where its interpreter's account differs from the capture below, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **This repository** owns the semantics in `spec/` and the contract in FC7d, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code. The capture changes no `spec/` clause, so no synchronization ledger entry rides on this request.

## Versioned bytes of a result

Q3's `computationContractRevision`, and the schema constant naming it, read the a12-kernel-lean revision the sending message pins. A newly admitted target's result has Q3's per-target layout. Nothing else changes, the generator's own results and their `profile` included.

## Acceptance gates

1. **Controls.** For the retained model [`QStarred.json`](../../evidence/kernel-31.3.1/captures/fc7d-table-starred-2026-11-25/QStarred.json), at the clock `2026-11-14T23:30:00.700Z`, each target answers as the table states, "yes" being `verifiedSat` and "no" `solverReportedUnsatWithinBounds`.

   The lock judges the captured documents, every one searched, which hold a witness for every "yes". They are a document without the root group and an empty root, then these, each written as its rows' filled cells:
   - one row: `G` `a`, `b` or `c`; `X` 1 with `Y` 0 or 1; `Y` 1 alone;
   - two rows: `G` `a`, then `G` `c`; `X` 1, then `G` `a` with `X` 0; `G` `c` with `X` 1 and `Y` 1, then an empty row.

   `RowCatT` and `RowAlogT` are in `R`'s rows, answering over every row of every searched document; every other target is in the root.

   | Target | `guarded` | `selected(1)`, `selected(2)` | `overlap(1, 2)` | `gap` | `aborts` |
   |---|---|---|---|---|---|
   | `CatAloT`, `CatMapT`, `CatLowT`, `CatNoET`, `CatNotAllT`, `CatFfvT`, `CatFfvSkipT`, `RdCatOpT`, `CatNoneT`, `NgfFT`, `NgfET`, `AlogFT`, `RdFqT`, `NgfNoneT`, `NgfUT`, `RowCatT`, `RowAlogT` | yes | yes, yes | yes | no | no |
   | `CatNotAllET`, `CatFfvOrdT`, `RdCatOpET`, `AlogFET`, `AlogFUT`, `AlogUT` | yes | no, yes | no | no | no |

   A question asks whether some document has its property, so a control separates an account only where its first alternative holds on no document under that account. `CatNotAllET`'s first alternative never holds, an unfilled row skipped and a filled row outside `High` being in `Low`; `CatFfvOrdT`'s never, the first filled row holding `X` 1 and so being no `c` row; `RdCatOpET`'s never, `CatOp` having no value without a filled `G`; `AlogFET`'s, `AlogFUT`'s and `AlogUT`'s never, the pair counting a row only by its own field and only where the filter keeps it. `RowCatT`'s and `RowAlogT`'s hold only at `R`'s second row, by their `CurrentRepetition` conjunct, over every row's category or `X` beside that row's own unfilled field.

   The model's other computed targets (`CatOp`, `Fq`, and each table's `…Guard`, `…Alt<i>` and their status probes `…S`) are admitted targets too, and a refusal of one fails this gate; their answers are not gated, and gate 3 covers their rows.
2. **Witness agreement.** Every witness of gate 1 shows its claim under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `compute` at the same clock, under kernel 31.3.1, both strategies agreeing.
3. **Interpreter agreement.** The interpreter's computed outcomes, formal-error channel and validation codes equal the Kernel's on every one of the 11 rows of the [starred capture](../../evidence/kernel-31.3.1/captures/fc7d-table-starred-2026-11-25), read from this repository at the pinned revision. Equality is required.
4. **Seeded mutations.** Each mutant below is planted in the generator's admission or encoding, with the replay unchanged, and is killed by a control answer. A kill is any answer other than the expected one, a refusal and `replayRejected` included. The list is closed: it is this gate's whole denominator. Every entry was checked against the expected answers by enumerating the documents without the root group and with a root holding no, one or two rows, each row's `G` unfilled, `a`, `b` or `c` and its `X` and `Y` each unfilled, 0 or 1; the same enumeration with `X` and `Y` over 0 to 9 gives the same expected answers and the same kills, a filled `X` above 1 changing none.
   - The request's admission still refused: killed by every gate 1 target.
   - The category read as the raw value: killed by the `selected(1)` of `CatAloT`, `CatFfvT`, `CatFfvSkipT`, `CatMapT`, `CatNotAllET`, `RdCatOpT` and `RowCatT`, and by `CatNoET`'s `selected(2)`.
   - `b` mapped to `Low`: killed by `CatMapT`'s and `CatFfvOrdT`'s `selected(1)`.
   - An unfilled row counted outside the list by `NotAll`: killed by `CatNotAllET`'s `selected(1)`.
   - `No` over no filled row read as false: killed by `CatNoneT`'s `selected(1)`.
   - `FirstFilledValue` of the category reading the first row even with its field unfilled: killed by `CatFfvSkipT`'s `selected(1)`; reading the last filled row: by `CatFfvOrdT`'s.
   - The operation storing a filled empty value when no field is filled: killed by `RdCatOpET`'s `selected(1)`.
   - The pair counting a row filled when any of its fields is filled, filtered: killed by `AlogFET`'s `selected(1)`; unfiltered: by `AlogUT`'s and `NgfUT`'s.
   - The filter ignored: killed by `AlogFUT`'s and `NgfFT`'s `selected(1)`; keeping a row whose filter field is unfilled: by `AlogFUT`'s.
   - `NoGroupFilled` and `AtLeastOneGroupFilled` swapped: killed by the `selected(1)` of `AlogFET`, `AlogFUT`, `AlogUT` and `NgfNoneT`.
   - `NoGroupFilled` over a filter that selects no row read as false: killed by `NgfNoneT`'s `selected(1)`.
   - From a row's table, a starred read reading only the evaluating row: killed by `RowCatT`'s and `RowAlogT`'s `selected(1)`.

   These survive every gate 1 answer, each assumed alike, **unverified**; the handback names each by its admission or encoding test, or reports it unkilled: from a row's table, a starred read skipping the evaluating row, since both row tables need that row's own field unfilled, or covering only the rows up to the evaluating one, every row at `R`'s second slot; the pair's filter in a row's table reading the evaluating row's field instead of each candidate row's; the pair counting a filled 0 as unfilled, since no table's answer turns on a filled `X` of 0; `NoGroupFilled`, filtered or not, and the category's `No` read as false over no row at all, since each table holding them also holds on a row; and, in the value-list scans alone, an unfilled row read as some value's category.

   Beyond the list, each assumed alike, **unverified**, as the contract's `measured` states: another Enumeration or category list, the category compared other than by `==` with a literal, the pair over another field kind or under another filter, `FirstFilledValue` of the category in a row's table, the operation into a target other than a String, and every placement but the root's tables and operations, one computed operand there and one table of each shape in `R`'s rows.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs gates 1 to 4. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, Q3's re-pinned to this request's contract revision. A gate or test expecting a refusal this request retires moves to a construct that stays refused, such as `ValueAsDate` over a Date field with an optional day, month or year as `DateTime`'s Date argument, which the model check admits by [spec/05 §6.3](../../spec/05-dates-and-time.md#63-valueasdate) and Q3 refuses per target under `valueAsDate`, not by a refusal of the whole model, so a check that a refusal carries through a computed operand survives, and the handback lists each. It reports:
- per control target, each answer and its witness;
- the mutation kill table;
- the list of constructs refused for want of interpreter support;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

Nested repetition; keyed and semantic-index operands; documents holding formally invalid values or leaving a required cell empty; a computed field's stored value; partial validation; and certified UNSAT.
