# FC7d: `ValueAsDate` and the `DateRange` constructor in a12-dmkits' computation-table analysis

> **Status:** temporary upstream proposal, the `temporal` request of item FC7d of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Sent as `a12-kernel-lean-agent-20261129T153035Z-fc7d-temporal` at `4e5ce74a8`. The wording fixes after the second, blocker-free dry run, the handback's refused example, the static gate's correction route and the poison-before-empty kill, are unreviewed until the handback. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, widens Q3's `model analyze-computations` to `ValueAsDate(F, FirstDay|LastDay)` and the constructor `DateRange(S, E)`, which FC7 admitted into the generator's rules while Q3 kept refusing them, as [FC7d `temporal`](../MODEL-ANALYSIS-CONTRACT.md#fc7d-temporal) bounds them: in a table's preconditions and operations, and in a computed operand's table, transitively, each operand a plain field read, at the positions the contract lists. Q3 now refuses such a table with the feature `computationConstruct` and the detail `<target>: valueAsDate` or `<target>: dateRangeConstructor`; those refusals retire at those positions only, and every other position keeps them.

A shape the Kernel model check refuses keeps that refusal. A starred, filtered, keyed or semantic-index operand, and an operand in a model with one repeatable group below another, keep their refusals. Every other refusal stays as Q3 draws it after the requests the starting revision lands.

The work starts from a12-dmkits' head when the owner carries it; if FC7d's `aggregates` request is carried first, from the revision that lands it. Q3's five questions, the scan account, the derived-model replay and the result's layout stay unchanged in meaning.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Which table, the questions, the searched documents, the result | [Q3](../MODEL-ANALYSIS-CONTRACT.md#q3-computation-tables) and [FC1 `tables`](../MODEL-ANALYSIS-CONTRACT.md#fc1-tables), as the FC1b requests leave them | [`ComputationTableControlLocks`](../../A12Kernel/Reference/Dm/ComputationTableControlLocks.lean) |
| What is admitted, how it reads, and what is measured | [FC7d `temporal`](../MODEL-ANALYSIS-CONTRACT.md#fc7d-temporal) | — |
| The resolved day, the constructed pair, their empty, reversed and poisoned reads, and the static classes | [spec/05 §6.3](../../spec/05-dates-and-time.md#63-valueasdate), [§8.4](../../spec/05-dates-and-time.md#84-construction-and-equality), [spec/09 §4](../../spec/09-computations.md#4-the-stored-form--a-computed-value-lands-as-a-string-in-the-targets-shape) | [`ComputationTableDateRangeLocks`](../../A12Kernel/Reference/Dm/ComputationTableDateRangeLocks.lean) |
| Controls | the [temporal capture](../sources/fc1b-computation-table-probes.md#src-fc7d-table-temporal) | the same |

In short:
- `ValueAsDate` resolves a month-only value to its month's first day or its leap-aware last day, a year-only value to January 1 or December 31, and a full value to itself.
- An empty source or an omitted year gives no Date: a comparison over it is UNKNOWN, `DifferenceInDays` reads 0, and an operation computes nothing.
- In a condition, the constructor is the pair `(S, E)` as written, compared endpoint by endpoint. A reversed pair compares and never aborts. An empty endpoint leaves the comparison UNKNOWN, and a poisoned endpoint aborts it, also beside an empty one.
- As an operation, the constructor computes `S/E`. It computes nothing when an endpoint is empty, a reversed pair is a rejected attempt whose readers abort, and a poisoned endpoint poisons the target, before an empty one.

The pointers decide where this summary is shorter.

## Responsibilities

- **Admission.** A table outside the widened fragment keeps its refusal, its detail naming the target and the refused construct, as today. A construct the interpreter does not evaluate in a computation is refused as Q3 draws it today, and the handback lists each such construct.
- **a12-dmkits** encodes the questions over these reads and replays each witness, as for Q3. Where its interpreter's or its static gate's account differs from the capture below, that component is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **This repository** owns the semantics in `spec/` and the contract in FC7d, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code. [`SPEC-2026-11-24-02`](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-24-02) carries the capture's new static classes and runtime readings, and this request's handback settles it.

## Versioned bytes of a result

Q3's `computationContractRevision`, and the schema constant naming it, read the a12-kernel-lean revision the sending message pins. A newly admitted target's result has Q3's per-target layout. Nothing else changes, the generator's own results and their `profile` included.

## Acceptance gates

1. **Controls.** For the retained model [`QTemporal.json`](../../evidence/kernel-31.3.1/captures/fc7d-table-temporal-2026-11-24/QTemporal.json), at the clock `2026-11-14T23:30:00.700Z`, each target answers as the table states, "yes" being `verifiedSat` and "no" `solverReportedUnsatWithinBounds`.

   The lock judges the captured documents, every one searched, which hold a witness for every "yes". They are a document without the root group and an empty root, then these, each written as its filled cells:
   - month-only and full sources: `PD` `2024-02-00` with `Ref` `2024-02-01`, `2024-02-29` or `2024-02-02`; `PD` `2024-00-00` with `Ref` `2024-12-31` or `2024-01-01`; `PD` `2024-03-15` with `Ref` `2024-03-15`; `Ref` `2024-02-01` alone;
   - year-optional sources: `PY` `0000-00-00`, `2024-00-00` or `2023-00-00`, each with `Ref` `2024-01-01`;
   - constructed ranges: `S` `2024-01-01`, `E` `2024-01-31` and `Rg` `2024-01-01/2024-01-31`, then the same with `E` `2024-01-30`, without `S`, without `E`, and without `Rg`; `S` `2024-02-01`, `E` `2024-01-01` and `Rg` `2024-01-01/2024-02-01`;
   - computed endpoints: `A` 1, `S` `2024-01-01`, `E` `2024-01-31` and `Rg` `2024-01-02/2024-01-31`; `A` 3 with the first range's cells, then the same without `E`;
   - rows: `Ref` `2024-02-01` with `R`'s second row holding `PDr` `2024-02-00`, then its first.

   `RowVfT` is in `R`'s rows, answering over every row of every searched document; every other target is in the root.

   | Target | `guarded` | `selected(1)`, `selected(2)` | `overlap(1, 2)` | `gap` | `aborts` |
   |---|---|---|---|---|---|
   | `VfLtT`, `VfGeT`, `VfEqT`, `VlLeapT`, `VlDecT`, `VfYearT`, `VFullT`, `VSpanT`, `VyLtT`, `VfDiffT`, `VfDiffET`, `VfAddT`, `DrEqT`, `DrNeT`, `DrRevT`, `RdVfT`, `RdVlT`, `RdSpanT`, `RdYearT`, `RdVfET`, `RdVyET`, `RowVfT` | yes | yes, yes | yes | no | no |
   | `VfEmptyT`, `DrRevEqT`, `DrNeRgEmptyT`, `DrNeEmptyT` | yes | no, yes | no | no | no |
   | `DrCsT`, `RdDrT`, `RdDrNoET`, `RdDrNoST`, `RdDrCT` | yes | yes, yes | yes | no | yes |

   A question asks whether some document has its property, so a control separates an account only where its first alternative holds on no document under that account. `VSpanT`'s and `RdSpanT`'s first alternatives hold only for a 2024 February month-only value, the last day 28 days after the first; `VfYearT`'s and `RdYearT`'s only for the year-only value `2024-00-00`; `VFullT`'s only for a full value on a 15th. `DrRevT`'s holds only for a reversed construction, and `DrRevEqT`'s never, a reversed pair never equalling a stored ordered range; `DrNeRgEmptyT`'s and `DrNeEmptyT`'s never, `!=` beside an empty side not holding. `VlLeapT`, `VlDecT` and `RdVlT` hold on a full value too, so they separate no reading of the last day. `RdDrCT`'s requires `E` more than 9 days after `S`, so `CS`, `S` shifted by one day under the precondition `[CN] >= 0`, never passes `E`, and only `CN`'s poison at `A` 3 aborts it. `RowVfT`'s holds only at `R`'s second row, by its `CurrentRepetition` conjunct.

   The model's other computed targets (`CN`, `CS`, `Vf`, `Vl`, `Vy`, `Dr`, `DrC`, and each table's `…Guard`, `…Alt<i>` and their status probes `…S`) are admitted targets too, and a refusal of one fails this gate; their answers are not gated, and gate 3 covers their rows.
2. **Witness agreement.** Every witness of gate 1 shows its claim under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `compute` at the same clock, under kernel 31.3.1, both strategies agreeing.
3. **Interpreter agreement.** The interpreter's computed outcomes, formal-error channel and validation codes equal the Kernel's on every one of the 23 rows of the [temporal capture](../../evidence/kernel-31.3.1/captures/fc7d-table-temporal-2026-11-24), read from this repository at the pinned revision, and a12-dmkits' static gate gives the capture's model-check class on each of the capture's 23 one-computation models (`model-check.json`). Equality is required.
4. **Seeded mutations.** Each mutant below is planted in the generator's admission or encoding, with the replay unchanged, and is killed by a control answer. A kill is any answer other than the expected one, a refusal and `replayRejected` included. The list is closed: it is this gate's whole denominator. Every entry was checked against the expected answers by enumerating the documents whose `ValueAsDate` sources and `Ref` take every value in 2023 and 2024, a non-leap and a leap year, and whose range cells take every value in a fifteen-day window, `A` over its bounds; no kill depends on the year beyond its being a leap year or not.
   - The request's admission still refused for `ValueAsDate`: killed by every target reading it; for the constructor: by every target reading it.
   - `FirstDay` and `LastDay` swapped: killed by the `selected(1)` of `VSpanT`, `VfYearT`, `RdSpanT` and `RdYearT`; swapped in the operation only: by `RdSpanT`'s and `RdYearT`'s.
   - A month-only `LastDay` ignoring leap years: killed by `VSpanT`'s and `RdSpanT`'s `selected(1)`; in the operation only: by `RdSpanT`'s.
   - A year-only value completed as January, or its last day as December 1: killed by `VfYearT`'s and `RdYearT`'s `selected(1)`; completed as January in the operation only: by `RdYearT`'s.
   - A full value read as UNKNOWN, or its first day as its month's first: killed by `VFullT`'s `selected(1)`.
   - An empty source read as a Date: killed by `VfEmptyT`'s and `RdVfET`'s `selected(1)`; computing a Date in the operation only: by `RdVfET`'s.
   - `DifferenceInDays` over an empty source read as UNKNOWN: killed by `VfDiffET`'s `selected(1)`.
   - An omitted year completed: killed by `RdVyET`'s `selected(1)`, in either the comparison and the operation or the operation only.
   - Every value of a year-optional source read as UNKNOWN: killed by `VyLtT`'s `selected(1)`.
   - An omitted year aborting a comparison: killed by `VyLtT`'s `aborts`.
   - A month-only or year-only `LastDay` resolved to the next period's first day: killed by the `selected(1)` of `VSpanT`, `VfYearT`, `RdSpanT` and `RdYearT`.
   - `AddDays` over a resolved day read as UNKNOWN: killed by `VfAddT`'s `selected(1)`.
   - The operation computing nothing: killed by the `selected(1)` of `RdVfT`, `RdVlT`, `RdSpanT` and `RdYearT`.
   - The constructor read as UNKNOWN in a condition: killed by the `selected(1)` of `DrEqT`, `DrNeT`, `DrRevT` and `DrCsT`.
   - A reversed construction aborting in a condition: killed by the `aborts` of `DrEqT`, `DrNeT`, `DrRevT`, `DrRevEqT` and `DrNeEmptyT`; read as UNKNOWN: by `DrRevT`'s `selected(1)`; swapped into start-before-end order: by `DrRevEqT`'s.
   - An empty endpoint read as an open bound: killed by `DrNeEmptyT`'s `selected(1)`; `!=` beside an UNKNOWN side read as true: by `DrNeEmptyT`'s and `DrNeRgEmptyT`'s; beside an empty stored range only: by `DrNeRgEmptyT`'s.
   - A poisoned endpoint read as empty in a condition: killed by `DrCsT`'s `aborts`. Reading it as empty only beside an empty endpoint is killed by no control; gate 3's `csPoiNoE` row guards that order.
   - The constructor operation computing nothing: killed by the `selected(1)` of `RdDrT` and `RdDrCT` and the `aborts` of `RdDrT`, `RdDrNoET` and `RdDrNoST`.
   - A reversed construction computed as its value, as nothing or swapped into order: killed by the `aborts` of `RdDrT`, `RdDrNoET` and `RdDrNoST`.
   - An empty endpoint computing a range: killed by `RdDrNoET`'s and `RdDrNoST`'s `selected(1)`.
   - A poisoned endpoint computing nothing: killed by `RdDrCT`'s `aborts`.
   - From a row's table, `ValueAsDate` reading the first row: killed by `RowVfT`'s `selected(1)`.

   Beyond the list, each assumed alike, **unverified**, as the contract's `measured` states: a day-optional source, other spellings, date fragments, interpreted ranges and a Base Year, `LastDay` of a year-optional source, an omitted year under `>=` (UNKNOWN and false unseparated), a year-only value of a year-optional source alone read as UNKNOWN, a row's `ValueAsDate` reading the last row, the operation's poisoned endpoint beside an empty one, and every placement but the root's tables and operations and one precondition in `R`'s rows.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs gates 1 to 4. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, Q3's re-pinned to this request's contract revision. A gate or test expecting a refusal this request retires moves to a position that stays refused, such as `ValueAsDate` over a Date field with an optional day, month or year as `DateTime`'s Date argument, which the model check admits by [spec/05 §6.3](../../spec/05-dates-and-time.md#63-valueasdate) and Q3 refuses per target under `valueAsDate`, so a check that a refusal carries through a computed operand survives, and the handback lists each. It reports:
- per control target, each answer and its witness;
- the mutation kill table;
- the list of constructs refused for want of interpreter support;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

The rest of FC7d: pattern conditions, patterned declarations and `FieldValueAsNumber` over a String (`patterns`), and the group-list pair over a starred field and the starred category (`starred`). Also excluded: the overlap operators over constructed ranges, which the model check refuses; nested repetition; keyed and semantic-index operands; documents holding formally invalid values or leaving a required cell empty; a computed field's stored value; partial validation; and certified UNSAT.
