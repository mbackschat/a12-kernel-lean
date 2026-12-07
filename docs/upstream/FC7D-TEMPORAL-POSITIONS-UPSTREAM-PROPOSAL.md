# FC7d: `ValueAsDate` at the remaining Date positions and the constructor beside a computed range in a12-dmkits' computation-table analysis

> **Status:** temporary upstream proposal, the `temporal-positions` request of item FC7d of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Undry-run. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, widens Q3's `model analyze-computations` to the positions [FC7d `temporal-positions`](../MODEL-ANALYSIS-CONTRACT.md#fc7d-temporal-positions) admits: `ValueAsDate(F, FirstDay|LastDay)` as the Date operand of `AddMonths` and `AddYears`, in either slot of `DifferenceInMonths` and `DifferenceInYears` and as `DateTime`'s Date argument, and the constructor `DateRange(S, E)` compared with a computed DateRange target. Q3 now refuses those tables under `valueAsDate` or `dateRangeConstructor`, as FC7d `temporal` left them; those refusals retire at these positions only, and every other position keeps them.

A shape the Kernel model check refuses keeps that refusal, among them `AddHours` and `DifferenceInHours` over `ValueAsDate`. Every other refusal stays as Q3 draws it after the requests the starting revision lands.

The work starts from the newest a12-dmkits revision the requests before it land when the owner carries it. Q3's five questions, the scan account, the derived-model replay and the result's layout stay unchanged in meaning.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Which table, the questions, the searched documents, the result | [Q3](../MODEL-ANALYSIS-CONTRACT.md#q3-computation-tables) and [FC1 `tables`](../MODEL-ANALYSIS-CONTRACT.md#fc1-tables), as the FC1b requests leave them | [`ComputationTableControlLocks`](../../A12Kernel/Reference/Dm/ComputationTableControlLocks.lean) |
| What is admitted, how it reads, and what is measured | [FC7d `temporal-positions`](../MODEL-ANALYSIS-CONTRACT.md#fc7d-temporal-positions), building on [`temporal`](../MODEL-ANALYSIS-CONTRACT.md#fc7d-temporal) | — |
| The resolved day under shifts, differences and `DateTime`, and the constructor beside a computed range | [spec/05 §6.3](../../spec/05-dates-and-time.md#63-valueasdate) and [§8.4](../../spec/05-dates-and-time.md#84-construction-and-equality), changed by [SPEC-2026-12-04-01](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-12-04-01) | [`ComputationTableDateRangeLocks`](../../A12Kernel/Reference/Dm/ComputationTableDateRangeLocks.lean) |
| Controls | the [positions capture](../sources/fc1b-computation-table-probes.md#src-fc7d-temporal-positions) | the same |

In short, the pointers deciding where this is shorter:
- Each newly admitted call reads `ValueAsDate`'s resolved day as any Date. `AddMonths` clamps, so a 2024 January's last day shifted by a month is `2024-02-29`. `AddYears` corrects into a leap February, so a 2023 February's last day shifted by a year is `2024-02-29`. The differences count completed periods from the named day, and `DateTime` takes the resolved day rather than its argument's earliest completion.
- An unfilled source's month or year difference reads 0, as its day difference does; an omitted year's year shift computes nothing.
- Compared with a computed range, on either side, the constructor reads the range's stored form; a rejected or poisoned attempt of that range aborts the reader.

## Responsibilities

- **Admission.** A table outside the widened fragment keeps its refusal, its detail naming the target and the refused construct, as today. A construct the interpreter does not evaluate in a computation is refused as Q3 draws it today, and the handback lists each such construct.
- **a12-dmkits** encodes the questions over these reads and replays each witness, as for Q3. Where its interpreter's or its static gate's account differs from the capture below, that component is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **This repository** owns the semantics in `spec/` and the contract in FC7d, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code. [SPEC-2026-12-04-01](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-12-04-01) carries the capture's static classes and runtime readings, and this request's handback settles it.

## Versioned bytes of a result

Q3's `computationContractRevision`, and the schema constant naming it, read the a12-kernel-lean revision the sending message pins. A newly admitted target's result has Q3's per-target layout. Nothing else changes, the generator's own results and their `profile` included.

## Acceptance gates

1. **Controls.** For the retained model [`QTempPos.json`](../../evidence/kernel-31.3.1/captures/fc7d-temporal-positions-2026-12-04/QTempPos.json), at the clock `2026-11-14T23:30:00.700Z`, each target answers as the table states, "yes" being `verifiedSat` and "no" `solverReportedUnsatWithinBounds`.

   The lock judges the captured documents, every one searched, which hold a witness for every "yes". They are a document without the root group and an empty root, then these, each written as its filled cells:
   - month-only, year-only, full and empty sources: `PD` `2024-02-00` with `Ref` `2024-03-01`; `PD` `2024-01-00` with `Ref` `2024-02-29`; `PD` `2023-02-00` with `Ref` `2024-02-29`; `PD` `2024-00-00` with `Ref` `2025-06-01`; `PD` `2024-03-15` with `Ref` `2024-04-15`; `Ref` `2024-01-01` alone;
   - year-optional sources: `PY` `2023-00-00` or `0000-00-00`, each with `Ref` `2024-01-01`;
   - `DateTime`: `PD` `2024-02-00`, `Tm` `12:00:00` and `DTf` `2024-02-29T12:00:00`;
   - ranges: `S` `2024-01-01` with `E` `2024-01-31`, then with `E` `2024-01-01`; `S` `2024-02-01` with `E` `2024-01-01`; `A` 3 with `S` `2024-01-01` and `E` `2024-01-31`.

   Every target is in the root.

   | Target | `guarded` | `selected(1)`, `selected(2)` | `overlap(1, 2)` | `gap` | `aborts` |
   |---|---|---|---|---|---|
   | `AmFT`, `AmLT`, `AyLT`, `AyPyT`, `DmFT`, `DyLT`, `DmET`, `DyET`, `DtLT`, `DtEqT`, `RdDmT`, `RdDyET`, `RdDtT`, `RdDtEqT` | yes | yes, yes | yes | no | no |
   | `RdAmT`, `RdAyT`, `RdAyET` | yes | yes, yes | yes | no | not gated |
   | `CtorEqCT`, `CEqCtorT`, `CtorNeCT` | yes | yes, yes | yes | no | yes |
   | `CtorEqCNoT` | yes | no, yes | no | no | yes |

   A question asks whether some document has its property, so a control separates an account only where its first alternative holds on no document under that account. The first alternatives, `NF` standing for `ValueAsDate(PD, FirstDay) != ValueAsDate(PD, LastDay)`, which holds only for a month-only or year-only value:
   - `AmFT`: `AddMonths` of `PD`'s first day equal to `Ref`, with `NF` and `Ref` on a first of the month.
   - `AmLT`: `AddMonths` of `PD`'s last day equal to `Ref`, with `NF` and `Ref` on February 29.
   - `AyLT`: `AddYears` of `PD`'s last day equal to `Ref`, with `NF` and `Ref` on February 29.
   - `AyPyT`: `AddYears` of `PY`'s first day equal to `Ref`.
   - `DmFT`, `DyLT`: the month, then year, difference from `PD`'s first day to `Ref` 1 and from its last day 0.
   - `DmET`, `DyET`: the month, then year, difference over an unfilled `PD` and a filled `Ref` equal to 0.
   - `DtLT`: `DateTime` of `PD`'s last day and `Tm` after that of its first day; `DtEqT`: the former equal to `DTf`, with `NF`.
   - `CtorEqCT`: `DateRange(S, E)` equal to `Dr`, `S` before `E`; `CEqCtorT`: `Dr` equal to the construction; `CtorNeCT`: the construction unequal to `DrC`; `CtorEqCNoT`: equal to `DrC`, which never holds, `DrC` starting a day after `S`.
   - `RdAmT`: `Am` equal to `Ref`, with `NF` and `Ref` on a 29th; `RdAyT`: `Ay` filled and equal to `Ref`; `RdAyET`: `Ay` unfilled beside a filled `PY`; `RdDmT`: `Dm` equal to 1, with `NF` and `Ref` on a first; `RdDyET`: `Dy` equal to 0 beside an unfilled `PD` and a filled `Ref`; `RdDtT`: `Dt` after `DateTime` of `PD`'s first day and `Tm`; `RdDtEqT`: `Dt` equal to `DTf`, with `NF`.

   The computed operands: `CN`, poison at `A` 3; `CS`, `S` shifted by a day under `[CN] >= 0`; `Dr`, `DateRange(S, E)`; `DrC`, `DateRange(CS, E)`; `Am`, `AddMonths` of `PD`'s last day by 1; `Ay`, `AddYears` of `PY`'s first day by 1; `Dm`, the month difference from `PD`'s first day to `Ref`; `Dy`, the year difference from its last day to `Ref`; `Dt`, `DateTime` of its last day and `Tm`. They and each table's `…Guard`, `…Alt<i>` and their status probes `…S` are admitted targets too, and a refusal of one fails this gate; their answers are not gated, and gate 3 covers their rows. `Sa`, `Ref` shifted by `AddDays` by `Dm`'s difference, draws FC1b's `unstated forms` refusal of a nonconstant Date shift, and `RdSaAlt1`, whose precondition reads it, its probe `RdSaAlt1S` and `RdSaT` fall with it; these four refusals are expected, and `RdSaGuard`, `RdSaGuardS`, `RdSaAlt2` and `RdSaAlt2S` stay admitted. `RdAmT`'s, `RdAyT`'s and `RdAyET`'s `aborts` is not gated: a shift of `PD` or `PY` in year 9999 reaches year 10000, whose rejection this request does not measure.
2. **Witness agreement.** Every witness of gate 1 shows its claim under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `compute` at the same clock, under kernel 31.3.1, both strategies agreeing.
3. **Interpreter agreement.** The interpreter's computed outcomes, formal-error channel and validation codes equal the Kernel's on every one of the 15 rows of the [positions capture](../../evidence/kernel-31.3.1/captures/fc7d-temporal-positions-2026-12-04), read from this repository at the pinned revision, and a12-dmkits' static gate gives the capture's model-check class on each of its 19 one-computation models (`model-check.json`). Equality is required.
4. **Seeded mutations.** Each mutant below is planted in the generator's admission or encoding, with the replay unchanged, and is killed by a control answer. A kill is any answer other than the expected one, a refusal and `replayRejected` included. The list is closed: it is this gate's whole denominator. Each kill was argued, not enumerated, against every value the table's other cells can take, since the solver chooses them.
   - The request's admission still refused: killed by every target reading a newly admitted position.
   - A month or year shift over `ValueAsDate` read as UNKNOWN: killed by the `selected(1)` of `AmFT`, `AmLT`, `AyLT` and `AyPyT`; in the operation only: by `RdAmT`'s and `RdAyT`'s.
   - A month or year difference over it read as UNKNOWN: killed by `DmFT`'s and `DyLT`'s `selected(1)`; a month difference in the operation only: by `RdDmT`'s, a year difference's being unseparated there.
   - `FirstDay` and `LastDay` swapped under a shift or difference: killed by the `selected(1)` of `AmFT`, `AmLT`, `AyLT`, `DmFT` and `DyLT`, no last day shifting to a first of the month and no first day to a February 29; in the operation only: by `RdAmT`'s.
   - `AddMonths` carrying an overflow into the next month: killed by `AmLT`'s `selected(1)`.
   - `AddYears` keeping February 28 in a leap year: killed by `AyLT`'s `selected(1)`.
   - An unfilled source's month or year difference read as UNKNOWN: killed by `DmET`'s and `DyET`'s `selected(1)`. Computing nothing in the operation is unseparated: `RdDyET`'s `[Dy] == 0` reads an empty `Dy` as `0`.
   - An omitted year's year shift computing a value: killed by `RdAyET`'s `selected(1)`.
   - A known year-optional value read as UNKNOWN under a year shift: killed by `AyPyT`'s and `RdAyT`'s `selected(1)`.
   - `DateTime` over `ValueAsDate` taking its argument's earliest completion: killed by `DtLT`'s `selected(1)`; in the operation only: by `RdDtT`'s. Read as UNKNOWN: by those and `DtEqT`'s and `RdDtEqT`'s.
   - The constructor beside a computed range read as UNKNOWN: killed by the `selected(1)` of `CtorEqCT`, `CEqCtorT` and `CtorNeCT`; read as always equal: by `CtorEqCNoT`'s.
   - A computed range's rejected or poisoned attempt read as empty beside the constructor: killed by the `aborts` of `CtorEqCT`, `CEqCtorT`, `CtorNeCT` and `CtorEqCNoT`.

   `DtEqT` and `RdDtEqT` separate no reading of the day, `DTf` being free; gate 3's `dtLast` row guards it for the interpreter. Beyond the list, each assumed alike, **unverified**, as the contract's `measured` states: a day-optional source, a Base Year, a negative difference, shift amounts other than 1, a Berlin gap label, `DateTime` over an omitted year, and every placement but the root's tables and operations.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs gates 1 to 4. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, Q3's re-pinned to this request's contract revision. A gate or test expecting a refusal this request retires, `ValueAsDate` as `DateTime`'s Date argument among them, moves to a position that stays refused, such as a `ValueAsDate` operand in a model with one repeatable group below another, and the handback lists each. It reports:
- per control target, each answer and its witness;
- the mutation kill table;
- the list of constructs refused for want of interpreter support;
- the interpreter's agreement or correction on gate 3's rows, which settles SPEC-2026-12-04-01;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

The sub-day shifts and differences over `ValueAsDate`, which the model check refuses; nested repetition; keyed and semantic-index operands; documents holding formally invalid values or leaving a required cell empty; a computed field's stored value; partial validation; and certified UNSAT.
