# FC1b: dates and times in a12-dmkits' computation-table analysis

> **Status:** temporary upstream proposal, the `temporal` request of item FC1b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, widens Q3's `model analyze-computations` to tables over dates and times, as [FC1b `temporal`](../PLAN.md#q2-full-coverage-programme) bounds them:
- **reads:** a table whose preconditions or operations read a temporal field, a temporal constant, `Today`, `Now` or `BaseYear`, or a temporal operator, constructor, shift, difference or extractor, refused today as `temporal field`, `constant` or the profile's temporal operator check;
- **targets:** a Date, Time, DateTime or DateRange target, refused today as `target kind`;
- **world:** Q3 takes a clock as Q2's operations do, the fixed default when none is given, and runs its encoding and its replay at that clock in the model's zone and Base Year.

A date fragment counts as a Date. The `DateRange` constructor and `ValueAsDate` stay refused, as in Q2, until FC7. A model zone the interpreter lacks refuses the model, as Q2 does, `interpreterSupport` with the detail `timeZone:<id>`. A Base Year outside 1 to 9999 refuses as `computationConstruct` each table that reads or computes a temporal value, not the model, until FC2b. Every other refusal stays as Q3 draws it, but for four stored forms that stay refused per table the same way, for a table whose target or a computed operand it reads takes one:
- two that [spec/09 §4.2](../../spec/09-computations.md#42-temporal-targets) leaves unstated: a Time-valued operation into a target whose effective format is not `HH:mm:ss`, and a DateRange target declaring an interpretation of year in a model without a Base Year;
- two whose rendering [spec/05](../../spec/05-dates-and-time.md) states fails the whole compute call: a Date target computed through a shift whose amount is negative or not a constant, which can land on 29 February of a common year of era ([§2.7](../../spec/05-dates-and-time.md#27-calendar-basis)), and a day-month Date target under a common Base Year fed by a year-bearing Date ([§3.1](../../spec/05-dates-and-time.md#31-date)), the result of any shift counting as year-bearing whatever its source and amount, since a shifted yearless value keeps the year it reaches, while a direct copy of a yearless Date does not.

The work builds on FC1b's `admission` and `index` requests, sent as `a12-kernel-lean-agent-20261115T072524Z-fc1b-admission` and `a12-kernel-lean-agent-20261115T080800Z-fc1b-index`, and on the generator's temporal account as FC2's handback left it at `853d6eca7`; it starts from the revision that lands both requests, or rebases on it if it starts earlier. Q3's five questions, the scan account, the derived-model replay and the result's layout stay unchanged in meaning except as below.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Which table, the questions, the searched documents, the result | [Q2-P12](../PLAN.md#q2-preparation-checklist) and FC1 `tables`, as FC1b `admission` and `index` leave them | [`ComputationTableControlLocks`](../../A12Kernel/Reference/Dm/ComputationTableControlLocks.lean) |
| What is admitted, the world, and why it is sound | [FC1b `temporal`](../PLAN.md#q2-full-coverage-programme), FC2's `world` and `domains` | — |
| A temporal read, a temporal target's stored form and its read back | [spec/05](../../spec/05-dates-and-time.md), [spec/09 §4](../../spec/09-computations.md#4-the-stored-form--a-computed-value-lands-as-a-string-in-the-targets-shape) | [`ComputationTableTemporalLocks`](../../A12Kernel/Reference/Dm/ComputationTableTemporalLocks.lean) |
| A Date leaving the runtime range in a computation | [spec/05 §2.7](../../spec/05-dates-and-time.md#27-calendar-basis) and [§3.1](../../spec/05-dates-and-time.md#31-date), [SPEC-2026-11-15-04](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-15-04) | the same |
| Controls | [temporal tables](../sources/fc1b-computation-table-probes.md#src-fc1b-table-temporal) | the same |

In short:
- `Today` is the clock's day in the model zone, `Now` the clock's instant. Q3's searched documents keep FC2's temporal domains, each temporal cell unfilled or holding a stored text the model's world admits.
- A temporal read follows the generator's temporal account, as Q2's rules do, an empty temporal operand falling through rather than poisoning. A shift, or a constructed Date whose model-zone midnight leaves the runtime range, is a runtime failure: a precondition reaching it aborts the scan, and an operation reaching it clears the target with `berechnungsWertFehler`, a reader of that target reading poison, as the capture's status probes show. An unreal constructed Date is no value. Q2's temporal sample-safety check does not apply, since Q3 searches no computed cell.
- A computed temporal target stores its value in its declared format, and a reader reads that stored form, a yearless one completed as spec/05 completes a stored text, from the Base Year where one is declared, never from the expression. A value the target's format cannot hold, such as a five-digit year, is a rejected attempt, poison to its readers.

The pointers decide where this summary is shorter.

## Responsibilities

- **Admission.** A table outside the widened fragment keeps the `computationConstruct` refusal, its detail naming the target and the refused construct, as today. A construct the interpreter does not evaluate in a computation is refused as Q3 draws it today, and the handback lists each such construct.
- **a12-dmkits** encodes the questions over temporal tables and replays each witness at the run's clock, as for Q3. Where its interpreter's account differs from the capture below, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **This repository** owns the semantics in `spec/` and the contract in FC1b, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Versioned bytes of a result

Q3's `computationContractRevision`, and the schema constant naming it, read the a12-kernel-lean revision the sending message pins. Each per-target result, a refused one included, records its run's `clock` as Q2's results record it, and the result schema requires it; nothing else in Q3's per-target layout changes. The generator's own results, their `profile` included, are unchanged.

## Acceptance gates

1. **Controls.** For the retained models [`QTemporal.json`](../../evidence/kernel-31.3.1/captures/fc1b-table-temporal-2026-11-15/QTemporal.json) and [`QTemporalBy.json`](../../evidence/kernel-31.3.1/captures/fc1b-table-temporal-2026-11-15/QTemporalBy.json), analysed at the clock `2026-11-14T23:30:00.700Z`, each target answers as the table states, "yes" being `verifiedSat` and "no" `solverReportedUnsatWithinBounds`. The lock judges the captured documents full validation leaves without a finding, which hold a witness for every "yes"; they cover `D` absent, in January and on each side of the range boundary, of 15 November 2026 and of 1 March 2024, `9999-12-31`, `Dd` absent, 17, 18 and the unreal 30, `H`, `DT1` and `R1` absent and at each side of their constants, and `Ys` absent and at a year end. Each target lies in the root `Probe`.

   | Target | `guarded` | `selected(1)`, `selected(2)` | `overlap(1, 2)` | `gap` | `aborts` |
   |---|---|---|---|---|---|
   | `DayT` | yes | yes, yes | yes | yes | no |
   | `NowT` | yes | yes, yes | no | yes | no |
   | `ShiftT` | yes | yes, no | no | yes | yes |
   | `CtorT` | yes | yes, no | no | yes | yes |
   | `UnrealT` | yes | yes, yes | no | yes | no |
   | `EReadT` | yes | yes, yes | no | yes | yes |
   | `TmReadT` | yes | yes, yes | no | yes | no |
   | `DtReadT` | yes | yes, yes | no | yes | no |
   | `RgReadT` | yes | yes, yes | no | yes | no |
   | `YlReadT`, in `QTemporalBy` | yes | yes, no | no | yes | no |

   The models' other computed targets (`E`, `Tm`, `Dt`, `Rg`, `Yl`, and each table's `…Guard`, `…Alt<i>` and their status probes `…S`) are admitted targets too; their answers are not gated.
2. **Witness agreement.** Every witness of gate 1 shows its claim under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `compute` at the same clock, under kernel 31.3.1, both strategies agreeing.
3. **Interpreter agreement.** The interpreter's computed outcomes and formal-error channel, and its validation codes, equal the Kernel's on every row of the [capture](../../evidence/kernel-31.3.1/captures/fc1b-table-temporal-2026-11-15)'s two models, each read from this repository at the pinned revision. Equality is required; the ledger's per-row record of a differing account does not suffice here. For these rows this is the acceptance of [SPEC-2026-11-15-04](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-15-04).
4. **Seeded mutations.** Each mutant below is planted in the generator's admission or encoding, with the replay unchanged, and is killed by a control answer. A kill is any answer other than the expected one, a refusal and `replayRejected` included.
   - A table still refused for a temporal read: killed by `DayT`.
   - A table still refused for a temporal target: killed by `EReadT`.
   - The run's clock replaced by a fixed default, such as the encoder's own: killed by `DayT`'s `overlap`, since no `D` both precedes that default's day and follows 15 November 2026.
   - `Today` taken as the clock's UTC day rather than the model zone's: killed by `DayT`'s `overlap`.
   - A shift leaving the runtime range read as a value: killed by `ShiftT`'s `aborts`.
   - A constructed Date leaving the runtime range read as unreal: killed by `CtorT`'s `aborts`.
   - An unreal constructed Date read as a failure: killed by `UnrealT`'s `aborts`.
   - A Date target's five-digit year stored as a value: killed by `EReadT`'s `aborts`.
   - A computed Time stored as no value: killed by `TmReadT`'s `selected`.
   - A reader of a yearless target reading the expression's year: killed by `YlReadT`'s `selected(2)`.

   Two seams change no control's answer deterministically. A clock ignored in favour of the host's changes `DayT`'s answers only on a host day before 15 November 2026, and on a later one only through a witness's replay; the clock reaches the encoder, the support audit and the replay alike. An inverted DateRange copied into a target is excluded by validation from every searched document. Both stay unguarded, and the handback states how the clock reaches the encoding and the replay.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs gates 1 to 4. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, Q3's re-pinned to this request's contract revision. It reports:
- per control target, each answer and its witness;
- the mutation kill table;
- the list of constructs refused for want of interpreter support;
- per SPEC entry of gate 3, the interpreter's agreement or correction;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

The rest of [FC1b](../PLAN.md#q2-full-coverage-programme): declarations and reads across row scopes, joins and row-ranging aggregates, the group reads the replay disturbs, Custom targets, and constructs the profile refuses in a table's own preconditions and operations. Also excluded: the `DateRange` constructor and `ValueAsDate` (FC7); a Base Year outside 1 to 9999 (FC2b); documents holding formally invalid values or leaving a required cell empty; a computed field's stored value; partial validation; and certified UNSAT.
