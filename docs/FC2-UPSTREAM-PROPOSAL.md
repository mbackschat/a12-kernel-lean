# FC2 dates and times in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the request of item FC2 of the [Q2 full-coverage programme](PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, removes the refusal of dates and times from the test data generator's operations, `model generate-test-data`, `model detect-contradictions` and its `--field` option, and `model detect-dead-rules`, under a new profile `test-data-v3`: `test-data-v2` with dates and times admitted. On 2026-11-08, 56 retained capture models were refused for a date alone ([Q2-P1 `count-excluded`](PLAN.md#q2-preparation-checklist)).

The work reuses the generator as handed back for FC1 at `ea4aead297f61b9ed3249c9140b79a001cd1a586`: `test-data-v2`'s other admission and refusals, kernel 31.3.1, DM 29.8.0, the encoder, solver protocol, model check, row bounds, Q2-P3 domains, the acceptance relations, computations as their generated rules and the interpreter replay, unchanged in meaning. Q3's request, sent separately, also builds on that generator; whichever lands second rebases on the first. The work starts from `ea4aead29` or a successor.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| What is admitted | [FC2 `admitted`](PLAN.md#q2-full-coverage-programme) | — |
| The world: clock, zone, Base Year | [FC2 `world`](PLAN.md#q2-full-coverage-programme), [spec/05 §7](../spec/05-dates-and-time.md#7-the-point-in-time-and-reference-sources), [§5](../spec/05-dates-and-time.md#5-time-zones-and-the-sub-day-difference) | the second half of [`TemporalDomainLocks.lean`](../A12Kernel/Reference/Dm/TemporalDomainLocks.lean), over the [fixed-world capture](sources/kernel-31-calibration-probes.md#src-fc2-fixed-world) |
| Each cell's domain | [FC2 `domains`](PLAN.md#q2-full-coverage-programme), [spec/05's stored temporal text](../spec/05-dates-and-time.md#stored-temporal-text), [§8.1](../spec/05-dates-and-time.md#81-declaration-and-stored-text) | the first half of [`TemporalDomainLocks.lean`](../A12Kernel/Reference/Dm/TemporalDomainLocks.lean), over the [domain capture](sources/kernel-31-calibration-probes.md#src-fc2-stored-text-domain) |
| The operators' semantics and operand gates | [spec/05](../spec/05-dates-and-time.md), its [§9.3](../spec/05-dates-and-time.md#93-operators-measured-over-every-declaration-class), and [spec/14](../spec/14-operator-reference.md)'s temporal rows | the interpreter, whose replay already judges temporal rules |
| The sample's spelling | [FC2 `sample`](PLAN.md#q2-full-coverage-programme) | gate 2's replay |
| The profile and its bytes | [FC2 `profile`](PLAN.md#q2-full-coverage-programme) | — |
| Separating controls | [FC2 `controls`](PLAN.md#q2-full-coverage-programme), [controls checkpoint](sources/kernel-31-calibration-probes.md#src-fc2-sample-controls) | [`TemporalSampleControlLocks.lean`](../A12Kernel/Reference/Dm/TemporalSampleControlLocks.lean) |

In short: a temporal cell is unfilled or holds a text the Kernel stores for its declared format in the model's zone and Base Year, written as that format's canonical rendering; `Today` is the clock's date in the model zone, `Now` the clock's instant with its milliseconds, and `BaseYear` the model's year, typed by its use. A stored skipped wall label is the label one gap later to every reader. The pointers decide where this summary is shorter.

## Responsibilities

- **a12-dmkits** encodes temporal cells and operators so that the solver's model of a rule agrees with the interpreter's evaluation; how it represents instants, labels and ranges is its choice. Its interpreter already evaluates temporal rules; where its account differs from the captures below, it is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Admission.** A temporal declaration, constant, operator, constructor, shift, difference or extractor is admitted when the model passes the 31.3.1 model check and the profile's operator, shape and interpreter-support checks admit the condition, an authored or a generated one, as they admit others. The `temporal` refusal token retires. A construct the interpreter does not evaluate is refused under `interpreterSupport` with a detail naming it, and the handback lists every such construct. Zones other than UTC and `Europe/Berlin` follow the interpreter's zone rules; no control asks them.
- **World.** Each operation takes its clock as an input instant; when none is given it uses one fixed instant, documented. The result records the clock it used. The model supplies zone and Base Year. Witness replay runs at that clock.
- **Domains and spelling.** A generated temporal value is the canonical rendering of a value in its cell's domain, so that every document the model accepts on kernel 31.3.1 has an emittable spelling.
- **Profile and bytes.** `test-data-v3` replaces `test-data-v2`, which retires.
  - `changed`: results of Q2's operations, Q2-P9's explanation, Q2-P10's fillability and Q2-P11's reachability change only their `profile`, the generator result's and Q2-P9's explanation's `contractRevision`, the schema constants naming them, and a recorded clock: the profile reads `test-data-v3`, and both contract revisions read the a12-kernel-lean revision the sending message pins. Q2-P10's and Q2-P11's own contract-revision fields keep their pins. CLI help, the option list and schema descriptions follow.
  - `unchanged`: apart from run identity (the a12-dmkits and interpreter revisions, source state and solver version), every other byte, so the earlier gates pass with only those values updated.
  - `spec-delta`: the spec changes between FC1's pin `706bb33a758d20768854800c49691e5c79b5cfd1` and this pin are [SPEC-2026-11-14-01](A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-14-01), the temporal operand gates and stored-text `RepetitionNotUnique` keys, and [SPEC-2026-11-14-02](A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-14-02), the stored-text domain and the skipped wall label; both are this request's semantic basis, and the handback states per entry whether the interpreter agreed or was corrected.
  - `gate 4`: Q2's gate 4 drops its `temporal` row; its fixture (the `TEMPORAL` entry of `ProfileGateFixtures.kt`, one Date field and no rule) is admitted and joins gates 1 and 2 as a further control whose witness replays. The other rows stay.
- **This repository** owns the semantics in `spec/` and the contract in FC2, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Public surface and result bytes

One new input: the clock of each of the four operations, as an option taking an ISO-8601 UTC instant with an optional three-digit millisecond fraction; its name, and the fixed default, are a12-dmkits'. Each result carries the clock it used; the member's name and place are a12-dmkits'. Otherwise a result over a temporal model keeps Q2's, Q2-P9's, Q2-P10's and Q2-P11's layouts under `test-data-v3`.

## Acceptance gates

1. **Controls.** For the models of the [controls capture](../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/), at the clock `2026-11-14T23:30:00.700Z`, under both acceptance relations:

   | Model | `model generate-test-data` | `model detect-contradictions` |
   |---|---|---|
   | `TToday` | `verifiedSat`, its witness `D` `2026-11-15` and `N` `2020` | no contradiction |
   | `TNow` | `verifiedSat`, its witness `T` `2026-11-14T23:30:00` | no contradiction |
   | `TLeap24` | `verifiedSat`, its witness `D` `02-29` | no contradiction |
   | `TDstU` | `verifiedSat`, its witness `T` on `2024-03-31` at hour 2 | no contradiction |
   | `TLeap23` | `solverReportedUnsatWithinBounds` | a verified explanation equal to `{/P/DFilled, /P/DMonth, /P/DDay}` |
   | `TFloor` | `solverReportedUnsatWithinBounds` | a verified explanation equal to `{/P/DFilled, /P/DYear, /P/DMonth, /P/DDay}` |
   | `TRange` | `solverReportedUnsatWithinBounds` | a verified explanation equal to `{/P/RFilled, /P/ROrder}` |
   | `TDstB` | `solverReportedUnsatWithinBounds` | a verified explanation equal to `{/P/TFilled, /P/TYear, /P/TMonth, /P/TDay, /P/THour}` |
   | Q2's former gate-4 `TEMPORAL` fixture | `verifiedSat` | no contradiction |

   And each captured single-removal model, `TLeap23`, `TFloor`, `TRange` and `TDstB` each without one of its rules, answers `verifiedSat` under `model generate-test-data`; each explanation's irreducibility is verified on the generator's own reduced models.

2. **Witness agreement.** Every gate-1 witness is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Domains and world.** The generator's temporal domains admit exactly the rows of the [domain capture](../evidence/kernel-31.3.1/captures/fc2-stored-text-domain-2026-11-14/) that carry no message, per world, all 1,614; and the interpreter's verdicts on the [fixed-world capture](../evidence/kernel-31.3.1/captures/fc2-fixed-world-2026-11-14/) and on the controls capture's `Gap` rows equal the Kernel's.
4. **Seeded mutations.** One mutant at each named seam is killed by a control answer. A kill is any answer other than the expected one, `replayRejected` included.
   - `Today` taken in UTC: killed by `TToday`.
   - `Now` truncated to whole seconds: killed by `TNow`.
   - The yearless day bound taken without the Base Year: killed by `TLeap23`.
   - The Gregorian floor dropped from the domain: killed by `TFloor`.
   - An inverted range admitted to the domain: killed by `TRange`.
   - A stored DateTime's components read from its wall label rather than its instant: killed by `TDstB`.

## Handback

The committed a12-dmkits revision and the one command that runs gates 1 to 4, together with the test data generator's gates 1 to 4 and Q2-P9's, Q2-P10's, Q2-P11's and FC1's gates, and Q3's if it has landed, still passing at that revision. Per control: each answer and its witness or explanation. The mutation kill table. The list of temporal constructs refused under `interpreterSupport`. Per SPEC entry of `spec-delta`, the interpreter's agreement or correction. A public API change as an observation. Any semantic disagreement as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

Index fields (FC3), nested repetition (FC4), relative requiredness and the global role (FC5, FC6), the refused operator shapes (FC7), patterns, custom conditions and validators (FC8, FC9), partial validation (FC10), fillability entities (FC11) and the retained corpus's closure (FC12); Q3's analysis and FC1's second request; certified UNSAT.
