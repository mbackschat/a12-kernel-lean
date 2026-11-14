# FC2 dates and times in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the request of item FC2 of the [Q2 full-coverage programme](PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, removes the refusal of dates and times from the test data generator's operations, `model generate-test-data`, `model detect-contradictions` and its `--field` option, and `model detect-dead-rules`, under a new profile `test-data-v3`: `test-data-v2` with dates and times admitted. On 2026-11-08, 56 retained capture models were refused for a date alone ([Q2-P1 `count-excluded`](PLAN.md#q2-preparation-checklist)).

The work reuses the generator as handed back for FC1 at `ea4aead297f61b9ed3249c9140b79a001cd1a586`: `test-data-v2`'s other admission and refusals, kernel 31.3.1, DM 29.8.0, the encoder, solver protocol, model check, row bounds, Q2-P3 domains, the acceptance relations, computations as their generated rules, the interpreter replay and the model check's pinned judging zone (`JUDGING_ZONE` in `KernelModelPreparation`), unchanged in meaning. Q3's request, sent separately, also builds on that generator; whichever lands second rebases on the first, and Q3's results then read `test-data-v3`. Q3's temporal refusals are Q3's own, for constructs outside its admission ([Q2-P12 `admitted`](PLAN.md#q2-preparation-checklist)), and this request leaves them unchanged. The work starts from `ea4aead29` or a successor.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| What is admitted | [FC2 `admitted`](PLAN.md#q2-full-coverage-programme) | — |
| The world: clock, zone, Base Year | [FC2 `world`](PLAN.md#q2-full-coverage-programme), [spec/05 §7](../spec/05-dates-and-time.md#7-the-point-in-time-and-reference-sources), [§5](../spec/05-dates-and-time.md#5-time-zones-and-the-sub-day-difference) | the fixed-world section of [`TemporalDomainLocks.lean`](../A12Kernel/Reference/Dm/TemporalDomainLocks.lean), over the [fixed-world capture](sources/kernel-31-calibration-probes.md#src-fc2-fixed-world) |
| Each cell's domain | [FC2 `domains`](PLAN.md#q2-full-coverage-programme), [spec/05's stored temporal text](../spec/05-dates-and-time.md#stored-temporal-text), [§8.1](../spec/05-dates-and-time.md#81-declaration-and-stored-text) | the stored-text, effective-spelling and format-less sections of [`TemporalDomainLocks.lean`](../A12Kernel/Reference/Dm/TemporalDomainLocks.lean), over the [domain](sources/kernel-31-calibration-probes.md#src-fc2-stored-text-domain), [effective-spelling](sources/kernel-31-calibration-probes.md#src-fc2-effective-spelling) and [format-less](sources/kernel-31-calibration-probes.md#src-fc2-format-less) captures |
| The operators' semantics and operand gates | [spec/05](../spec/05-dates-and-time.md), its [§9.3](../spec/05-dates-and-time.md#93-operators-measured-over-every-declaration-class), and [spec/14](../spec/14-operator-reference.md)'s temporal rows | the interpreter, whose replay already judges temporal rules |
| The sample's spelling | [FC2 `sample`](PLAN.md#q2-full-coverage-programme) | gate 2's replay |
| The profile and its bytes | [FC2 `profile`](PLAN.md#q2-full-coverage-programme) | — |
| Separating controls | [FC2 `controls`](PLAN.md#q2-full-coverage-programme), [controls checkpoint](sources/kernel-31-calibration-probes.md#src-fc2-sample-controls) | [`TemporalSampleControlLocks.lean`](../A12Kernel/Reference/Dm/TemporalSampleControlLocks.lean) and the `TSpell` and `TDateComp` sections of `TemporalDomainLocks.lean`, over the listed documents only; that the four contradictory controls accept no document at all rests on the cited spec clauses |

In short: a temporal cell is unfilled or holds a text the Kernel stores for its declared format in the model's zone and Base Year, written as that format's canonical rendering; `Today` is the clock's date in the model zone, `Now` the clock's instant with its milliseconds, and `BaseYear` the model's year, typed by its use. A stored skipped wall label is the label one gap later to every reader. The pointers decide where this summary is shorter.

## Responsibilities

- **a12-dmkits** encodes temporal cells and operators so that the solver's model of a rule agrees with the interpreter's evaluation; how it represents instants, labels and ranges is its choice. Its interpreter already evaluates temporal rules; where its account differs from the captures below, it is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Admission.** A temporal declaration, constant, operator, constructor, shift, difference or extractor is admitted when the model passes the 31.3.1 model check and the profile's operator, shape and interpreter-support checks admit the condition, an authored or a generated one, as they admit others. The `temporal` refusal token retires.
  - `interpreterSupport`: a construct the interpreter does not evaluate is refused under `interpreterSupport` with a detail naming it, and the handback lists every such construct.
  - `zones`: a model whose zone the interpreter does not support (it supports UTC, GMT and `Europe/Berlin`) is refused under `interpreterSupport`, temporal or not, since the interpreter loads no such model; the handback lists such zones, and this refusal is a `changed` result. An empty `timeZone` reads as UTC on the Kernel and in the interpreter alike and is admitted.
  - `baseYear`: a model declaring a Base Year outside 1 to 9999 is refused under `interpreterSupport` with the detail `baseYear`, temporal or not, since below 1 the Kernel faults each read completing a year with it, which this repository does not yet represent, and above 9999 its day-and-month account is measured only at 10000 ([SPEC-2026-11-14-06](A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-14-06)); this refusal is a `changed` result, and FC2b lifts it.
  - `not stated`: the `DateRange` constructor and `ValueAsDate`, whose [spec/14](../spec/14-operator-reference.md) N cell stays `not stated`, fail closed by name, as Q2-P1's other `not stated` shapes do: a12-dmkits names one refusal token per operator, and Q2's gate 4 gains one kernel-admitted fixture row per token. FC7 lifts them later.
  - `skipped midnight`: of the supported zones only `Europe/Berlin` skips a midnight, on 1893-04-01. The Kernel admits it as a stored Date and as either endpoint of a stored range ([spec/05's nonexistent wall label](../spec/05-dates-and-time.md#the-nonexistent-wall-label)); a range endpoint's reads there are not stated. The domain includes these values, replay decides, and the handback reports any `replayRejected` among them. The same holds for a skipped wall label on a DATE or TIME declared with a date-time format, whose reads are measured on DATE_TIME alone.
- **World.** Each operation takes its clock as an input instant; when none is given it uses one fixed, documented instant, never the current time (`Instant.now()`), so results stay reproducible. Every result of the four operations, over any model, records the clock it used. The model supplies zone and Base Year. Witness replay runs at that clock.
- **Domains and spelling.** A generated temporal value is the effective format's rendering of the value the text stores, so that every document the model accepts on kernel 31.3.1 has an emittable spelling. The effective format is the declared one, a format-less declaration's being its kind's default `yyyy-MM-dd`, `HH:mm:ss` or `yyyy-MM-dd'T'HH:mm:ss` ([format-less checkpoint](sources/kernel-31-calibration-probes.md#src-fc2-format-less)), but for an interpreted DateRange, whose sharing class's leader supplies format and separator ([spec/05 §8.2](../spec/05-dates-and-time.md#82-the-two-stage-runtime-reading)); an empty separator is written `/`. Behind a dotted leader a month-only field holds `15.03-20.10`, which its own format cannot write ([effective-spelling checkpoint](sources/kernel-31-calibration-probes.md#src-fc2-effective-spelling)).
- **Profile and bytes.** `test-data-v3` replaces `test-data-v2`, which retires.
  - `changed`: results of Q2's operations, Q2-P9's explanation, Q2-P10's fillability and Q2-P11's reachability change only their `profile`, the generator result's and Q2-P9's explanation's `contractRevision`, the schema constants naming them, the `zones` and `baseYear` refusals, the two `not stated` refusal tokens and the recorded clock every result gains: the profile reads `test-data-v3`, and both contract revisions read the a12-kernel-lean revision the sending message pins. Q2-P10's and Q2-P11's own contract-revision fields keep their pins, although their results gain the clock. CLI help, the option list and schema descriptions follow.
  - `unchanged`: apart from run identity (the a12-dmkits and interpreter revisions, source state and solver version), every other byte, so the earlier gates and their contract checkers pass after the profile, contract-revision, run-identity and clock-member updates.
  - `spec-delta`: the spec changes between FC1's pin `706bb33a758d20768854800c49691e5c79b5cfd1` and this pin are [SPEC-2026-11-14-01](A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-14-01), the temporal operand gates and stored-text `RepetitionNotUnique` keys, and [SPEC-2026-11-14-02](A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-14-02), the stored-text domain and the skipped wall label, besides two nonbehavioral edits, `516ed2e01f324fb6cfc9cdec46025a7ead6060a4`'s scope note in spec/05 §7 and the DateRange allowlist count, twelve, restated in [spec/05's format vocabulary](../spec/05-dates-and-time.md#the-format-vocabulary); both entries are this request's semantic basis, and the handback states per entry, on the rows its `acceptance` names, whether the interpreter agreed or was corrected.
  - `amendment`: the pin moved from `00b1eca6581be65e0a09bd578063667c208db245` for the `baseYear` refusal alone. The range up to the moved pin also holds [SPEC-2026-11-14-06](A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-14-06), report-only here since the refusal keeps its models out, and SPEC-2026-11-14-03 to -05, which FC3's request carries and this one does not.
  - `boundary`: the pin moved again on 2026-11-14 from `15d71d17839059a44fd1fe8156378950ca512723` for a12-dmkits' boundary observations ([checkpoint](sources/kernel-31-calibration-probes.md#src-fc2-year-shift-range)), adding two entries to the request's semantic basis, handled as `spec-delta`'s are: [SPEC-2026-11-14-10](A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-14-10), shift landings at year 0 and below, the year of era and the millisecond range, and [SPEC-2026-11-14-11](A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-14-11), a filtered overlap scan's lookahead in validation. SPEC-2026-11-14-07 to -09, also in that range, are FC1 `tables`' and report-only here.
  - `samples`: a sample never holds a document whose Date-valued computation lands on 29 February at a year 0 or below, for which the Kernel defines no outcome.
  - `gate 4`: Q2's gate 4 drops the `temporal` token from its row; its fixture (the `TEMPORAL` entry of `ProfileGateFixtures.kt`, one Date field and no rule) is admitted and joins gates 1 and 2 as a further control whose witness replays. The other rows stay.
- **This repository** owns the semantics in `spec/` and the contract in FC2, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Public surface and result bytes

One new input: the clock of each of the four operations. Recommended: dmtool's existing `--clock` option and its syntax, an instant as `java.time.Instant.parse` reads it, its default for these operations being the fixed instant rather than the current time. The CLI, MCP and the public API all take it. Each result carries the clock it used, truncated to milliseconds and always written `yyyy-MM-ddTHH:mm:ss.SSSZ` in UTC, whole seconds included; the member's name and place are a12-dmkits'. Otherwise every result keeps Q2's, Q2-P9's, Q2-P10's and Q2-P11's layouts under `test-data-v3`.

## Acceptance gates

1. **Controls.** For the models of the [controls capture](../evidence/kernel-31.3.1/captures/fc2-sample-controls-2026-11-14/) `TSpell` of the [effective-spelling capture](../evidence/kernel-31.3.1/captures/fc2-effective-spelling-2026-11-14/) and `TDateComp` of the [Date-computation capture](../evidence/kernel-31.3.1/captures/fc2-date-computation-2026-11-14/), every run at the clock `2026-11-14T23:30:00.700Z`, the former gate-4 fixture's and the removal models' included, and the two operations of the table under both acceptance relations:

   | Model | `model generate-test-data` | `model detect-contradictions` |
   |---|---|---|
   | `TToday` | `verifiedSat`, its witness `D` `2026-11-15` and `N` `2020` | no contradiction |
   | `TNow` | `verifiedSat`, its witness `T` `2026-11-14T23:30:00` | no contradiction |
   | `TLeap24` | `verifiedSat`, its witness `D` `02-29` | no contradiction |
   | `TDstU` | `verifiedSat`, its witness `T` on `2024-03-31` at hour 2 | no contradiction |
   | `TSpell` | `verifiedSat`, its witness `M` a `dd.MM-dd.MM` text whose end day is 20 | no contradiction |
   | `TDateComp` | `verifiedSat`, its witness `D` `2024-02-29` and `E` `2024-03-01` | no contradiction |
   | `TLeap23` | `solverReportedUnsatWithinBounds` | a verified explanation equal to `{/P/DFilled, /P/DMonth, /P/DDay}` |
   | `TFloor` | `solverReportedUnsatWithinBounds` | a verified explanation equal to `{/P/DFilled, /P/DYear, /P/DMonth, /P/DDay}` |
   | `TRange` | `solverReportedUnsatWithinBounds` | a verified explanation equal to `{/P/RFilled, /P/ROrder}` |
   | `TDstB` | `solverReportedUnsatWithinBounds` | a verified explanation equal to `{/P/TFilled, /P/TYear, /P/TMonth, /P/TDay, /P/THour}` |
   | Q2's former gate-4 `TEMPORAL` fixture | `verifiedSat` | no contradiction |

   And each captured single-removal model, `TLeap23`, `TFloor`, `TRange` and `TDstB` each without one of its rules, answers `verifiedSat` under `model generate-test-data`; each explanation's irreducibility is verified on the generator's own reduced models. `model detect-contradictions --field /P/D` over `TLeap24` gives a `goalResult` of `verifiedSat` with `D` `02-29`, `TDateComp-noEComp` answers `verifiedSat` under `model generate-test-data`, and `model detect-dead-rules` over `TDstU` answers `verifiedSat` for `/P/THour`; these two are admission checks, not temporal controls. Two runs of `model generate-test-data` over `TToday` without a clock record the same documented instant.

2. **Witness agreement.** Every gate-1 witness is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route, under kernel 31.3.1 at the same clock, both strategies agreeing. Each of its temporal texts equals the effective format's rendering of the value the interpreter stores for it; replay alone would accept a gap label such as Berlin's `2024-03-31T02:30:00`, which this check refuses.
3. **Domains and world.**
   - Domains: the interpreter accepts each row of the [domain capture](../evidence/kernel-31.3.1/captures/fc2-stored-text-domain-2026-11-14/) in that row's world exactly when the Kernel does, and the generator's temporal values are the effective format's renderings of stored values, which gate 2's rendering check checks.
   - World and readers: the interpreter's verdicts on the [fixed-world capture](../evidence/kernel-31.3.1/captures/fc2-fixed-world-2026-11-14/) and on the controls capture's `Gap` rows equal the Kernel's.
   - Ledger rows: the interpreter's verdicts on the effective-spelling capture's 44 rows, the [format-less capture](../evidence/kernel-31.3.1/captures/fc2-format-less-2026-11-14/)'s 23, the Date-computation capture's 12 and the [key capture](../evidence/kernel-31.3.1/captures/fc2-rnu-key-kinds-2026-11-14/)'s 80 runtime rows equal the Kernel's, the rows SPEC-2026-11-14-01's and -02's `acceptance` name besides those above.
4. **Seeded mutations.** One mutant at each named seam is killed by a control answer. A kill is any answer other than the expected one, a changed witness value and `replayRejected` included, so the mutation runner's matcher accepts those beside a settled-answer flip.
   - `Today` taken in UTC: killed by `TToday`.
   - A range spelled in its field's declared format where the effective one differs: killed by `TSpell`.
   - `Now` truncated to whole seconds: killed by `TNow`.
   - The yearless day bound taken without the Base Year: killed by `TLeap23`.
   - The Gregorian floor dropped from the domain: killed by `TFloor`.
   - An inverted range admitted to the domain: killed by `TRange`.
   - A skipped wall label admitted as a value distinct from the label one gap later, keeping its authored hour: killed by `TDstB`.

## Handback

The committed a12-dmkits revision and the one command that runs gates 1 to 4, together with the test data generator's gates 1 to 4 and Q2-P9's, Q2-P10's, Q2-P11's and FC1's gates, and Q3's if it has landed, still passing at that revision. Per control: each answer and its witness or explanation. The mutation kill table. The list of temporal constructs refused under `interpreterSupport`. Per SPEC entry of `spec-delta`, the interpreter's agreement or correction. A public API change as an observation. Any semantic disagreement as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

Index fields (FC3), nested repetition (FC4), relative requiredness and the global role (FC5, FC6), the refused operator shapes (FC7), patterns, custom conditions and validators (FC8, FC9), partial validation (FC10), fillability entities (FC11) and the retained corpus's closure (FC12); Q3's analysis and FC1's second request; certified UNSAT.
