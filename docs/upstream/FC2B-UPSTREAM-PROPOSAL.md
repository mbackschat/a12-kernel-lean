# FC2b: Base Years outside 1 to 9999 in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the request of item FC2b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Sent as `a12-kernel-lean-agent-20261118T234459Z-fc2b-base-year-bounds` at `e0a9b75746774c718d2720a4d60b3f07af314d2e`, re-pinned at `52eaffdabc0897f8d8b5efd6e79e6ae2a427acc6` by `a12-kernel-lean-agent-20261118T235456Z-fc2b-q3-scope-amendment`. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, admits into Q1's and Q2's operations a model declaring a Base Year outside 1 to 9999, which `test-data-v11` refuses with the feature `interpreterSupport` and the detail `baseYear`. It does so under a new profile `test-data-v12`: `test-data-v11` with that refusal narrowed to the four shapes [FC2b](../MODEL-ANALYSIS-CONTRACT.md#fc2b-base-year-bounds)'s `refused` names, `unrunnable`, `storedYearless`, `unreachedCompletion` and `baseYearRead`, each still refusing the model.

The work builds on FC11's accepted handback, a12-dmkits `47559102bfefb641e429ee26786ff083b473d895` under contract a12-kernel-lean `35bcea95a0b6661e94865654b4c639f451dbddcf`; it starts from the revision that lands it or a later one. Q3's handling of a Base Year outside 1 to 9999 stays as the starting revision draws it, as the contract's `profile` states.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| What a Base Year outside 1 to 9999 reads: the numeric and date-typed `BaseYear`, yearless completion, omitted-year constants, the range bounds, stored day and month spellings and day-and-month ranges | [spec/05](../../spec/05-dates-and-time.md#where-a-yearless-value-gets-its-year)'s Base Year paragraphs, ledger entry [`SPEC-2026-11-14-06`](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-14-06) | [`TemporalDomainLocks`](../../A12Kernel/Reference/Dm/TemporalDomainLocks.lean), locking Lean's agreement and its recorded departures; the Kernel artifacts are the oracle |
| What is admitted, the four refused shapes and the refusal's bytes | [FC2b](../MODEL-ANALYSIS-CONTRACT.md#fc2b-base-year-bounds) | gate 1's refusal controls; no Lean lock decides the shapes |
| Controls | the [controls checkpoint](../sources/kernel-31-calibration-probes.md#src-fc2b-base-year-controls) | [`BaseYearSampleControlLocks`](../../A12Kernel/Reference/Dm/BaseYearSampleControlLocks.lean) |
| Evaluation rows | the [bounds](../sources/kernel-31-calibration-probes.md#src-fc2-base-year-bounds), [carriers](../sources/kernel-31-calibration-probes.md#src-fc2b-base-year-carriers), [reads](../sources/kernel-31-calibration-probes.md#src-fc2b-base-year-reads), [bound routes](../sources/kernel-31-calibration-probes.md#src-fc2b-base-year-bound-routes) and [date readers](../sources/kernel-31-calibration-probes.md#src-fc2b-base-year-date-readers) checkpoints | [`TemporalDomainLocks`](../../A12Kernel/Reference/Dm/TemporalDomainLocks.lean), as above |

In short:
- The numeric `BaseYear` is the declared year. The date-typed one is its 1 January, read by year of era through `YearFromDate`, and no date beyond ±999999999, where its readers read it as empty.
- An omitted-year constant or a `BaseYear` range bound completes against the Base Year. Where the completion is unreached, every read reaching it faults: a rule as a `VALUE_ERROR` without references, a computation with `berechnungsWertFehler`.
- A stored day and month in any Date spelling draws `datumFormatFalsch` outside 1 to 9999, reading as empty from 10000 where it completes and as any formally invalid value below 1, beyond ±999999999 and past the millisecond range; a day-and-month DateRange draws `datumBereichFormatFalsch`.
- The four refused shapes are a Base Year whose 1 January leaves the millisecond range, stored month-only cells completing unreached, every unreached constant or range bound, and, below 1 and beyond ±999999999, every occurrence of `BaseYear`, a range bound's argument included, with `Date(Day, Month)` outside 1 to 9999.

The pointers decide where this summary is shorter.

## Responsibilities

- **a12-dmkits** reads these models as the pointers state, in the generator's encoding and in its interpreter, and refuses the four shapes. Where its interpreter's account differs from `SPEC-2026-11-14-06` or the captures, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names. FC2's handback replayed the bounds capture report-only and found seven rows differing, `BY_big`'s `dayMonth` and the `seeded`, `unseeded` and `monthOnly` rows under `BY_m1` and `BY_z`; gate 3 requires them.
- **Refusal.** A refused model's refusal keeps the feature `interpreterSupport`, and its detail is `baseYear.` followed by the shape's name, in the contract's `wire` precedence where a model reaches several. Feature and detail are gated.
- **Profile and bytes.** `test-data-v12` replaces `test-data-v11`, which retires, and `test-data-v12-with-smt2` replaces `test-data-v11-with-smt2`.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v12`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - every Q1 and Q2 result for a model declaring a Base Year outside 1 to 9999, now an answer, a refusal whose detail names its shape, or a refusal later in the order;

    Q3's results change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Whatever Q3 draws for a Base Year outside 1 to 9999 at the starting revision stays: the model-level `baseYear` refusal, or, once FC1b's `temporal` request has landed, its per-table `computationConstruct` refusal of each table reading or computing a temporal value. Q2-P11's own contract-revision field keeps its pin, as FC11 left it, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v11` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: `SPEC-2026-11-14-06` is this request's semantic basis. Gate 3 requires the interpreter's agreement on its rows; the handback states whether the interpreter agreed or was corrected.
- **This repository** owns the semantics in `spec/` and the contract in FC2b, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** Run the table's models of the [controls capture](../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/) at the clock `2026-11-18T12:00:00.700Z` through the two operations of the table under both acceptance relations. A witness is any accepted document; the table names the value a witness must hold where one is forced.

   | Model | Base Year | `model generate-test-data` | `model detect-contradictions` |
   |---|---|---|---|
   | `BDm20` | 2000 | `verifiedSat`, `D` filled | no contradiction |
   | `BMonth` | 10000 | `verifiedSat`, `M` filled | no contradiction |
   | `BDm10k` | 10000 | `solverReportedUnsatWithinBounds` | a verified explanation equal to `{/P/RDf}` |

   `BDm10k-noRDf`, `BDm10k` without its rule, answers `verifiedSat` under `model generate-test-data`; the explanation's irreducibility is verified on the generator's own reduced models. `BEra`, `BFar`, `BConst`, `BBound`, `BConst`'s and `BBound`'s single removals, `BRng` and `BRng20` are not answer controls; gate 3 reads their rows.

   Each operation refuses these models, with the feature `interpreterSupport` and the detail given:

   | Model | Base Year | Detail | Why |
   |---|---|---|---|
   | [`BB_Ymsout.json`](../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/BB_Ymsout.json) | 292278995 | `baseYear.unrunnable` | its 1 January leaves the millisecond range; its `MM` fields and constants also reach `storedYearless` and `unreachedCompletion`, which the precedence ranks later |
   | [`BB_Ym1.json`](../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/BB_Ym1.json) | -1 | `baseYear.storedYearless` | its `MM` Dates and month-only ranges; its constants and `BaseYear` also reach `unreachedCompletion` and `baseYearRead` |
   | [`BConst.json`](../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/BConst.json) | -1 | `baseYear.unreachedCompletion` | its omitted-year constant `"13.07."` |
   | [`BBound.json`](../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/BBound.json) | -1 | `baseYear.unreachedCompletion` | its `StartOfDateRange(BaseYear)`, whose argument also reaches `baseYearRead` |
   | [`BEra.json`](../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/BEra.json) | -1 | `baseYear.baseYearRead` | `YearFromDate(BaseYear)` and `[N] != BaseYear` |
   | [`BFar.json`](../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/BFar.json) | 1000000000 | `baseYear.baseYearRead` | the same two reads |

   The same models refuse alike under `model detect-dead-rules`, which shares the admission.
2. **Witness agreement.** Every gate-1 witness is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `validateFull`, under kernel 31.3.1 at the same clock, both strategies agreeing, the witnesses of the reduced models included.
3. **Evaluation.** Read the six captures from this repository at the pinned revision: the [bounds](../../evidence/kernel-31.3.1/captures/fc2-base-year-bounds-2026-11-14/), [carriers](../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/), [reads](../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/), [bound routes](../../evidence/kernel-31.3.1/captures/fc2b-base-year-bound-routes-2026-11-18/), [date readers](../../evidence/kernel-31.3.1/captures/fc2b-base-year-date-readers-2026-11-18/) and [controls](../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/) captures. Each request runs at its own clock. On each of the 167 rows the interpreter's messages equal the Kernel's in code, multiplicity and referenced fields, and where the row observes `compute` its computed outcomes and formal-error channel equal the Kernel's, on rows of a model the generator refuses too.

   The carriers capture's five models without an artifact are those whose runtime fails to load, which its `load-failures.json` records. The interpreter declines to evaluate each; no gate compares how.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's encoding or its admission and nowhere else, is killed by a gate-1 answer. A kill is any answer other than the expected one, a changed witness value, a refusal, a changed refusal detail and `replayRejected` included. The interpreter's own seams are gate 3's.
   - Every Base Year outside 1 to 9999 still refused: killed by `BMonth`.
   - A stored day and month admitted as a valid value from 10000: killed by `BDm10k`.
   - A stored `MM` month treated like a day and month, formally invalid from 10000: killed by `BMonth`.
   - Each of the four refused shapes admitted: killed by its refusal control, `BB_Ymsout`'s by its detail, `unreachedCompletion`'s for constants by `BConst` and for range bounds by `BBound`, `baseYearRead`'s below 1 by `BEra` and beyond ±999999999 by `BFar`.

   No control separates these seams:
   - A stored day and month read as empty from 10000 without `datumFormatFalsch`, which `BDm10k` cannot tell from the expected answer.
   - A day-and-month DateRange's domain, which gate 3 reads.
   - `storedYearless` at 292278994, where only some months complete unreached.
   - The edges of `unrunnable`'s band, which the carriers capture's load failures measure under UTC alone.
   - `unrunnable`'s negative band.
   - `storedYearless`'s month-only range arm, its `MM` fragment and kinds other than DATE.
   - Every Base Year below 1 or beyond ±999999999 refused where it reaches no shape, since no answer control declares one.
   - `baseYearRead` admitting only its Number reads or only its Date reads, `BEra` and `BFar` each holding both.
   - `baseYearRead` missing the `Referenzjahr` spelling, or `BaseYear` in a computation or precondition, since both controls read it in English rule conditions alone.
   - `baseYearRead`'s two-argument `Date(Day, Month)` arm.
   - `BaseYear`'s reads from 10000 through 999999999, which gate 3 reads.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs this request's gates 1 to 4 end to end, publishing from the pinned contract archive as a12-dmkits has since `acac5d679`, which keeps this repository's tracked symbolic links inside the archive. The earlier requests' gates may be shown by receipts at the same revision, as the FC9 to FC11 reviews accepted. At that revision the original test data generator request's gates 1 to 4 still pass, as do the gates of Q2-P9, Q2-P10, Q2-P11, FC1 to FC11, FC1b's accepted `admission` and Q3. It reports:
- per control, each answer and its witness, explanation or refusal;
- the mutation kill table;
- the inputs an interpreter correction changed from their `test-data-v11` answer;
- per SPEC entry of `spec-delta`, the interpreter's agreement or correction;
- a public API change, as an observation;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

Admitting the four refused shapes, unreached completions and `BaseYear` reads by reader (FC2c), a gated Q1 answer on an admitted model, Q3's analysis over these models, how a message parameter renders the Base Year, a zone other than UTC in the controls, the retained corpus's closure (FC12) and certified UNSAT.
