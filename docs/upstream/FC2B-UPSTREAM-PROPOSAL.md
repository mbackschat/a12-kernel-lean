# FC2b: Base Years outside 1 to 9999 in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the request of item FC2b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, admits into Q2's operations a model declaring a Base Year outside 1 to 9999, which `test-data-v11` refuses under `baseYear`. It does so under a new profile `test-data-v12`: `test-data-v11` with that refusal narrowed to the three shapes [FC2b](../MODEL-ANALYSIS-CONTRACT.md#fc2b-base-year-bounds)'s `refused` names, `unrunnable`, `storedYearless` and `rangeBounds`, each still refusing the model under `baseYear`.

The work builds on FC11's accepted handback, a12-dmkits `47559102bfefb641e429ee26786ff083b473d895` under contract a12-kernel-lean `35bcea95a0b6661e94865654b4c639f451dbddcf`; it starts from the revision that lands it or a later one. Everything `test-data-v11` answers outside these models stays unchanged in meaning. Q3 keeps FC1b `temporal`'s per-table refusal of such a Base Year, as the contract's `profile` states.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| What a Base Year outside 1 to 9999 reads: the numeric and date-typed `BaseYear`, yearless completion, omitted-year constants, the range bounds, stored day and month spellings and day-and-month ranges | [spec/05](../../spec/05-dates-and-time.md#where-a-yearless-value-gets-its-year)'s Base Year paragraphs, ledger entry [`SPEC-2026-11-14-06`](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-14-06) | [`TemporalDomainLocks`](../../A12Kernel/Reference/Dm/TemporalDomainLocks.lean) |
| What is admitted and refused | [FC2b](../MODEL-ANALYSIS-CONTRACT.md#fc2b-base-year-bounds) | the same |
| Controls | the [controls checkpoint](../sources/kernel-31-calibration-probes.md#src-fc2b-base-year-controls) | [`BaseYearSampleControlLocks`](../../A12Kernel/Reference/Dm/BaseYearSampleControlLocks.lean) |
| Evaluation rows | the [bounds](../sources/kernel-31-calibration-probes.md#src-fc2-base-year-bounds), [carriers](../sources/kernel-31-calibration-probes.md#src-fc2b-base-year-carriers), [reads](../sources/kernel-31-calibration-probes.md#src-fc2b-base-year-reads) and [bound routes](../sources/kernel-31-calibration-probes.md#src-fc2b-base-year-bound-routes) checkpoints | [`TemporalDomainLocks`](../../A12Kernel/Reference/Dm/TemporalDomainLocks.lean) |

In short:
- The numeric `BaseYear` is the declared year; the date-typed one is its 1 January read by year of era, and no date beyond ±999999999.
- A yearless value, an omitted-year constant or a `BaseYear` range bound completes against the Base Year. Where the completion is no date from year 1 whose midnight the runtime can hold, every read reaching it faults: a rule as a `VALUE_ERROR` without references, a computation with `berechnungsWertFehler`.
- A stored day and month in any Date spelling draws `datumFormatFalsch` outside 1 to 9999 and reads as empty from 10000 where it completes; a day-and-month DateRange draws `datumBereichFormatFalsch`.
- The three refused shapes are the Kernel's unloadable band and the two places Lean does not reproduce the Kernel or no capture measures it.

The pointers decide where this summary is shorter.

## Responsibilities

- **a12-dmkits** reads these models as the pointers state, in the generator's encoding and in its interpreter, and refuses the three shapes. Where its interpreter's account differs from `SPEC-2026-11-14-06` or the captures, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names. FC2's handback replayed the bounds capture report-only and found seven rows differing, `BY_big`'s `dayMonth` and the `seeded`, `unseeded` and `monthOnly` rows under `BY_m1` and `BY_z`; gate 3 requires them.
- **Refusal.** A refused model's refusal names `baseYear` and, in its detail, the shape and the first field or rule that reaches it, in element order. The code is gated, the detail is compared by no gate.
- **Profile and bytes.** `test-data-v12` replaces `test-data-v11`, which retires.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v12`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals.

    Q2-P11's own contract-revision field keeps its pin, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every input `test-data-v11` answers, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: `SPEC-2026-11-14-06` is this request's semantic basis. Gate 3 requires the interpreter's agreement on its rows; the handback states whether the interpreter agreed or was corrected.
- **This repository** owns the semantics in `spec/` and the contract in FC2b, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** Run the models of the [controls capture](../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/) at the clock `2026-11-18T12:00:00.700Z` through the two operations of the table under both acceptance relations. A witness is any accepted document; the table names the value a witness must hold where one is forced.

   | Model | Base Year | `model generate-test-data` | `model detect-contradictions` |
   |---|---|---|---|
   | `BDm20` | 2000 | `verifiedSat`, `D` filled | no contradiction |
   | `BMonth` | 10000 | `verifiedSat`, `M` filled | no contradiction |
   | `BEra` | -1 | `verifiedSat`, `N` `-1` | no contradiction |
   | `BFar` | 1000000000 | `verifiedSat`, `N` `1000000000` | no contradiction |
   | `BDm10k` | 10000 | `solverReportedUnsatWithinBounds` | a verified explanation equal to `{/P/RDf}` |
   | `BConst` | -1 | `solverReportedUnsatWithinBounds` | a verified explanation equal to `{/P/RFill, /P/RCmp}` |
   | `BBound` | -1 | `solverReportedUnsatWithinBounds` | a verified explanation equal to `{/P/RFill, /P/RB}` |

   Each captured single-removal model, `BDm10k`, `BConst` and `BBound` each without one of its rules, answers `verifiedSat` under `model generate-test-data`; each explanation's irreducibility is verified on the generator's own reduced models. `BRng` and `BRng20` are not gate-1 controls; gate 3 reads their rows.

   Each operation refuses under `baseYear` three models of the earlier captures: [`BB_Ymsout.json`](../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/BB_Ymsout.json), Base Year 292278995, as `unrunnable`; [`BB_Ym1.json`](../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/BB_Ym1.json), Base Year -1 with `MM` fields, as `storedYearless`; and [`BN_Ym1.json`](../../evidence/kernel-31.3.1/captures/fc2b-base-year-bound-routes-2026-11-18/BN_Ym1.json), Base Year -1 with a rule's component extractor over `EndOfDateRange(BaseYear)`, as `rangeBounds`.
2. **Witness agreement.** Every gate-1 witness is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `validateFull`, under kernel 31.3.1 at the same clock, both strategies agreeing, the witnesses of the reduced models included.
3. **Evaluation.** Read the five captures from this repository at the pinned revision: the [bounds](../../evidence/kernel-31.3.1/captures/fc2-base-year-bounds-2026-11-14/), [carriers](../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/), [reads](../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/), [bound routes](../../evidence/kernel-31.3.1/captures/fc2b-base-year-bound-routes-2026-11-18/) and [controls](../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/) captures. On each of their 159 rows the interpreter's messages equal the Kernel's in codes and multiplicity, and where the row observes `compute` its computed outcomes and formal-error channel equal the Kernel's, on rows of a model the generator refuses too.

   The carriers capture's five models without an artifact are the ones whose runtime fails to load, which its `load-failures.json` records; the interpreter refuses each, and no gate asks it to reproduce the failure.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's encoding, its interpreter or its admission, is killed by a gate-1 answer. A kill is any answer other than the expected one, a changed witness value, a refusal and `replayRejected` included.
   - Every Base Year outside 1 to 9999 still refused: killed by `BEra`.
   - A stored day and month read as a date from 10000: killed by `BDm10k`.
   - An unreached omitted-year constant read as a date: killed by `BConst`.
   - An unreached `BaseYear` range bound read as a date: killed by `BBound`.
   - A stored month alone read as a day and month is, formally invalid from 10000: killed by `BMonth`.
   - The date-typed `BaseYear`'s year read as the declared year: killed by `BEra`.
   - The date-typed `BaseYear` beyond ±999999999 read as a date: killed by `BFar`.
   - Each of the three refused shapes admitted: killed by its refusal control.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs gates 1 to 4. At that revision the test data generator's gates 1 to 4 still pass, as do the gates of Q2-P9, Q2-P10, Q2-P11, FC1 to FC11 and Q3. It reports:
- per control, each answer and its witness or explanation;
- the mutation kill table;
- the inputs an interpreter correction changed from their `test-data-v11` answer;
- per SPEC entry of `spec-delta`, the interpreter's agreement or correction;
- a public API change, as an observation;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

The three refused shapes, Q3's analysis over these models, a zone other than UTC in the controls, the retained corpus's closure (FC12) and certified UNSAT.
