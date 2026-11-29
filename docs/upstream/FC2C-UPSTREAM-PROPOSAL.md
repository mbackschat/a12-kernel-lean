# FC2c: Base Year reads outside 1 to 9999 in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, item FC2c of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Sent as `a12-kernel-lean-agent-20261129T212959Z-fc2c` at `1f7e383ee`. The first dry run's blockers, FC2b's superseded gates, unguarded seams and Base Year 0's two-argument Date, are fixed, the last by measurement; the second's, more unguarded seams, made gate 4's unguarded set a class rather than a list; the third's, a class short of the list's complement, is fixed in wording, unreviewed. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, retires two of the four shapes of the `baseYear` refusal of the test data generator's operations, `model generate-test-data`, `model detect-contradictions` and its `--field` and `--group` options, and `model detect-dead-rules`, as [FC2c](../MODEL-ANALYSIS-CONTRACT.md#fc2c-base-year-reads) bounds them: a model is no longer refused with the detail `baseYear.unreachedCompletion` or `baseYear.baseYearRead`, but answered or refused by the first refusal later in the order, under a new profile `test-data-v28`.

The work builds on [FC9b](FC9B-UPSTREAM-PROPOSAL.md)'s `test-data-v27` and starts from the revision that lands it, or from the revision that lands the newest profile when this request is sent first; the `Profile and bytes` paragraph names the renumbering. Everything the earlier requests leave unchanged stays unchanged in meaning here, the encoder's rows and samples, the solver protocol, model check, value domains, acceptance relations, the world and the interpreter replay among them.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| An omitted-year constant or `BaseYear` range bound whose completion is unreached faulting wherever it is read, an empty other operand and a filter over no row included | [spec/05](../../spec/05-dates-and-time.md#where-a-yearless-value-gets-its-year)'s Base Year paragraphs, [`SPEC-2026-11-14-06`](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-14-06), [`SPEC-2026-11-25-01`](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-25-01) | [`TemporalDomainLocks`](../../A12Kernel/Reference/Dm/TemporalDomainLocks.lean) |
| The numeric `BaseYear` as the declared integer, the date-typed one as its year's 1 January within ±999999999 and no date beyond | the same | the same |
| The two-argument `Date(Day, Month)` completing to the Base Year's day and month within ±999999999 but at Base Year 0 | the same | the same; Base Year 0 by `BaseYearCompletionControlLocks` |
| Answer controls | FC2b's [controls](../sources/kernel-31-calibration-probes.md#src-fc2b-base-year-controls) and FC2c's [controls](../sources/kernel-31-calibration-probes.md#src-fc2c-base-year-controls) and [separators](../sources/kernel-31-calibration-probes.md#src-fc2c-base-year-separators) checkpoints | [`BaseYearSampleControlLocks`](../../A12Kernel/Reference/Dm/BaseYearSampleControlLocks.lean), [`BaseYearCompletionControlLocks`](../../A12Kernel/Reference/Dm/BaseYearCompletionControlLocks.lean) |

In short:
- Below year 1 and beyond ±999999999 an omitted-year constant, `StartOfDateRange(BaseYear)` and `EndOfDateRange(BaseYear)` fault wherever read: a rule reading one fires a value error, a computation reading one stores nothing and reports `berechnungsWertFehler`.
- The date-typed `BaseYear` is not `StartOfDateRange(BaseYear)`: below year 1 it is that year's 1 January to every reader, and beyond ±999999999 no date, read as an empty Date; the numeric `BaseYear` is the declared integer.
- The two-argument `Date(Day, Month)` completes to the Base Year's day and month within ±999999999, below year 1 too, and is no date under Base Year 0, as a constructed year 0 is.

The pointers decide where this summary is shorter.

## Responsibilities

- **a12-dmkits** encodes each of these reads exactly, so that the solver's model agrees with the interpreter's evaluation; how it represents them is its choice. Where its interpreter's account differs from `SPEC-2026-11-25-01` or the captures, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Admission.** `baseYear.unreachedCompletion` and `baseYear.baseYearRead` retire. `baseYear.unrunnable` and `baseYear.storedYearless` stand, with their details, in FC2b's order, and every other refusal stands as the starting revision draws it. FC2's `sample-safety` may keep a satisfiable answer `unknown` for a Date-valued computation reading, below year 1, the date-typed `BaseYear`, a two-argument Date, an omitted-year constant or a `BaseYear` range bound; the handback names each such answer. A construct the interpreter does not evaluate is refused under `interpreterSupport` with a detail naming it, and the handback lists every such construct.
- **Profile and bytes.** `test-data-v28` replaces `test-data-v27`, which retires, and `test-data-v28-with-smt2` replaces `test-data-v27-with-smt2`. Should this request be sent before FC9b, or another request take either number first, it takes the next free number as the contract's `profile` states: every `test-data-v27` in this file, the comparison base in `unchanged` included, then reads the profile this one builds on, and every `test-data-v28` the next free number.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v28`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - the temporal analysis detail table of a12-dmkits' model-analysis specification, which drops the `baseYear.unreachedCompletion` and `baseYear.baseYearRead` details;
    - every Q1 and Q2 result that `test-data-v27` answers with the detail `baseYear.unreachedCompletion` or `baseYear.baseYearRead`, now an answer or the first refusal later in the order.

    Q3's results, and Q1's other than those the last bullet changes, change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Q2-P11's own contract-revision field keeps its pin, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v27` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `superseded gates`: FC2b's gate-4 seams `admit-unreached` and `admit-read`, which this request's first two mutants invert, retire with the code they edit, as do FC2b gate 1's refusal expectations for `BConst`, `BBound`, `BEra` and `BFar`, which this request's gate 1 answers; the handback names the retired fixtures.
  - `spec-delta`: `SPEC-2026-11-25-01` is this request's semantic basis beside `SPEC-2026-11-14-06`. Gate 3 requires the interpreter's agreement on its rows; the handback states whether the interpreter agreed or was corrected.
- **This repository** owns the semantics in `spec/` and the contract in FC2c, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** Run these models, at the clock `2026-11-18T12:00:00.700Z`, through the table's two operations under both acceptance relations: FC2b's from the [FC2b controls capture](../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18), `CdYd`, `CdPre` and `CdDm0` from the [separators capture](../../evidence/kernel-31.3.1/captures/fc2c-base-year-separators-2026-11-25) and the other `Cd` models from the [FC2c controls capture](../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25).

   | Model | Base Year | `model generate-test-data` | `model detect-contradictions` |
   |---|---|---|---|
   | `BEra` | -1 | `verifiedSat`, `N` = -1 | no contradiction |
   | `BFar` | 1000000000 | `verifiedSat`, `N` = 1000000000 | no contradiction |
   | `CdDate` | -1 | `verifiedSat`, `Full` filled | no contradiction |
   | `CdFar` | 1000000000 | `verifiedSat`, `Full` filled | no contradiction |
   | `CdYd` | -1 | `verifiedSat`, `Full` = `2000-06-15`, `N` = 2001 | no contradiction |
   | `CdDm0` | 0 | `verifiedSat`, `Full` filled | no contradiction |
   | `BConst` | -1 | `solverReportedUnsatWithinBounds` | a verified explanation equal to `{/P/RFill, /P/RCmp}` |
   | `BBound` | -1 | `solverReportedUnsatWithinBounds` | a verified explanation equal to `{/P/RFill, /P/RB}` |
   | `CdDm`, `CdMo`, `CdSh` | -1 | `solverReportedUnsatWithinBounds` | a verified explanation equal to `{/P/ReqFull, /P/R}` |
   | `CdNc`, `CdPre` | -1 | `solverReportedUnsatWithinBounds` | a verified explanation equal to `{/P/ReqN, /P/CN}` |

   Each single-removal model of the table's seven contradictory models answers `verifiedSat` under `model generate-test-data` under both relations, and each explanation's irreducibility is verified on the generator's own reduced models.

   Each answer holds over every document, not only the captured ones. `BEra`'s `[N] != BaseYear` forces `N` to the declared -1, and its `YearFromDate(BaseYear) != 2` never fires, the year of era of -1 being 2; `BFar`'s forces 1000000000, `YearFromDate(BaseYear)` reading 0 beyond ±999999999. `CdDate`'s `AddDays(BaseYear, 1)` is year -1's 2 January, before every stored Date, and `CdFar`'s `BaseYear` is no date, so neither comparison fires; under Base Year 0 `CdDm0`'s two-argument Date is no date, so its rule never fires. `CdYd`'s `RF` fixes `Full`, and its generated rule forces `N` to the 2001 years from year -1's 1 January. In `BConst`, `BBound`, `CdMo`, `CdSh`, `CdNc` and `CdPre` the constant or bound faults wherever its rule or the generated rule reaches it, so no document filling `Full` is accepted, nor in `CdNc` and `CdPre` one filling `N`, `Full` empty included; `CdDm`'s `Date("15", "6")` is year -1's 15 June, before every stored Date.

   Each operation still refuses these models, with the feature `interpreterSupport` and the detail given:

   | Model | Base Year | Detail |
   |---|---|---|
   | [`BB_Ymsout.json`](../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/BB_Ymsout.json) | 292278995 | `baseYear.unrunnable` |
   | [`BB_Ym1.json`](../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/BB_Ym1.json) | -1 | `baseYear.storedYearless` |

   This `BB_Ym1` is the carriers capture's, not the completion capture's model of that name, which gate 3 reads. `model detect-dead-rules`, which shares the admission, answers each answered model and refuses each refused one with the same detail.
2. **Witness agreement.** Every gate-1 witness is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `validateFull`, under kernel 31.3.1 at the same clock, both strategies agreeing, the witnesses of the reduced models included.
3. **Evaluation.** Read nine captures from this repository at the pinned revision, each request at its own clock:
   - the six FC2b's request read: the [bounds](../../evidence/kernel-31.3.1/captures/fc2-base-year-bounds-2026-11-14/), [carriers](../../evidence/kernel-31.3.1/captures/fc2b-base-year-carriers-2026-11-18/), [reads](../../evidence/kernel-31.3.1/captures/fc2b-base-year-reads-2026-11-18/), [bound routes](../../evidence/kernel-31.3.1/captures/fc2b-base-year-bound-routes-2026-11-18/), [date readers](../../evidence/kernel-31.3.1/captures/fc2b-base-year-date-readers-2026-11-18/) and [FC2b controls](../../evidence/kernel-31.3.1/captures/fc2b-base-year-controls-2026-11-18/) captures;
   - the [completion](../../evidence/kernel-31.3.1/captures/fc2c-base-year-completion-2026-11-25/), [FC2c controls](../../evidence/kernel-31.3.1/captures/fc2c-base-year-controls-2026-11-25/) and [separators](../../evidence/kernel-31.3.1/captures/fc2c-base-year-separators-2026-11-25/) captures.

   On each of the 280 rows with an artifact, of the requests' 295, the interpreter's messages equal the Kernel's in code, multiplicity and referenced fields, and where the row observes `compute` its computed outcomes and formal-error channel equal the Kernel's, on rows of a model the generator refuses too. The carriers capture's five models without an artifact are those whose runtime fails to load, which its `load-failures.json` records; the interpreter declines to evaluate each, and no gate compares how.
4. **Seeded mutations** (distinct from Q2's fail-closed fixtures). One mutant at each named seam, planted in the generator's admission or encoding, is killed by a gate-1 answer. A kill is any answer other than the expected one, a changed witness value, a refusal and `replayRejected` included. The list is closed: it is this gate's whole denominator.
   - `unreachedCompletion` still refused: killed by `BConst`; `baseYearRead` still refused: by `BEra`.
   - An unreached omitted-year constant read as its date: killed by `BConst`.
   - An unreached range bound read as its date in a comparison: killed by `BBound`; in `DifferenceInMonths`: by `CdMo`; as a shift amount's component: by `CdSh`; in a computation's generated rule: by `CdNc`; in a precondition: by `CdPre`.
   - The date-typed `BaseYear` read as `StartOfDateRange(BaseYear)` below year 1: killed by `CdDate`; read as a date beyond ±999999999: by `CdFar`; read by its year of era in a difference: by `CdYd`; its `YearFromDate` read as the signed year: by `BEra`.
   - The numeric `BaseYear` read as anything but the declared integer: killed by `BEra` and `BFar`.
   - The two-argument Date left unreal below year 1: killed by `CdDm`; read as a date under Base Year 0: by `CdDm0`.

   The list holds one or more seams per admitted reader, each at the Base Year its control fixes, every fault control at -1. Every mutant it does not list, in the admission or the encoding, at any reader, Base Year class or position, a listed control's own cell included, is outside the denominator and assumed absent, **unverified**: no gate-1 answer need separate it. The handback states, for each reader `admitted` names (an omitted-year constant, each range bound, the date-typed and the numeric `BaseYear`, the two-argument Date) and each Base Year class (negative within ±999999999, 0, from 10000, 292278994 included, the years FC2b's `unrunnable` refuses, beyond ±999999999), whether it is admitted, how the encoding resolves it and which gate-3 rows read it. Beyond the captures' cells, other zones and Base Years between those named are assumed alike, **unverified**, as the contract's `measured` states.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs gates 1 to 4. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, each re-pinned only where this request's `changed` reaches it, FC2b's apart from the items `superseded gates` retires. It reports:
- per control, each answer and its witness or explanation, or its refusal;
- the mutation kill table, and gate 4's reader-by-Base-Year resolution;
- the list of constructs refused under `interpreterSupport`;
- the inputs an interpreter correction changed from their `test-data-v27` answer;
- per SPEC entry of `spec-delta`, the interpreter's agreement or correction;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

FC2b's `unrunnable` and `storedYearless` shapes, the latter blocked on [SG6](../gaps/numeric-and-temporal.md#gap-sg6)'s `storedYearless` representation decision; Q3's handling of a Base Year outside 1 to 9999; every other refusal `test-data-v27` keeps; the retained corpus's closure (FC12) and diagnostic classes that decide no answer (FC13); certified UNSAT.
