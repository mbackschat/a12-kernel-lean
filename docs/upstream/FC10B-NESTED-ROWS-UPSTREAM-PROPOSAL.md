# FC10b partial calls over nested repetition in a12-dmkits' test data generator

> **Status:** withdrawn on 2026-12-16, the day it was sent, and deferred with [all partial-validation work](../DEFERRED.md); kept for a resumption the owner asks for. A temporary upstream proposal, the `nested rows` batch of item FC10b, partial-validation coverage, of the [Q2 full-coverage programme](../DEFERRED.md#q2-full-coverage-programme), drafted for a12-dmkits under the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Its entry profile is `test-data-v85`, FC10b `keyed defaults`' exit, and its exit profile is `test-data-v86`. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

Let Q1's and Q2's operations answer a partial call over a model with repeatable groups inside repeatable groups, under the profile `test-data-v86` that [FC10b partial calls over nested repetition](../MODEL-ANALYSIS-CONTRACT.md#fc10b-nested-rows) defines. The contract section's `admitted` decides the model and its `rules` the rule.

`test-data-v85` already answers partial calls over nested models whose rules only read single cells. It refuses the rest in two places: the nested constructs of FC4b `filters`, under `nestedRepetition` or `relativeRequiredness`, before the partial gate runs; and, under `partialOutsideFragment` with the rule's path, any starred operand, since `PartialProfile.refusal` sets no extent group in a nested model, and any `RepetitionNotUnique`, which `PartialRuleShape` refuses in every model, so that its partial reading is new. This batch admits, in a nested model without an index nomination, a computation or a repeatable root:
- `Sum`, `NumberOfFilledFields` and `NumberOfFilledGroups` over starred operands at any level, the rule's own row bound or not;
- `RepetitionNotUnique` of one key, with or without `@From`, and `CurrentRepetition`;
- parent-relative requiredness at any level;
- rules with a `Having` filter, which a partial call skips.

Only a partial call `test-data-v85` refuses at one of these changes. A fillability call, with any `--field` or `--group`, keeps its `test-data-v85` outcome.

Six of the calls the [FC10b corpus screen](../sources/inbound-test-data-generator.md#src-fc10b-corpus-screen) refuses at `test-data-v85`, as [`corpus-screen.tsv`](../../scripts/fc10b/corpus-screen.tsv) records, each over the relevant field `/P/Z`. Models are relative to `evidence/kernel-31.3.1/captures/` at the a12-kernel-lean revision the request is sent at:

| Capture | Model | Refusal at `test-data-v85` | Predicted at `test-data-v86`, **unverified** |
|---|---|---|---|
| `fc4-nested-controls-2026-11-14` | `NBind` | `partialOutsideFragment` | starred counts beside a uniqueness rule; answers |
| `fc4b-topology-controls-2026-11-20` | `U3Root` | `partialOutsideFragment` | three levels, uniqueness declared in the root; answers |
| `fc4b-filter-forcing-2026-11-30` | `NFHAll-noTwo` | `nestedRepetition` | a skipped filtered rule; answers |
| `fc4b-filter-controls-2026-11-20` | `NFReq` | `nestedRepetition` | parent-relative requiredness; answers |
| `current-repetition-reference-2026-11-20` | `GRep` | `nestedRepetition` | `CurrentRepetition` in a rule reporting on a group, skipped; answers |
| `fc4b-goal-controls-2026-11-20` | `NGTwo-gV` | `nestedRepetition` | admitted; then `partialOutsideFragment` with `rule /P/GoalV`, which reports into rows it does not iterate |

The work builds on the newest profile the requests before it land, at least `test-data-v85`. Everything those requests leave unchanged stays unchanged in meaning here, among them the relevant-set spelling, the encoder's rows and samples, the solver protocol, model check, value domains, acceptance relations, the world, the callback registry and the interpreter replay. The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## Precedence

Where this request's or the contract's wording contradicts the spec clause it cites or the captured rows, follow the spec and the captures and list the discrepancy in the handback. Where the wording leaves open which calls change, ask before implementing. Settle any other open choice yourself and list it.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Which model and rule are admitted, what stays refused and which refusal a newly unblocked call draws | the contract section's `profile`, `admitted`, `rules` and `refused` | gate 1 and the handback's admission tests |
| What a partial call reads over nested levels | [spec/10 §5.2 to §5.6](../../spec/10-validation-and-polarity.md#5-full-vs-partial-validation) and the section's `reading`, [SPEC-2026-12-15-01](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-12-15-01) | [`PartialNestedRowLocks`](../../A12Kernel/Reference/Dm/PartialNestedRowLocks.lean) |
| Separating controls | the [nested rows checkpoint](../sources/fc10b-partial-probes.md#src-fc10b-nested-rows) | the lock |

## Responsibilities

- **a12-dmkits** admits and encodes what the contract's `admitted` and `rules` describe, under the cited spec clauses. How it represents them is its choice. Where its interpreter's account differs from the captures, the interpreter is corrected, every runner's interpreter pin moves to the corrected revision, and the handback names it.
- **Admission.** The contract's `unblocked` states what a newly admitted call answers, and its `kept` what does not change. No token is added. Q1's partial calls share Q2's admission.
- **Profile and bytes.** `test-data-v86` replaces `test-data-v85`, which retires, and `test-data-v86-with-smt2` replaces `test-data-v85-with-smt2`. Should another request take either number first, this batch takes the next free numbers, as the section's `profile` states.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v86`;
    - every result's `contractRevision` and `computationContractRevision`, each reading the a12-kernel-lean revision the sending message pins, and the schema constants naming them; `reachabilityContractRevision` keeps its pin;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, the profile constant and descriptions in the result schemas, and the CLI's command descriptions, contracts and examples;
    - every Q1 or Q2 partial call the contract's `unblocked` names, now answered or drawing the first refusal later in the order.
  - `unchanged`: every other input `test-data-v85` answers or refuses, Q3's included, keeps every byte. The exceptions are the `changed` places, run identity, and an input whose answer changes because an interpreter or encoder correction this request requires reaches it; the handback lists each such input with its correction.
- **This repository** owns the semantics in `spec/` and the contract, rescreens the corpus at the landing, and answers a semantic disagreement through the contract, never through a fixture.

## Acceptance gates

Controls are named relative to `evidence/kernel-31.3.1/captures/fc10b-nested-rows-2026-12-15/`; the checkpoint's `models` give each. Every message is of severity `ERROR`. Each forcing control is a non-repeatable root `P` holding a required String `Z` and a repeatable `O` of capacity two, which holds a String `T` and a repeatable `I` of capacity two of `F` and `V`; `F` is a String, or for `NFFromO` and `NFFromI` an Enumeration of the one value `a`:

| Model | Rules |
|---|---|
| `NFRootFF`, `NFRootFG` | in `P`, on `Z`: `FieldFilled(Z) And NumberOfFilledFields(/P/O*/I*/F) >= 0`, or `NumberOfFilledGroups(/P/O*/I*) >= 0` |
| `NFBoundFF`, `NFBoundFG` | in `O`, on `T`: `FieldFilled(T) And NumberOfFilledFields(/P/O/I*/F) >= 0`, or `NumberOfFilledGroups(/P/O/I*) >= 0`; `Need`: some `T` |
| `NFCur` | in `I`, on `F`: `FieldFilled(F) And CurrentRepetition(/P/O) < 2`, and the same `> 1`; `Need`: some `F` |
| `NFFromO`, `NFFromI` | in `I`, on `F`: `RepetitionNotUnique(/P/O/I/F @From /P/O)`, or `@From /P/O/I`; `Need`: two, or three, `F` |
| `NFHaving` | in `P`, on `Z`: `FieldFilled(Z) And NumberOfFilledFields(/P/O*/I*/F Having [/P/O/I/F] == "a") >= 0` |
| `NFRel` | a parent-relative String `B` in `I`; in `I`, on `B`: `FieldFilled(B)`; `Need`: some row of `I` |

`Need` is a rule in `P` on `Z` firing while the document holds less than that, such as `FieldFilled(Z) And NumberOfFilledFields(/P/O*/T) < 1`.

Relevant sets, in `--relevant`'s spelling, each with `/P/Z`:

| Set | Beside `/P/Z` |
|---|---|
| `z` | nothing |
| `zf` | `/P/O[*]/I[*]/F` |
| `zf4` | `F` in all four inner rows, `/P/O[1]/I[1]/F` to `/P/O[2]/I[2]/F` |
| `zf1s` | `/P/O[1]/I[*]/F` |
| `zi` | `/P/O[*]/I[*]` |
| `zi4` | all four inner rows, `/P/O[1]/I[1]` to `/P/O[2]/I[2]` |
| `ztf`, `ztf1s`, `zti`, `zti4` | `zf`, `zf1s`, `zi` or `zi4`, and `/P/O[*]/T` |
| `root` | `/P` |

The capture's requests name each set in the probe's spelling, a wildcard coordinate written `0` and an omitted `reps` wildcarding every part; gate 2 replays each witness with the set as the CLI parses it.

1. **Controls.** At the clock `2026-11-14T23:30:00.700Z` and default bounds, `model generate-test-data` under both acceptance relations with each of the eleven sets over each of the nine models:

   | Model | `solverReportedUnsatWithinBounds` | `verifiedSat` |
   |---|---|---|
   | `NFRootFF`, `NFCur`, `NFFromO`, `NFFromI` | `zf`, `zi`, `ztf`, `zti`, `root` | the other six |
   | `NFRootFG`, `NFRel` | `zi`, `zti`, `root` | the other eight |
   | `NFBoundFF` | `ztf`, `zti`, `root` | the other eight |
   | `NFBoundFG` | `zti`, `zti4`, `root` | the other eight |
   | `NFHaving` | none | all eleven |

   Each `verifiedSat` follows from a captured row the Kernel accepts under that set with `Z` filled. Each UNSAT was derived by enumerating every document of those capacities against the account, filled and empty cells alone deciding; that enumeration agrees with all 495 captured rows of the nine models under these sets.

   An answer other than gate 1's is reported with its witness or bounds, not failed. Gate 4 judges each mutant against the answers the landed implementation returns, not against this table.
2. **Witness agreement.** Every witness gate 1 returns, under either relation, is accepted by the model it answers. It is checked twice, both at the same clock, with the set spelled as the CLI parses it and a non-repeatable root's coordinate a wildcard:
   - under the interpreter's `validatePart` with its set;
   - through the existing `:adapter:kernelProbe` route observing `validatePart`, under kernel 31.3.1, both engines agreeing (`enginesAgree`).
3. **Interpreter agreement.** The interpreter's `validateFull` and `validatePart` agree with the checkpoint's 1,006 rows, each row's messages by code, type, severity, field and pointer, the generated findings included, whose message text alone is redacted. `test-data-v85`'s gate 3 still passes at the landing revision.
4. **Seeded mutations.** Each of these mutants, planted in the layer its bullet names and nowhere else, is killed by a gate-1 answer; a kill is any answer other than the landed baseline's, a refusal, `replayRejected` and a failed run included:
   - Admission: a nested model still refused: killed by every call `test-data-v85` refuses.
   - Encoding: concrete cells covering every row decide a `NumberOfFilledFields`: killed by `NFRootFF` under `zf4`.
   - Encoding: only the innermost level is asked for a wildcard: killed by `NFRootFF` under `zf1s`.
   - Encoding: an inner wildcard below one outer row decides a bound count in every outer row: killed by `NFBoundFF` under `ztf1s`.
   - Encoding: a group count over both levels folds concrete rows at the outer level too: killed by `NFRootFG` under `zi4`.
   - Encoding: a bound group count does not fold concrete rows: killed by `NFBoundFG` under `zti4`.
   - Encoding: `CurrentRepetition` UNKNOWN under a partial call: killed by `NFCur` under `zf`.
   - Encoding: `@From /P/O` compares within one outer row only: killed by `NFFromO` under `zf`.
   - Encoding: a filtered rule evaluated rather than skipped: killed by `NFHaving` under `zf`.
   - Encoding: a parent-relative requirement below `O` not enforced: killed by `NFRel` under `zi`.

   No gate-1 answer separates the mutants below, and gate 2 catches one here only if it changes a witness; the handback names a test of each in the layer given, the capture's rows being the oracle:
   - Encoding: a bound `NumberOfFilledFields` asking for a wildcard at the outer level too: `NPBound` `full-tf1s` fires `bF` at row 1.
   - Encoding: a parent-relative requirement enforced at an uncovered cell: `NPReq` `full-f` draws nothing.
   - Encoding: `CurrentRepetition` of `I` answering with `O`'s row: `NPNum` `full-f12` fires `cI`, not `cO`.
   - Encoding: `@From /P/O/I` comparing across outer rows: `NPUniq` `cross-f` fires `uFO` and `uR`, not `uFI` or `uO`.
   - Encoding: an uncovered duplicate partner counted: `NPUniq` `cross-f1s` draws nothing.
   - Encoding: a count of an outer group ignoring its inner rows' coverage: `NPStar` `full-t` fires no `rO`; ignoring a sibling group's: `NPTop` `full-x` fires no `rO`.
   - Encoding: the middle one of three levels not asked for a wildcard: `NPThree` `ends-ztfEs1s` fires no `rE`.
   - Encoding: a `Sum` over both levels decided by concrete rows: `NPStar` `full-i4` fires no `rS`.
   - Encoding: a uniqueness declared in `O` without `@From` comparing across outer rows: `NPUniq` `cross-f` fires no `uO`.
   - Encoding: a requirement inside a fixed group enforced without covered content of that group: `NPReq` `full-r` draws nothing.
   - Encoding: a rule reporting on a repeatable group evaluated rather than skipped: `NPGroup` `full-root` fires no `rI`, `rO` or `oI`.
   - Admission: a rule reporting into rows it does not iterate stays refused: `NGTwo-gV` under `/P/Z`.
   - Admission: in an admitted model, a `RepetitionNotUnique` of two keys with `@From` draws `partialOutsideFragment` with its rule's path, not `nestedRepetition`.
   - Admission: a nested model with an index nomination, with a computation or under a repeatable root keeps its `test-data-v85` refusal, and so does a fillability call over an admitted model.

## Handback

One message naming:

- the landing revision and the one command that runs gates 1 to 4;
- each gate's outcome with counts, waived runs listed apart, the Q1 and Q2 answers, and the mutation kill table with the tests gate 4 names;
- each input whose answer an interpreter or encoder correction changes, with its correction;
- the six screen calls the request names, each with its `test-data-v86` answer or refusal;
- any discrepancy `Precedence` asks for, any choice settled where the contract left one open, and any answer that differs from gate 1's, with its witness or bounds.

At that revision every gate of Q2-P9, Q2-P10, Q2-P11, Q3 and each FC request the revision implements still passes, re-pinned only where this request's bytes reach it. A gate or test expecting a refusal for a newly admitted call moves to a shape `refused` keeps, and the handback lists each.

## Prediction

This repository's acceptance rescreens the FC10b corpus screen at the landing. Reading the 89 refused calls' models against the contract predicts, **unverified**, since nesting cannot be dropped from a model for a rerun, that 88 calls change and no other. 84 reach search. `NGTwo-gE`, `NGTwo-gV`, `NGTwo-gV-noNoV` and `NGThree-gE` of `fc4b-goal-controls-2026-11-20` leave `nestedRepetition` for `partialOutsideFragment` with their goal rule's path, and `NGThree-gE-noEDeep` keeps that refusal. The 84 calls, by capture relative to `evidence/kernel-31.3.1/captures/`:

- `current-repetition-reference-2026-11-20`: `Eboth`, `Econtrol`, `GRep`, `RiSelf`, `RoSelf`
- `fc4-nested-controls-2026-11-14`: `NBind`, `NBind-noHave`, `NBind-noKFill`, `NBind-noKUniq`, `NBind-noMatch`, `NBind-noTwo`, `NCount`, `NCount-noHave2`, `NCount-noMost`, `NCount-noTwo`, `NDense`, `NDense-noLow`, `NDense-noQFill`, `NOcc`, `NSparse`, `NUniqueOuter`, `NUniqueRoot`, `NUniqueRoot-noHave`, `NUniqueRoot-noTwo`, `NUniqueRoot-noUniq`
- `fc4b-computation-controls-2026-11-20`: `NCBind-noCComp`, `NCSum-noSComp`
- `fc4b-filter-controls-2026-11-20`: `NFCorr`, `NFFromI`, `NFFromO`, `NFOuter`, `NFRep`, `NFReq`
- `fc4b-filter-empty-2026-11-30`: `NFFromOF`, `NFHAll`, `NFReqS`
- `fc4b-filter-forcing-2026-11-30`: `NFCorrF`, `NFFromIF`, `NFFromOF-noHaveF`, `NFFromOF-noOnlyA`, `NFFromOF-noTwo`, `NFFromOF-noUniq`, `NFHAll-noMatch`, `NFHAll-noNoRows`, `NFHAll-noOneM`, `NFHAll-noTwo`, `NFHOwn`, `NFRepF`, `NFReqR`, `NFReqS-noHaveS`, `NFReqS-noNoR`, `NFReqS-noTwo`, `NFReqS-optR`
- `fc4b-goal-controls-2026-11-20`: `NGTwo`, `NGTwo-gI`
- `fc4b-goal-derived-2026-11-30`: `NGThree`
- `fc4b-keyed-controls-2026-11-20`: `NKDup-noIndex`
- `fc4b-topology-controls-2026-11-20`: `T3Bind`, `T3Occ`, `TFixDense`, `TFixDense-noLow`, `TFixDense-noQFill`, `TFixSparse`, `TOcc`, `TOcc-noLow`, `TOcc-noMost`, `TOcc-noTwo`, `TOuter`, `TOuter-noLow`, `TOuter-noMost`, `TOuter-noTwo`, `TSibDense`, `TSibDense-noLow`, `TSibDense-noQFill`, `U3Middle`, `U3Outer1`, `U3Outer2`, `U3Outer2-noHave`, `U3Outer2-noTwo`, `U3Outer2-noUniq`, `U3Root`, `U3Root-noHave`, `U3Root-noTwo`, `U3Root-noUniq`

## Excluded

- The contract section's `refused` list.
- FC10b's later batches: nested models with an index nomination or a computation, and the other `triage v82` candidates.
- Full calls of Q1 and Q2, fillability calls, and Q3, whose answers change only as `unchanged` allows; certified UNSAT.
