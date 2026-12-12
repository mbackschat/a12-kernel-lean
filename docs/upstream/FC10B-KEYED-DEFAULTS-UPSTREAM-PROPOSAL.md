# FC10b partial calls over index keys with a default in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the `keyed defaults` batch of item FC10b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Its entry profile is `test-data-v84`, FC10b `fixed-group extents`' exit, and its exit profile is `test-data-v85`. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, lets Q1's and Q2's operations answer a partial call over a model holding an Enumeration index key with a typeable `sValue`, under the profile `test-data-v85` that [FC10b partial calls over index keys with a default](../MODEL-ANALYSIS-CONTRACT.md#fc10b-keyed-defaults) defines; the contract section's `admitted` decides the model.

`test-data-v84`'s partial keyed layouts refuse every key that declares an Enumeration default, under `partialOutsideFragment` with `field` and the key's path. That happens in `PartialKeyedIndex.leavesNomination` and `kinds`, and in `PartialNominationLayout`'s fixed-row and root layouts. This batch admits such a key wherever the same key without its `sValue` is admitted. A padded or blank `sValue` stays refused.

A partial call never stages the default. An eligible empty key is instead unavailable, every read of it UNKNOWN and no `mandatoryField` drawn:
- A non-repeatable nomination's empty key is unavailable where its mandatory check would fire over the content the call covers. It reads as empty where the call covers none of its group's content.
- A repeatable nomination's empty key is unavailable where its row is the only one of its parent the call touches; otherwise the key draws `mandatoryField` where covered.
- A key declaring a requiredness is never eligible, as under full validation.
- A computation copying a defaulted key draws no generated finding while the key is empty. A filled key's copy is checked where the call covers target and key.

Only a partial call `test-data-v84` refuses at such a key over an admitted model changes. Every call `test-data-v84` answers, and every other model, keeps its `test-data-v84` answer or refusal, apart from `changed`'s places and listed interpreter corrections.

At `test-data-v83` the [FC10b corpus screen](../sources/inbound-test-data-generator.md#src-fc10b-corpus-screen) refuses these calls under `partialOutsideFragment` with `field` and the key's path, while each model's full call reaches search. That was measured at zero budget on 2026-12-12 by this repository's rescreen at the `test-data-v83` landing `3d48e1af613146023a344f871d9190420ab65650`, [recorded with its acceptance](../sources/inbound-test-data-generator.md#src-inbound-2026-12-12c). This repository does not retain that rescreen's per-call output, so the table's `Refusal` column is **unverified** here, as is that `test-data-v84` changes none of them until its rescreen. The table gives six. Models are relative to `evidence/kernel-31.3.1/captures/` at the a12-kernel-lean revision the request is sent at:

| Capture | Model | Field | Refusal | Predicted at `test-data-v85`, **unverified** |
|---|---|---|---|---|
| `fc10b-partial-keyed-2026-11-25` | `DRoot` | `/P/Z` | `field /P/N/K` | a fixed nomination's default; answers |
| `fc10b-partial-keyed-2026-11-25` | `DRep` | `/P/R[*]/K` | `field /P/R/K` | a repeatable nomination's default; answers |
| `fc10b-partial-touched-rows-2026-11-25` | `DRep3` | `/P/R[*]/K` | `field /P/R/K` | three rows; answers |
| `fc3-index-default-2026-11-14` | `DComp` | `/P/Z` | `field /P/N/K` | computations copying both keys; answers |
| `fc3d-number-conversion-2026-12-07` | `NumTyped` | `/Dispatch/Bay/Service` | `field /Dispatch/Bay/Service` | `FieldValueAsNumber` of a defaulted key; answers |
| `fc3b-index-default-reads-2026-11-19` | `DGoal` | `/P/Z` | `field /P/N/K` | admitted; then `rule /P/GR`, a rule reporting into a repeatable group |

The work builds on the newest profile the requests before it land, at least `test-data-v84`. Everything those requests leave unchanged stays unchanged in meaning here, among them:
- the relevant-set spelling, the encoder's rows and samples, and the solver protocol;
- model check, value domains and acceptance relations;
- the world, the callback registry and the interpreter replay.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Which model is admitted, what stays refused and which refusal a newly unblocked call draws | the contract section's `profile`, `admitted` and `refused` | gate 1 and the handback's admission tests |
| A defaulted key under a partial call, a computation's copy included | [spec/03 §B.4](../../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique), [spec/10 §5.3](../../spec/10-validation-and-polarity.md#53-reading-a-cell-under-a-relevant-set) and the section's `reading`, [SPEC-2026-12-12-03](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-12-12-03) | [`PartialKeyedDefaultLocks`](../../A12Kernel/Reference/Dm/PartialKeyedDefaultLocks.lean), [`PartialKeyedControlLocks`](../../A12Kernel/Reference/Dm/PartialKeyedControlLocks.lean) |
| Separating controls | the [keyed defaults checkpoint](../sources/fc10b-partial-probes.md#src-fc10b-keyed-defaults), with the [keyed](../sources/fc10b-partial-probes.md#src-fc10b-partial-keyed) and [touched-row](../sources/fc10b-partial-probes.md#src-fc10b-partial-touched-rows) checkpoints | the locks |

In short, where the pointers decide:
- A fixed nomination's empty key is unavailable under its group or beside its covered content, and empty under the key alone (`FDRoot` `vOnly-kv`, `vOnly-n`; `vOnly-k` fires `rE`).
- A lone row's empty key is unavailable under every set covering it (`FDRep` `one-k`, `one-kv`, `one-r`). Two empty rows draw `mandatoryField` at every key whose own row is not the only touched one (`two-k`, `two-k1v2` at row 1; nothing under `two-k1`).
- A copy of an empty defaulted key draws no generated finding (`FDComp` `echoB-tk`, `echoB-ek`), and a filled key's wrong copy fires where target and key are covered (`kBwrong-tk`, `kBwrong-ek`; silent under `kBwrong-t`).
- Measured: only the controls' shapes, as the contract's `measured` states; the rest of `admitted` is assumed alike, **unverified**.

## Responsibilities

- **a12-dmkits** admits and encodes the models the contract's `admitted` describes, under spec/03 §B.4 and spec/10 §5.3. How it represents them is its choice. Where its interpreter's account differs from the captures, the interpreter is corrected, every runner's interpreter pin moves to the corrected revision, and the handback names it.
- **Admission.** A partial call `test-data-v84` refuses at an Enumeration index key with a default, over a model `admitted` describes whose full call `test-data-v84` admits, is unblocked. It answers as `test-data-v84`'s admission check gives for the same model with every such `sValue` absent, run in its existing order: an answer, or the first refusal later in that order, feature and detail included, as the contract's `unblocked` states. Every other call keeps its `test-data-v84` refusal, feature, detail and place in the order; no token is added. Q1's partial calls, `model detect-dead-rules` with `--relevant`, share Q2's admission.
- **Profile and bytes.** `test-data-v85` replaces `test-data-v84`, which retires, and `test-data-v85-with-smt2` replaces `test-data-v84-with-smt2`. Should another request take either number first, this batch takes the next free numbers and every `test-data-v84` here reads the profile it builds on, as the section's `profile` states.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v85`;
    - every result's `contractRevision` and `computationContractRevision`, each reading the a12-kernel-lean revision the sending message pins, and the schema constants naming them; `reachabilityContractRevision` keeps its pin;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, the profile constant and descriptions in the result schemas, and the CLI's command descriptions, contracts and examples;
    - every Q1 or Q2 partial call `test-data-v84` refuses at a key with a default, over a model `admitted` describes whose full call `test-data-v84` admits, now answered or drawing the first refusal later in the order.
  - `unchanged`: every other input `test-data-v84` answers or refuses, Q3's included, keeps every byte. The exceptions are the `changed` places, run identity, and an input whose answer changes because an interpreter or encoder correction this request requires reaches it; the handback lists each such input with its correction.
- **This repository** owns the semantics in `spec/` and the contract, rescreens the corpus at the landing, and answers a semantic disagreement through the contract, never through a fixture.

## Acceptance gates

Controls are named relative to `evidence/kernel-31.3.1/captures/fc10b-keyed-defaults-2026-12-12/`; the checkpoint's `models` give each. Every message is of severity `ERROR`. Each forcing control is a non-repeatable root `P` holding a required String `Z` and an Enumeration index `K` of the values `A` and `B` whose `sValue` is `A`, beside a String `V`; each rule reports on `Z` as `FieldFilled(Z) And <condition>`:

| Model | Group of `K` | Conditions |
|---|---|---|
| `FDRoot` | a fixed `N` | `FieldNotFilled(N/K)`, `FieldFilled(N/K)` |
| `FDRep` | a repeatable `R` of capacity two | `AtLeastOneFieldFilled(R*/K)`, `NoFieldFilled(R*/K)` |

Relevant sets, in `--relevant`'s spelling, each with `/P/Z`; the last four serve only gate 4's tests, `tk`, `tkv` and `ek` over `FDComp`:

| Set | Beside `/P/Z` |
|---|---|
| `z` | nothing |
| `k` | `/P/N/K` for `FDRoot`; `/P/R[*]/K` for `FDRep` |
| `kv` | `/P/N/K` and `/P/N/V`; `/P/R[*]/K` and `/P/R[*]/V` |
| `n` | `/P/N` |
| `v` | `/P/N/V` |
| `r` | `/P/R[*]` |
| `k1` | `/P/R[1]/K` |
| `k12` | `/P/R[1]/K` and `/P/R[2]/K` |
| `root` | `/P` |
| `k1v1` | `/P/R[1]/K` and `/P/R[1]/V` |
| `tk` | `/P/T` and `/P/N/K` |
| `tkv` | `/P/T`, `/P/N/K` and `/P/N/V` |
| `ek` | `/P/R[*]/Echo` and `/P/R[*]/K` |

The capture's requests name each set in the probe's spelling, an omitted `reps` wildcarding every part and a named row carrying the root's coordinate `1`; gate 2 replays each witness with the set as the CLI parses it.

1. **Controls.** At the clock `2026-11-14T23:30:00.700Z` and default bounds, `model generate-test-data` under both acceptance relations with each set, 26 calls:

   | Model | `verifiedSat` | `solverReportedUnsatWithinBounds` |
   |---|---|---|
   | `FDRoot` | `z`, `kv`, `n`, `v`, `root` | `k` |
   | `FDRep` | `z`, `k`, `kv`, `r`, `k1`, `k12`, `root` | none |

   Each `verifiedSat` answer follows from the capture's rows: under that set `FDRoot`'s `vOnly` or `FDRep`'s `one`, inside the default domain, is accepted.

   `FDRoot` under `k` is derived by hand over the whole searched domain from measured behaviour. `Z` is covered and required, so a document either leaves it empty, which the requirement rejects, or fills it. The set covers the key and none of `N`'s other content, so the key reads as written, an empty one as empty. Then `FieldNotFilled(N/K)` fires on an empty key and `FieldFilled(N/K)` on a filled one; the capture's `vOnly-k`, `none-k`, `kA-k` and `kB-k` rows show both.

   An answer other than gate 1's is reported with its witness or bounds, not failed. Gate 4 judges each mutant against the answers the landed implementation returns, not against this table.
2. **Witness agreement.** Every witness gate 1 returns, under either relation, is accepted by the model it answers. It is checked twice, both at the same clock, with the set spelled as the CLI parses it and a non-repeatable root's coordinate a wildcard:
   - under the interpreter's `validatePart` with its set;
   - through the existing `:adapter:kernelProbe` route observing `validatePart`, under kernel 31.3.1, both engines agreeing (`enginesAgree`).
3. **Interpreter agreement.** The interpreter's `validateFull` and `validatePart` agree with the checkpoint's 125 rows, each row's messages by code, type, severity, field and pointer, the generated findings included, the captured message texts being redacted. `test-data-v84`'s gate 3 still passes at the landing revision.
4. **Seeded mutations.** Each of the first four mutants, planted in the layer its bullet names and nowhere else, is killed by a gate-1 answer; a kill is any answer other than the landed baseline's, a refusal, `replayRejected` and a failed run included:
   - Admission: a key with a default still refused: killed by every call.
   - Encoding: the default ignored under a partial call, an eligible empty key read as empty and its mandatory check firing: killed by `FDRoot` under `kv` and `FDRep` under `k`.
   - Encoding: the default staged as under full validation, an eligible empty key read as `A`: killed by `FDRoot` under `kv`.
   - Encoding: an empty key unavailable even where the call covers none of its group's other content: killed by `FDRoot` under `k`.

   No gate-1 answer separates the mutants below, and gate 2 catches one here only if it changes a witness; the handback names a test of each in the layer given:
   - Encoding: the one-row condition judged over every instantiated row rather than the touched ones, judged by a test over `FDRep`'s two-row documents under `k1` and `k1v1`, silent there and firing under the mutant, the capture's rows being the oracle;
   - Encoding: a computation's generated rule reading a defaulted empty key as `A`, or drawing a finding from it, judged by a test over `FDComp` under `tk`, `tkv` and `ek`;
   - Encoding: a key declaring a requiredness made unavailable, judged by a test over `DRootMand` under its `k` set, whose `empty-k` row draws `mandatoryField`;
   - Admission: a key whose non-empty `sValue` is not `typeable` keeping its `test-data-v84` refusal byte for byte;
   - Admission: an admitted shape the forcing controls do not measure, with the mutant refusing it: `DRep3` under `/P/R[*]/K` and `NumTyped` under `/Dispatch/Bay/Service`.

## Handback

One message naming:

- the landing revision and the one command that runs gates 1 to 4;
- each gate's outcome with counts, waived runs listed apart, the Q1 and Q2 answers, and the mutation kill table with the tests gate 4 names;
- each input whose answer an interpreter or encoder correction changes, with its correction;
- the six screen calls the request names, each with its `test-data-v85` answer or refusal;
- any default taken where the contract left a choice open, and any answer that differs from gate 1's, with its witness or bounds.

At that revision every gate of Q2-P9, Q2-P10, Q2-P11, Q3 and each FC request the revision implements still passes, re-pinned only where this request's bytes reach it. A gate or test expecting a refusal for a newly admitted call moves to a shape `refused` keeps, and the handback lists each.

## Prediction

This repository's acceptance rescreens the FC10b corpus screen at the landing. Its scratch rerun at `test-data-v83` of the calls refused at a key with a default, with every `sValue` dropped, predicts, **unverified**, that 20 calls change and no other: 16 reach search and 4 draw `rule /P/GR`, a rule reporting into a repeatable group. The 11 other calls refused at such a key keep their refusal, their key refused without its `sValue` too. A discrepancy is judged against the contract, not this prediction, which rests on a neutralized rerun this repository does not retain. The 20 calls, by capture relative to `evidence/kernel-31.3.1/captures/`:

- `fc10b-partial-keyed-2026-11-25`: `DNest`, `DRep`, `DRepNF`, `DRoot`, `DRootMand`, `DRootNF`
- `fc10b-partial-touched-rows-2026-11-25`: `DRep3`
- `fc1b-admission-invalid-operand-2026-11-18`: `GateDefault`
- `fc1b-table-admission-2026-11-15`: `GateDefaultKey`
- `fc3-index-default-2026-11-14`: `DComp`
- `fc3b-index-default-force-2026-11-19`: `DForce`, `DForceGoal`, `DForceGoalNoA`, `DForceGoalNoB`, `DForceRep`; and `DForceRepGoal`, `DForceRepGoalNoA` and `DForceRepGoalNoB`, refused at `rule /P/GR`
- `fc3b-index-default-reads-2026-11-19`: `DGoal`, refused at `rule /P/GR`
- `fc3d-number-conversion-2026-12-07`: `NumTyped`

## Excluded

- The contract section's `refused` list, a key whose non-empty `sValue` is not `typeable` among them.
- FC10b's later batches: the other `triage v82` candidates.
- Full calls of Q1 and Q2, and Q3, whose answers change only as `unchanged` allows; certified UNSAT.
