# FC10b partial keyed reads over a root's own nomination and nominations with a repeatable ancestor in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the `keyed nominations` batch of item FC10b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), the first of the `keyed widenings` batches, drafted for a12-dmkits under the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Its entry profile is `test-data-v75`, FC10b `keyed rows`' exit, and its exit profile is `test-data-v76`. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, lets Q1's and Q2's operations answer a partial call over a model holding a non-repeatable root nominating its own field, a nested pair, a fixed-siblings pair or another fixed nomination with a repeatable ancestor, and the keyed reads of them the full call admits, under the profile `test-data-v76` that [FC10b partial keyed reads over a root's own nomination and nominations with a repeatable ancestor](../MODEL-ANALYSIS-CONTRACT.md#fc10b-keyed-nominations) defines. The full call admits these since [FC3c nominations at any depth](../MODEL-ANALYSIS-CONTRACT.md#fc3c-index-depth), [FC3c keyed reads beside every admitted nomination](../MODEL-ANALYSIS-CONTRACT.md#fc3c-keyed-beside) and [FC3c keyed reads of a fixed-siblings pair's groups](../MODEL-ANALYSIS-CONTRACT.md#fc3c-fixed-siblings); this batch admits them under a partial call for the positions, keys and rule placements FC10b keyed rows already admits for a nomination directly below `P`.

At `test-data-v75` each forcing control's partial call refuses under `partialOutsideFragment` with the detail `field <path>`, naming the nominated key: `/P/K` in `NRootV` and `NRootG`, `/P/R/K` in `NPair`, `/P/U/F/FK` in `NSib` and `/P/U/N/K` in `NFixU`, while each model's full call is admitted. The same holds for `NRootVC` and `NRootGC`; `NBoxC`'s partial call already answers, since `test-data-v69` admits its fixed group. `NSibC`, whose `U` holds `F` alone, so no fixed-siblings pair, draws `indexRoles` under both calls, and serves gate 3 only. Each was measured at zero budget over every field of the model, every repeatable segment written `[0]` ([keyed-nomination checkpoint](../sources/fc10b-partial-probes.md#src-fc10b-keyed-nominations-forcing)'s `q2`). At that checkout `--relevant` refuses an index on a non-repeatable segment such as `/P[1]/V`, so every non-repeatable segment of a Q1 or Q2 set is a wildcard.

The capture also narrows [spec/10 §5.5](../../spec/10-validation-and-polarity.md#55-a-selection-that-resolves-to-no-row): a keyed no-match is decided only with a wildcard at the keyed group's own path segment, a fixed group's and a non-repeatable root's included, so a concrete coordinate there leaves it UNKNOWN, as [SPEC-2026-12-10-01](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-12-10-01) records. This reaches a fixed group directly below `P`, which `test-data-v69` already admits, but only through the interpreter's `validatePart`, since `--relevant` writes every non-repeatable segment as a wildcard; gate 3 checks it there.

The work builds on the newest profile the requests before it land, at least `test-data-v75`. Everything those requests leave unchanged stays unchanged in meaning here: the relevant-set spelling, the encoder's rows and samples, the solver protocol, model check, value domains, acceptance relations, the world and the interpreter replay among them. The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| What is admitted, in which model, what stays refused and which refusal a newly unblocked call draws | the contract section's `profile`, `admitted` and `refused` | gate 1 and the handback's admission tests |
| A keyed read and a nomination's generated check under a partial call | [spec/10 §5.5](../../spec/10-validation-and-polarity.md#55-a-selection-that-resolves-to-no-row), [spec/03 B.4](../../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique) and the section's `reading` | [`PartialKeyedNominationLocks`](../../A12Kernel/Reference/Dm/PartialKeyedNominationLocks.lean) |
| Separating controls | the [keyed-nomination checkpoint](../sources/fc10b-partial-probes.md#src-fc10b-keyed-nominations-forcing) | `PartialKeyedNominationLocks` |

In short, the pointers deciding where this is shorter:
- A keyed read is decided as FC10b keyed rows reads one at each row a rule runs: a match once the selected row's key and target are covered (`NRootV`, `NPair`), at the enclosing repeatable row alone for a fixed nomination below one (`NSib`); a miss only under wildcards of the key column and the target at the keyed group's own segment, the enclosing row concrete or not (`NSibC`, `NBoxC`, `NRootVC`).
- A non-repeatable root's own group presence is decided on a match from its key alone and never on a miss, under any set (`NRootG`, `NRootGC`); the mechanism is **unverified**.
- A fixed nomination's `mandatoryField` fires at an empty key, per instance of its enclosing row, only where the key and a filled field of the same instance are covered (`NFixU`, `NPair`, `NSib`, `NRootV`).
- Measured: only the nine controls' shapes, as the contract's `measured` states; every other admitted read is assumed alike, **unverified**.

## Responsibilities

- **a12-dmkits** admits and encodes each nomination and read the contract's `admitted` lists, in a model `test-data-v75` would admit under a partial call but for them, under spec/10 §5.2 to §5.6 and spec/03 B.4; how it represents them is its choice. Where its interpreter's account differs from the captures, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Admission.** A partial call is newly admitted exactly when its model's full call is admitted, its nominations and keyed reads are those `admitted` lists or `test-data-v75` admits under a partial call, and the rest is admitted by the profiles the contract's `profile` names. A partial call holding such a nomination or read answers as `test-data-v75`'s admission check gives when run in its existing order with these admissions applied: an answer, the first refusal later in that order, or the refusal that check writes for the first construct it still refuses, detail included, as the contract's `unblocked` states; a refusal the admitting layer writes without a detail stays without one. Every other call keeps its `test-data-v75` refusal, feature, detail and place in the order; no token is added. Q1's partial calls, `model detect-dead-rules` with `--relevant`, share Q2's admission.
- **Profile and bytes.** `test-data-v76` replaces `test-data-v75`, which retires, and `test-data-v76-with-smt2` replaces `test-data-v75-with-smt2`. Should another request take either number first, this batch takes the next free numbers, as the section's `profile` states.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v76`;
    - every result's `contractRevision` and `computationContractRevision`, each reading the a12-kernel-lean revision the sending message pins, and the schema constants naming them; `reachabilityContractRevision` keeps its pin;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, the profile constant and descriptions in the result schemas, and the CLI's command descriptions, contracts and examples;
    - every Q1 or Q2 partial call newly admitted, now answered or drawing the first refusal later in the order;
    - every Q1 or Q2 partial call still refused whose `test-data-v75` detail named a nomination `admitted` lists, now naming the first construct it still refuses.
  - `unchanged`: for every other input `test-data-v75` answers or refuses, Q3's included, every byte stays, apart from the `changed` places, run identity, and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
- **This repository** owns the semantics in `spec/` and the contract, and answers a semantic disagreement through the contract, never through a fixture.

## Acceptance gates

Models are named relative to `evidence/kernel-31.3.1/captures/fc10b-keyed-nominations-forcing-2026-12-10/` and `evidence/kernel-31.3.1/captures/fc10b-keyed-nominations-wildcards-2026-12-10/` at the a12-kernel-lean revision the request is sent at; the [checkpoint](../sources/fc10b-partial-probes.md#src-fc10b-keyed-nominations-forcing)'s `models` gives each. Every key is a String, every keyed read by the literal `"a"`, every repeatable group of capacity two. In each model but `NFixU`, one rule `R`, `J` in `NPair`, conjoins a positive read of its error field with a tautology over one keyed read, true wherever that read is decided:

| Model | `R` declared in, reporting on | Keyed read |
|---|---|---|
| `NRootV`, `NRootG` | `/Q/R`, `/Q/Z`, beside the root `P` nominating its own `K` | `/P/N For "a"`; `GroupFilled(/P For "a")` with `GroupNotFilled` |
| `NPair` | `/P/J`, `/P/Z`, beside `R` keyed by `K` holding a fixed `F` nominating `FK` | `/P/R/N For "a"` |
| `NSib` | `/P/U/R`, `U`'s `X`, `U` unindexed holding the fixed siblings `F` and `B` | `F/FN For "a"` |
| `NFixU` | no keyed read: `U` unindexed holding a fixed `N` nominating `./K` | none |

Relevant sets are written in `--relevant`'s spelling, `[0]` naming every repetition and `[1]` one row:

| Model | Name | Set |
|---|---|---|
| `NRootV`, `NRootG` | `z`, `zk`, `zn`, `zkn`, `zp` | `/Q/Z` alone; beside `/P/K`; beside `/P/N`; beside both; beside `/P` |
| `NPair` | `z`, `f`, `fw`, `zkn`, `g` | `/P/Z` alone; beside `/P/R[0]/F/FK`; beside it and `/P/R[0]/F/FW`; beside `/P/R[0]/K`, `/P/R[0]/N`; beside `/P/R[0]` |
| `NSib` | `y`, `x1`, `x`, `x1k1`, `x1k1n1`, `x2k2n2`, `xkn`, `x1f1`, `b1`, `g` | `/P/Y` alone; beside `/P/U[1]/X`; beside `/P/U[0]/X`; `x1` beside `/P/U[1]/F/FK`; that beside `/P/U[1]/F/FN`; `/P/Y` beside `/P/U[2]/X`, `/P/U[2]/F/FK`, `/P/U[2]/F/FN`; `x` beside `/P/U[0]/F/FK`, `/P/U[0]/F/FN`; `x1` beside `/P/U[1]/F`; `/P/Y` beside `/P/U[1]/B/BK`, `/P/U[1]/B/BW`; beside `/P/U[0]` |
| `NFixU` | `g` | `/P/V` beside `/P/U[0]` |

The capture's requests name each model's sets in the probe's spelling, which reads an entry without `reps` as every instance at every segment and a `reps` entry per segment, `0` naming every repetition and `1` one instance. `--relevant` writes every non-repeatable segment as a wildcard, so where the capture names a non-repeatable segment concretely, the root `P` in every `NSib` set holding a row index and `F` or `B` in `x1k1`, `x1k1n1`, `x1f1` and `b1`, the gate-1 set is the wider one. A match the capture decides there stays decided under it, as `NSibC`'s `u1f0` row shows with `F` wildcarded; an UNSAT set's wider form follows the derivation below gate 1's table. `x2k2n2` has no `NSib` row; `NSibC`'s `f0-u2f1` row, the same rule over row 2's `F` without `B`, backs its answer. Gate 2 writes each gate-1 set with `0` at every segment `--relevant` wildcards; gate 3 copies the capture's entries verbatim.

1. **Controls.** For each model with a keyed read, at the clock `2026-11-14T23:30:00.700Z` and default bounds, `model detect-dead-rules --rule <R's path> --relevant` with each of its sets, 25 calls:

   | Model | `verifiedSat` | `solverReportedUnsatWithinBounds` |
   |---|---|---|
   | `NRootV` | `zkn`, `zp` | `z`, `zk`, `zn` |
   | `NRootG` | `zk`, `zkn`, `zp` | `z`, `zn` |
   | `NPair` | `zkn`, `g` | `z`, `f`, `fw` |
   | `NSib` | `x1k1n1`, `x2k2n2`, `xkn`, `x1f1`, `g` | `y`, `x1`, `x`, `x1k1`, `b1` |

   Each answer follows from the capture's rows: under each `verifiedSat` set some listed document fires `R`, and under each `solverReportedUnsatWithinBounds` set none does. Over the whole searched domain the second is derived by hand from measured behaviour: `R` fires only where its error field passes §5.2's gate and its keyed read is decided, and under each such set either the error cell is uncovered (`y`, `b1`), or the read is never decided: neither the key column nor the target is covered (`z`, `f`, `fw`, `x1`, `x`), the key column without the target (`zk` under `NRootV`, `x1k1`), or the target without the key column (`zn`); a root's group presence needs its key on a match and is never decided on a miss.

   For each of the five models, one Q2 call, `model generate-test-data` under its default acceptance relation with its widest set, `zp` for `NRootV` and `NRootG` and `g` for the others, reports its answer, with no expected answer; gate 2 checks each witness.

   An answer other than gate 1's is reported with its witness or bounds, not failed; the answers the landed implementation returns are the baseline gate 4's mutants are judged against.
2. **Witness agreement.** Every Q1 witness gate 1 returns fires `R` under the interpreter's `validatePart` with its set and, through the existing `:adapter:kernelProbe` route observing `validatePart` with the gate-1 set written as the table's paragraph states, under kernel 31.3.1 at the same clock, both engines agreeing (`enginesAgree`); each Q2 witness is accepted by the model it answers under both.
3. **Interpreter agreement.** On the 200 rows of both captures, the interpreter's full messages and its partial messages under the row's `relevant` entries verbatim equal the Kernel's in codes, error fields and multiplicity, the generated `mandatoryField` findings included; the wildcard controls' rows check a concrete coordinate at a fixed group's or the root's own segment.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's admission or encoding and nowhere else, is killed by a gate-1 answer; a kill is any answer other than the expected one, a refusal, `replayRejected` and a failed run included:
   - Admission: a newly admitted nomination still refused: killed by each gate-1 call it refuses.
   - Encoding: a miss decided from the key column without the target covered: killed by `NRootV` under `zk`, then `verifiedSat` or `replayRejected`.
   - Encoding: a fixed nomination's value read decided from its key without its target covered: killed by `NSib` under `x1k1`, then `verifiedSat` or `replayRejected`.
   - Encoding: a root's group presence on a match decided only with its fields covered: killed by `NRootG` under `zk`, then `solverReportedUnsatWithinBounds`.
   - Encoding: a fixed nomination below an enclosing repeatable row read at the first row whichever row the rule runs at: killed by `NSib` under `x2k2n2`, then `solverReportedUnsatWithinBounds`.

   No gate-1 answer separates these, and gate 2 catches a mutant here only if it changes a witness; the handback names a test of each in the layer given, with a refused and an admitted input where it is admission:
   - Encoding: a root's own group presence decided on a miss, and a root's own field read left undecided on a miss, the root-group exception misapplied, with `NRootV`'s `b-zkn` and `none-zkn` rows deciding;
   - Encoding: a miss below a concrete enclosing row left undecided, or decided only with the enclosing row wildcarded, with `NSibC`'s `f0-u1f0` and `ac-u2f0` rows, `/P/U[1]/…` and `/P/U[2]/…` under `--relevant`, deciding;
   - Encoding: a fixed nomination's `mandatoryField` fired under its key alone, or where the call covers its key in one instance and the content in another;
   - Admission: each admitted nomination or read the controls do not measure, including the other group of a `fixed siblings` pair, a deeper fixed nomination, a field key and another key kind;
   - Admission: each shape the contract's `refused` names, with its `test-data-v75` refusal, and a call holding an admitted nomination beside one still refused, naming the refused one.

## Handback

One message naming:

- the landing revision and the one command that runs gates 1 to 4;
- each gate's outcome with counts, waived runs listed apart, the Q1 and Q2 answers, and the mutation kill table with the tests gate 4 names;
- each input whose answer an interpreter correction changes, with its correction;
- any default taken where the contract left a choice open, and any answer that differs from gate 1's, with its witness or bounds.

At that revision every gate of Q2-P9, Q2-P10, Q2-P11, Q3 and each FC request the revision implements still passes, re-pinned only where this request's bytes reach it; a gate or test expecting a refusal for a newly admitted call moves to a shape `refused` keeps, and the handback lists each.

## Excluded

- The contract section's `refused` list.
- FC10b's later batches: `keyed placements`, `keyed temporal`, `rows` and `computed`.
- Full calls of Q1 and Q2, and Q3, whose answers change only as `unchanged` allows; certified UNSAT.
