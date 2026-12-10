# FC10b partial keyed reads over a non-repeatable root's own nomination in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the `keyed nominations` batch of item FC10b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), the first of the `keyed widenings` batches, drafted for a12-dmkits under the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Its entry profile is `test-data-v75`, FC10b `keyed rows`' exit, and its exit profile is `test-data-v76`. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, lets Q1's and Q2's operations answer a partial call over a model whose only nomination is a non-repeatable root nominating its own field, unread or read by keyed reads from rules declared directly in another non-repeatable root, as [FC3c keyed reads beside every admitted nomination](../MODEL-ANALYSIS-CONTRACT.md#fc3c-keyed-beside)' `root` admits them under the full call, under the profile `test-data-v76` that [FC10b partial keyed reads over a non-repeatable root's own nomination](../MODEL-ANALYSIS-CONTRACT.md#fc10b-keyed-nominations) defines. A model holding any other nomination beside the root's own keeps its `test-data-v75` answer or refusal, apart from `changed`'s places and listed interpreter corrections; a fixed nomination with a repeatable ancestor is FC10b's later `keyed fixed rows` batch.

At `test-data-v75` the partial calls of `NRootV`, `NRootG`, `NRootVC` and `NRootGC` refuse under `partialOutsideFragment` with the detail `field /P/K`, naming the root's key, while each model's full call is admitted, measured at zero budget over every field of the model ([keyed-nomination checkpoint](../sources/fc10b-partial-probes.md#src-fc10b-keyed-nominations-forcing)'s `q2`). At that checkout `--relevant` refuses a positive index on a non-repeatable segment, such as `/P[1]/V`, and reads `[0]` there as the wildcard it writes anyway, a reading of its source the `q2` measurement covers for `/P[1]/V` only; so every segment of these models' Q1 and Q2 sets is a wildcard.

The capture also narrows [spec/10 §5.5](../../spec/10-validation-and-polarity.md#55-a-selection-that-resolves-to-no-row): a keyed no-match is decided only with a wildcard at the keyed group's own path segment, a fixed group's and a non-repeatable root's included, so a concrete coordinate there leaves it UNKNOWN, as [SPEC-2026-12-10-01](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-12-10-01) records. Since `--relevant` writes every non-repeatable segment as a wildcard, a fixed or root keyed group's own segment is a wildcard in every Q1 and Q2 set, so this reaches only the interpreter's `validatePart`; gate 3 checks it there, for the root, for a fixed group directly below `P`, which `test-data-v69` already admits, and for a fixed group inside a repeatable row (`NSibC`).

The work builds on the newest profile the requests before it land, at least `test-data-v75`. Everything those requests leave unchanged stays unchanged in meaning here: the relevant-set spelling, the encoder's rows and samples, the solver protocol, model check, value domains, acceptance relations, the world and the interpreter replay among them. The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| What is admitted, in which model, what stays refused and which refusal a newly unblocked call draws | the contract section's `profile`, `admitted` and `refused` | gate 1 and the handback's admission tests |
| A keyed read and the root's generated check under a partial call | [spec/10 §5.5](../../spec/10-validation-and-polarity.md#55-a-selection-that-resolves-to-no-row), [spec/03 B.4](../../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique) and the section's `reading` | [`PartialKeyedNominationLocks`](../../A12Kernel/Reference/Dm/PartialKeyedNominationLocks.lean) |
| Separating controls | the [keyed-nomination checkpoint](../sources/fc10b-partial-probes.md#src-fc10b-keyed-nominations-forcing) | `PartialKeyedNominationLocks` |

In short, the pointers deciding where this is shorter:
- A field read of the root's group is decided on a match once the key and the target are covered, and on a miss only under wildcards of both at the root's segment (`NRootV`, `NRootVC`).
- The root's own group presence is decided on a match from its key alone and not on a miss under any measured set (`NRootG`, `NRootGC`); that it stays so under every set, and the mechanism, are **unverified**.
- The root's `mandatoryField` fires at an empty key only where the key and a filled field of the root are covered (`NRootV`).
- Measured: only the four root controls' shapes, as the contract's `measured` states; every other admitted read is assumed alike, **unverified**.

## Responsibilities

- **a12-dmkits** admits and encodes each nomination and read the contract's `admitted` lists, in a model `test-data-v75` would admit under a partial call but for them, under spec/10 §5.2 to §5.6 and spec/03 B.4; how it represents them is its choice. Where its interpreter's account differs from the captures, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Admission.** A partial call is newly admitted exactly when its model's full call is admitted, its nominations and keyed reads are those `admitted` lists or `test-data-v75` admits under a partial call, and the rest is admitted by the profiles the contract's `profile` names. A partial call holding such a nomination or read answers as `test-data-v75`'s admission check gives when run in its existing order with these admissions applied: an answer, the first refusal later in that order, or the refusal that check writes for the first construct it still refuses, detail included, as the contract's `unblocked` states; a refusal the admitting layer writes without a detail stays without one. Every other call keeps its `test-data-v75` refusal, feature, detail and place in the order; no token is added. Q1's partial calls, `model detect-dead-rules` with `--relevant`, share Q2's admission.
- **Profile and bytes.** `test-data-v76` replaces `test-data-v75`, which retires, and `test-data-v76-with-smt2` replaces `test-data-v75-with-smt2`. Should another request take either number first, this batch takes the next free numbers, as the section's `profile` states.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v76`;
    - every result's `contractRevision` and `computationContractRevision`, each reading the a12-kernel-lean revision the sending message pins, and the schema constants naming them; `reachabilityContractRevision` keeps its pin;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, the profile constant and descriptions in the result schemas, and the CLI's command descriptions, contracts and examples;
    - every Q1 or Q2 partial call newly admitted, now answered or drawing the first refusal later in the order;
    - every Q1 or Q2 partial call still refused whose `test-data-v75` detail named a nomination this profile admits, a `kinds` placement beside `admitted`'s list included, now naming the first construct it still refuses or drawing the first refusal later in the order.
  - `unchanged`: for every other input `test-data-v75` answers or refuses, Q3's included, every byte stays, apart from the `changed` places, run identity, and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
- **This repository** owns the semantics in `spec/` and the contract, and answers a semantic disagreement through the contract, never through a fixture.

## Acceptance gates

Models are named relative to `evidence/kernel-31.3.1/captures/fc10b-keyed-nominations-forcing-2026-12-10/` and `evidence/kernel-31.3.1/captures/fc10b-keyed-nominations-wildcards-2026-12-10/` at the a12-kernel-lean revision the request is sent at; the [checkpoint](../sources/fc10b-partial-probes.md#src-fc10b-keyed-nominations-forcing)'s `models` gives each. In `NRootV` and `NRootG` a non-repeatable root `P` nominates its own String `K` beside a Number `N`, and one rule `R`, declared in a second root `Q` and reporting on its `Z`, conjoins `FieldFilled(Z)` with a tautology over one keyed read by the literal `"a"`, true wherever that read is decided: `FieldFilled` with `FieldNotFilled` of `/P/N For "a"` in `NRootV`, `GroupFilled` with `GroupNotFilled` of `/P For "a"` in `NRootG`.

Relevant sets are written in `--relevant`'s spelling: `z` is `/Q/Z` alone, and `zk`, `zn`, `zkn` and `zp` add `/P/K`, `/P/N`, both, or `/P`. They are the capture's sets of the same names, which its requests write in the probe's spelling; gates 2 and 3 copy the capture's entries verbatim.

1. **Controls.** For `NRootV` and `NRootG`, at the clock `2026-11-14T23:30:00.700Z` and default bounds, `model detect-dead-rules --rule /Q/R --relevant` with each of the five sets, 10 calls:

   | Model | `verifiedSat` | `solverReportedUnsatWithinBounds` |
   |---|---|---|
   | `NRootV` | `zkn`, `zp` | `z`, `zk`, `zn` |
   | `NRootG` | `zk`, `zkn`, `zp` | `z`, `zn` |

   Each answer follows from the capture's rows: under each `verifiedSat` set some listed document fires `R`, and under each `solverReportedUnsatWithinBounds` set none does. Over the whole searched domain the second is derived by hand from measured behaviour: `R` fires only where `Z` passes §5.2's gate and its keyed read is decided, and under each such set the read is never decided: neither the key nor the target is covered (`z`), the key without the target (`zk` under `NRootV`), or the target without the key (`zn`); the root's group presence needs its key on a match and is not decided on a miss. Under `z` and `zn`, `NRootG`'s key is uncovered, so these answers do not rest on the root-group bullet's **unverified** extension.

   For each model, one Q2 call, `model generate-test-data` under its default acceptance relation with `zp`, every message being of severity `ERROR`: `NRootV` `solverReportedUnsatWithinBounds`, since under `zp` every document draws `R`, `ReqZ` or `mandatoryField`, a miss and an absent group included (`b-zp`, `none-zp`); `NRootG` `verifiedSat`, since its miss leaves `R` silent (`b-zp`, `none-zp` accepted). Gate 2 checks each witness; the `NRootV` answer is derived by hand from measured behaviour over the whole domain.

   An answer other than gate 1's is reported with its witness or bounds, not failed; the answers the landed implementation returns are the baseline gate 4's mutants are judged against.
2. **Witness agreement.** Every Q1 witness gate 1 returns fires `R` under the interpreter's `validatePart` with its set and, through the existing `:adapter:kernelProbe` route observing `validatePart` with the capture request's entries for that set verbatim, under kernel 31.3.1 at the same clock, both engines agreeing (`enginesAgree`); each Q2 witness is accepted by the model it answers under both.
3. **Interpreter agreement.** On the 200 rows of both captures, the interpreter's full messages and its partial messages under the row's `relevant` entries verbatim equal the Kernel's in codes, error fields and multiplicity, the generated `mandatoryField` findings included. The wildcard controls' rows check a concrete coordinate at a fixed group's or the root's own segment, and the other models' rows the reading of fixed nominations FC10b's `keyed fixed rows` batch will admit.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's admission or encoding and nowhere else, is killed by a gate-1 answer; a kill is any answer other than the expected one, a refusal, `replayRejected` and a failed run included:
   - Admission: the root's own nomination still refused: killed by each gate-1 call.
   - Encoding: a miss decided from the key without the target covered: killed by `NRootV` under `zk`, then `verifiedSat` or `replayRejected`.
   - Encoding: the root's group presence on a match decided only with its fields covered: killed by `NRootG` under `zk`, then `solverReportedUnsatWithinBounds`.
   - Encoding: the root's own group presence decided on a miss: killed by `NRootG`'s Q2 call, then `solverReportedUnsatWithinBounds`; `NRootG`'s `b-zkn` and `none-zkn` rows, silent, decide it.
   - Encoding: a root's own field read left undecided on a miss, the root-group exception misapplied: killed by `NRootV`'s Q2 call, then `verifiedSat` with a miss witness; `NRootV`'s `b-zkn` and `none-zkn` rows, firing, decide it.

   No gate-1 answer separates these, and gate 2 catches a mutant here only if it changes a witness; the handback names a test of each in the layer given, with a refused and an admitted input where it is admission:
   - Encoding: the root's `mandatoryField` fired under its key alone;
   - Admission: each admitted read the controls do not measure, including a field key and another key kind;
   - Admission: each shape the contract's `refused` names, with its `test-data-v75` refusal: `NPair`, `NSib` and `NFixU`, each holding a fixed nomination with a repeatable ancestor, naming `/P/R/K`, `/P/U/F/FK` and `/P/U/N/K`; and `NRootV` with `NFixU`'s unindexed `U` and its fixed `N` added to `P`, and `NRootV` with a computation in `Q` reading `/P/N For "a"`, each keeping its `test-data-v75` refusal byte for byte, whichever layer writes it.

## Handback

One message naming:

- the landing revision and the one command that runs gates 1 to 4;
- each gate's outcome with counts, waived runs listed apart, the Q1 and Q2 answers, and the mutation kill table with the tests gate 4 names;
- each input whose answer an interpreter correction changes, with its correction;
- any default taken where the contract left a choice open, and any answer that differs from gate 1's, with its witness or bounds.

At that revision every gate of Q2-P9, Q2-P10, Q2-P11, Q3 and each FC request the revision implements still passes, re-pinned only where this request's bytes reach it; a gate or test expecting a refusal for a newly admitted call moves to a shape `refused` keeps, and the handback lists each.

## Excluded

- The contract section's `refused` list.
- FC10b's later batches: `keyed fixed rows`, `keyed placements`, `keyed temporal`, `rows` and `computed`.
- Full calls of Q1 and Q2, and Q3, whose answers change only as `unchanged` allows; certified UNSAT.
