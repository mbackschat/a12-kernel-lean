# FC3c placements: index placements in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the `placements` request of item FC3c of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Sent as `a12-kernel-lean-agent-20261120T003739Z-fc3c-placements` at `201cb7bc62c0636cf577f9b6e50605c24d6a1189`. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted. The wording fixes after the seventh, blocker-free dry run, to the profile-name fallback, the fixed nomination's key-kind assumption, gate 3's number reading and two citations, are unreviewed until the handback.

## Request

The owner, as a12-dmkits' owner, admits into Q1's and Q2's operations a model whose only index nomination lies directly inside a fixed group directly below a non-repeatable root group, or on such a root group itself, which `test-data-v14` refuses under the feature `indexRoles`. It does so under a new profile `test-data-v15`, defined by [FC3c index placements](../MODEL-ANALYSIS-CONTRACT.md#fc3c-index-placements): `test-data-v14` with that refusal lifted for exactly a model that `test-data-v15`'s `profile` admits and its `refused` does not refuse, every other refused nomination keeping its refusal. Q3 keeps refusing every model holding a new nomination.

The work builds on FC3c's `keyed` request, `test-data-v14`; it starts from the revision that lands that request's handback or a later one.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Which checks a nomination arms at these placements | [spec/03 §B.4](../../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique), ledger entry [`SPEC-2026-11-19-04`](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-19-04) | [`IndexSampleControlLocks`](../../A12Kernel/Reference/Dm/IndexSampleControlLocks.lean) |
| What is admitted and what stays refused | [FC3c index placements](../MODEL-ANALYSIS-CONTRACT.md#fc3c-index-placements) | gate 1 |
| Answer controls | the [placement control](../sources/fc3c-index-key-probes.md#src-fc3c-placement-controls) checkpoint's `CDeepU`, `CDeepM` and `CSelfM`, with their single-removal models | [`IndexSampleControlLocks`](../../A12Kernel/Reference/Dm/IndexSampleControlLocks.lean), locking the captured rows the answers derive from |
| Refusal control | the [placement](../sources/fc3c-index-key-probes.md#src-fc3c-placements) checkpoint's `PRoot`, which passes the model check | its rows locked as Lean's account; no Lean lock decides a profile refusal |
| Evaluation rows | the requests gate 3 names | [`IndexSampleControlLocks`](../../A12Kernel/Reference/Dm/IndexSampleControlLocks.lean) |

In short, the contract deciding where this is shorter:
- A model's only nomination is admitted on a repeatable or a fixed group directly inside a fixed group directly below a non-repeatable root group, or on such a root group itself, the model otherwise within FC3's `fragment`.
- It arms its own group kind's checks: on a repeatable group the mandatory check at each instance holding content or created empty and the uniqueness check across its instances, on a fixed group the mandatory check only where the group holds content, a nested group's content included.
- Beside it a keyed read, a default, a computation, an iteration over two unnested repeatable groups, and Q3 are refused; a repeatable root's index, any second nomination, a path spelling and every other placement keep their `test-data-v14` refusal.

## Responsibilities

- **a12-dmkits** reads these models as the pointers state, in the generator's encoding and in its interpreter. Where its interpreter's account differs from `SPEC-2026-11-19-04` on these placements or from the rows gate 3 names, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Profile and bytes.** `test-data-v15` replaces `test-data-v14`, which retires, and `test-data-v15-with-smt2` replaces `test-data-v14-with-smt2`. Should FC3c `pointers` land first and take `test-data-v15`, this request takes the next free number as the contract's `profile` states, and every profile name in this file and in the contract section follows: `test-data-v14` reads `pointers`' profile and `test-data-v15` the next.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v15`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - every Q1 and Q2 result for a model that `test-data-v15`'s `profile` admits and its `refused` does not refuse, now an answer or the first refusal later in the order.

    Q3's results change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Q2-P11's own contract-revision field keeps its pin, as FC11 left it, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v14` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: `SPEC-2026-11-19-04` is this request's semantic basis for the contract's `inner` and `self` placements; its other parts, the repeatable root among them, are FC3c's `second`, `spellings` and `root` requests'. Gate 3 requires the interpreter's agreement on the evaluation rows; the handback states whether the interpreter agreed or was corrected.
- **This repository** owns the semantics in `spec/` and the contract in FC3c, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** Run these models at their requests' clock, `2026-11-14T23:30:00.700Z`, through the operations of the table under both acceptance relations.

   | Model | `model generate-test-data` | `model detect-contradictions` |
   |---|---|---|
   | [`CDeepU`](../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/CDeepU.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `Two` and the index declaration of `/P/F/R` |
   | [`CDeepM`](../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/CDeepM.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `KFill`, `NeedN` and the index declaration of `/P/F/N` |
   | [`CSelfM`](../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/CSelfM.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `KFill`, `NeedV` and the index declaration of `/P` |
   | [`PRoot`](../../evidence/kernel-31.3.1/captures/fc3c-placements-2026-11-19/PRoot.json) | refused, `indexRoles` | refused, `indexRoles` |

   Each answer control's only index declaration is its new nomination, and its constraints are exactly the explanation's members. In `CDeepU` `Two` asks two rows of a group indexed by a one-value Enumeration: rows keyed by that value draw the uniqueness check and rows with an empty key the mandatory check, so the index declaration rejects every document beside `Two`. In `CDeepM` and `CSelfM` the content rule asks content of the fixed nomination's group while `KFill` forbids its key, so the mandatory check rejects every document. Each single removal of a member accepts a document, as the capture's `-without-` models measure, so each member is necessary, and every removal passes the model check, as `model-check.json` records.
2. **Witness agreement.** Every witness a gate-1 result carries, the explanations' included, under either relation, is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `validateFull`, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Evaluation.** Read these 84 rows from this repository at the pinned revision, each request at its own clock: the requests of `PDeepR`, `PDeepN` and `PSelf` in the [placement capture](../../evidence/kernel-31.3.1/captures/fc3c-placements-2026-11-19/), every request of the [placement content capture](../../evidence/kernel-31.3.1/captures/fc3c-placement-content-2026-11-20/), and those of `CDeepU`, `CDeepM` and `CSelfM` with their `-without-` models in the [placement control capture](../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/). Each row's document is read with its numbers as written, so `5.00` keeps its scale, as the instrument's `KernelProbeDocumentFidelityTest` checks at a12-dmkits `505683610a0c57711fe59fb6ca70d315e6a2f2a1`. On each row the interpreter's messages equal the Kernel's in code, multiplicity and referenced fields. `PRoot`'s rows are FC3c `root`'s.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's encoding, its admission or its explanation and nowhere else, is killed by a gate-1 answer. A kill is any answer other than the expected one, a refusal and `replayRejected` included. The interpreter's own seams are gate 3's.
   - Admission: a new nomination still refused: killed by every answer control.
   - Encoding: a repeatable nomination inside a fixed group armed with no uniqueness check: killed by `CDeepU`, which no longer answers `solverReportedUnsatWithinBounds`, a witness of two rows keyed alike replaying rejected.
   - Encoding: a repeatable nomination inside a fixed group armed with no mandatory check: killed by `CDeepU`, a witness holding a row with an empty key, such as one beside a row keyed by the one value, replaying rejected.
   - Encoding: a fixed nomination inside a fixed group armed with no mandatory check: killed by `CDeepM`.
   - Encoding: the root's own nomination armed with no mandatory check: killed by `CSelfM`.
   - Encoding: an inner fixed nomination's mandatory check armed unconditionally: killed by `CDeepM`'s explanation, which no longer needs `NeedN`.
   - Encoding: the root's own nomination's mandatory check armed unconditionally: killed by `CSelfM`'s explanation, which no longer needs `NeedV`.
   - Explanation's constraint classification: a new nomination's index declaration classified as fixed: killed by every answer control's explanation, which names it.
   - Admission: a repeatable root's nomination admitted: killed by `PRoot`.

   No gate-1 answer separates these generator seams, and gate 2 catches a generator mutant here only if it changes a witness:
   - A fixed nomination's content judged by its group's direct fields only, missing a nested group's content: `PSelf`'s `sOnly` and the placement content capture's `qEmptyRow`, `qRow` and `sOnly` rows measure it, and the handback names the encoding test with a document of each shape it rejects and the same documents without the nested content, which it accepts.
   - An inner fixed nomination's check gated by its parent's content rather than its own group's: `PDeepN`'s `fOnly` row measures it, and the handback names the encoding test with a document holding content in `F` alone, which the encoding accepts.
   - Any other placement admitted, such as `inner` read at any depth: the handback names the admission test with a refused and an admitted input.
   - The refusals beside a new nomination, of a keyed read, a default, a computation, an iteration over two unnested repeatable groups and Q3, and the kept refusals of any second nomination and a path spelling: the handback names each admission test with a refused and an admitted input, the iteration refusal's on its predicate, since no model the model check admits is known to reach it.
   - Q1's reading of a new nomination, which no gate here answers.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs this request's gates 1 to 4 end to end, publishing from the pinned contract archive as a12-dmkits has since `acac5d679`. The earlier requests' gates may be shown by receipts at the same revision, as the FC9 to FC11 reviews accepted. At that revision the original test data generator request's gates 1 to 4 still pass, as do the gates of Q2-P9, Q2-P10, Q2-P11, FC1 to FC11, FC2b, FC3b, FC3c `keyed`, FC3c `pointers` if landed, Q3 and every FC1b request landed by then. It reports:
- per control, each answer and its explanation;
- the mutation kill table;
- per admission test of `new` and `refused`, an input it admits and one it refuses, and the encoding tests gate 4 names;
- the inputs an interpreter correction changed from their `test-data-v14` answer;
- per SPEC entry of `spec-delta`, the interpreter's agreement or correction;
- a public API change, as an observation;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

A repeatable root's index (FC3c `root`), any second nomination beside a new one (FC3c `second`), a nomination spelled as a path (FC3c `spellings`), a repeatable group inside a repeatable one (FC4b), any other placement, a keyed read, default, computation or iteration over two unnested repeatable groups beside a new nomination, Q3 over one, a nomination under a partial call (FC10b), FC3c's `kinds` and `pointers`, a gated Q1 answer on an admitted model, the retained corpus's closure (FC12) and certified UNSAT.
