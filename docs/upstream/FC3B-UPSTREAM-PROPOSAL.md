# FC3b: index defaults in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the request of item FC3b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, admits into Q1's and Q2's operations a model whose Enumeration index declares a non-empty `sValue`, which `test-data-v11` and `test-data-v12` refuse under the feature `indexRoles`. It does so under a new profile `test-data-v13`, defined by [FC3b](../MODEL-ANALYSIS-CONTRACT.md#fc3b-index-defaults): `test-data-v12` with that refusal lifted wherever FC3's `fragment` admits the same index without its `sValue`. Every other `indexRoles` refusal stays, and Q3 keeps whatever its starting revision draws for such an index, its `indexRoles` refusal.

The work builds on FC2b's request, `test-data-v12`; it starts from the revision that lands FC2b's handback or a later one.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Where a default is staged, what reads it, and how a compute call reads it | [spec/03 §B.4](../../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique) and [spec/10 §5.3](../../spec/10-validation-and-polarity.md#53-reading-a-cell-under-a-relevant-set), ledger entry [`SPEC-2026-11-14-04`](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-14-04) | [`IndexSampleControlLocks`](../../A12Kernel/Reference/Dm/IndexSampleControlLocks.lean) |
| What is admitted and what stays refused | [FC3b](../MODEL-ANALYSIS-CONTRACT.md#fc3b-index-defaults) | gate 1 |
| Controls | the [index-default checkpoint](../sources/kernel-31-calibration-probes.md#src-fc3-index-default)'s `IPad` and `IPadRep`, and the [default reads checkpoint](../sources/kernel-31-calibration-probes.md#src-fc3b-index-default-reads)'s goal models | [`IndexSampleControlLocks`](../../A12Kernel/Reference/Dm/IndexSampleControlLocks.lean) |
| Evaluation rows | the [index-default](../sources/kernel-31-calibration-probes.md#src-fc3-index-default) and [default reads](../sources/kernel-31-calibration-probes.md#src-fc3b-index-default-reads) checkpoints | [`IndexSampleControlLocks`](../../A12Kernel/Reference/Dm/IndexSampleControlLocks.lean) |

In short:
- Full validation stages the `sValue`, as written, into an empty key's cell in a repeatable group's lone row, and in each non-repeatable nominating group's instance where its mandatory check would fire, which the default replaces. Every validation reader then reads that cell.
- An explicitly mandatory index, sibling rows, and an absent or empty group instance receive no default.
- A compute call reads a lone row's default, and a non-repeatable default only where the computations' referenced fields give the group content.

The pointers decide where this summary is shorter.

## Responsibilities

- **a12-dmkits** reads these models as the pointers state, in the generator's encoding and in its interpreter. Where its interpreter's account differs from `SPEC-2026-11-14-04` or the captures, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names. FC3's handback replayed the index-default capture report-only and found three rows differing, `DComp`'s `empty` in its computation outcome and `DNest`'s and `DRoot`'s `emptyN` in validation; gate 3 requires them.
- **Profile and bytes.** `test-data-v13` replaces `test-data-v12`, which retires, and `test-data-v13-with-smt2` replaces `test-data-v12-with-smt2`.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v13`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - every Q1 and Q2 result for a model whose `indexRoles` refusal came only from an Enumeration index's non-empty `sValue`, now an answer or a refusal later in the order.

    Q3's results change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Q2-P11's own contract-revision field keeps its pin, as FC11 left it, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v12` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: `SPEC-2026-11-14-04` is this request's semantic basis for index defaults. Gate 3 requires the interpreter's agreement on its index-default and default-reads rows; the handback states whether the interpreter agreed or was corrected. Its other captures belong to FC1b's `index` request.
- **This repository** owns the semantics in `spec/` and the contract in FC3b, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** Run these models at their requests' clocks through the three operations of the table under both acceptance relations. A witness is any accepted document; the table names what a witness must hold where it is forced.

   | Model | `model generate-test-data` | `model detect-contradictions` | `model detect-contradictions --field` |
   |---|---|---|---|
   | [`IPad`](../../evidence/kernel-31.3.1/captures/fc3-index-default-2026-11-14/IPad.json) | `verifiedSat`: `N` present, `N/V` filled, `N/K` absent or empty | no contradiction | `N/K`: `verifiedSat`, `N/K` absent or empty |
   | [`IPadRep`](../../evidence/kernel-31.3.1/captures/fc3-index-default-2026-11-14/IPadRep.json) | `verifiedSat`: one `R` row, its `K` absent or empty, `Z` empty | no contradiction | `R/K`: `verifiedSat`, one `R` row, its `K` absent or empty |

   Each model refuses `A`, `B` and an empty key, and its `sValue` is ` A`, so only a key left to its default is accepted. The field-fillability goal models are the [goal capture](../../evidence/kernel-31.3.1/captures/fc3b-index-default-goals-2026-11-19/)'s `IPadGoal` and `IPadRepGoal`, the goal rule declared in the root as [field fillability](../MODEL-ANALYSIS-CONTRACT.md#q2-field-fillability) states.
2. **Witness agreement.** Every gate-1 witness is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `validateFull`, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Evaluation.** Read the three captures from this repository at the pinned revision: the [index-default](../../evidence/kernel-31.3.1/captures/fc3-index-default-2026-11-14/), [default reads](../../evidence/kernel-31.3.1/captures/fc3b-index-default-reads-2026-11-19/) and [goal](../../evidence/kernel-31.3.1/captures/fc3b-index-default-goals-2026-11-19/) captures. Each request runs at its own clock. On each of their 49 rows the interpreter's messages equal the Kernel's in code, multiplicity and referenced fields, and where the row observes `compute` its computed outcomes and formal-error channel equal the Kernel's.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's encoding or its admission and nowhere else, is killed by a gate-1 answer. A kill is any answer other than the expected one, a changed witness value, a refusal and `replayRejected` included. The interpreter's own seams are gate 3's.
   - An index with an `sValue` still refused: killed by `IPad`.
   - No default staged, the empty key read as empty: killed by `IPad`.
   - A non-repeatable nomination receiving no default: killed by `IPad`.
   - A repeatable lone row receiving no default: killed by `IPadRep`.
   - The `sValue` staged trimmed: killed by `IPad`, whose trimmed default `A` fires its rule.
   - Field fillability's goal rule not reading the default: killed by `IPad`'s `--field N/K`.

   No control separates these seams:
   - A default staged in each of several sibling rows, which gate 3's `twoEmpty`, `twoRows` and `rTwo` rows read.
   - A default staged for an explicitly mandatory index, which gate 3's `DRootMand` rows read.
   - A non-repeatable default staged in an absent or empty group instance, which gate 3's `noN` and `emptyN` rows read.
   - A compute call's reading of a default, which gate 3's `DComp` and `DGoal` rows read.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs this request's gates 1 to 4 end to end, publishing from the pinned contract archive as a12-dmkits has since `acac5d679`. The earlier requests' gates may be shown by receipts at the same revision, as the FC9 to FC11 reviews accepted. At that revision the original test data generator request's gates 1 to 4 still pass, as do the gates of Q2-P9, Q2-P10, Q2-P11, FC1 to FC11, FC2b, FC1b's accepted `admission` and Q3. It reports:
- per control, each answer and its witness or explanation;
- the mutation kill table;
- the inputs an interpreter correction changed from their `test-data-v12` answer;
- per SPEC entry of `spec-delta`, the interpreter's agreement or correction;
- a public API change, as an observation;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

Q3's reading of a default, a default under a partial call (FC10b), the shapes FC3c lists, a compute call's operand errors beside a formally invalid referenced field, a gated Q1 answer on an admitted model, the retained corpus's closure (FC12) and certified UNSAT.
