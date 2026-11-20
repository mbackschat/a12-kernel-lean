# FC3c spellings: path-spelled index nominations in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the `spellings` request of item FC3c of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Sent as `a12-kernel-lean-agent-20261120T011848Z-fc3c-spellings` at `4f29657bfaff78223222f779ec6e7d411747e969`. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted. The wording fixes after the second, blocker-free dry run, to the unmeasured spelling shapes, the `modelCheck` route, `wire`, the refusal owners and the `U` controls' reasoning, are unreviewed until the handback.

## Request

The owner, as a12-dmkits' owner, admits into Q1's and Q2's operations a model whose only index nomination is spelled as a path, such as `./K` or `../R/K`, on a group at a placement FC3 admits, which `test-data-v15` refuses under the feature `indexRoles`. It does so under a new profile `test-data-v16`, defined by [FC3c index spellings](../MODEL-ANALYSIS-CONTRACT.md#fc3c-index-spellings): `test-data-v15` with that refusal lifted for exactly a model that `test-data-v16`'s `profile` admits and its `refused` does not refuse, every other refused nomination keeping its refusal. Q3 keeps refusing every model holding a spelled nomination.

The work builds on FC3c's `placements` request, `test-data-v15`; it starts from the revision that lands that request's handback or a later one.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Which field a spelled nomination names, and which checks it arms | [spec/01](../../spec/01-data-model.md#index-and-sort-nomination-admission)'s nomination admission and its runtime bullet, [spec/03 §B.4](../../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique), ledger entry [`SPEC-2026-11-19-04`](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-19-04) | [`IndexSpellingLocks`](../../A12Kernel/Reference/Dm/IndexSpellingLocks.lean) and [`IndexSampleControlLocks`](../../A12Kernel/Reference/Dm/IndexSampleControlLocks.lean) |
| What is admitted and what stays refused | [FC3c index spellings](../MODEL-ANALYSIS-CONTRACT.md#fc3c-index-spellings) | gate 1 |
| Answer controls | `CPathU` of the [placement control](../sources/fc3c-index-key-probes.md#src-fc3c-placement-controls) checkpoint and `CPathUpU`, `CSpellOutU` and `CPathM` of the [spelling](../sources/fc3c-index-key-probes.md#src-fc3c-spellings) checkpoint, with their single-removal models | the two locks, locking the captured rows the answers derive from |
| Refusal control | the [spelling](../sources/fc3c-index-key-probes.md#src-fc3c-spellings) checkpoint's `PSpellInner`, which passes the model check | its rows locked as Lean's account; no Lean lock decides a profile refusal |
| Evaluation rows | the requests gate 3 names | the two locks |

In short, the contract deciding where this is shorter:
- A model's only nomination may be spelled as a path at a placement FC3 admits, the model otherwise within FC3's `fragment`: a spelling with no leading `/`, no empty segment and a name as its last segment.
- A spelled nomination names its group's own direct child field that the spelling's last segment names, wherever the whole path lands, and arms that field's checks as the same nomination written by the field's name does.
- Beside it a keyed read, a default, a computation and Q3 are refused; a spelling of any other form, a spelled nomination at any other placement, `test-data-v15`'s `inner` and `self` included, and any second nomination keep their `test-data-v15` refusal.

## Responsibilities

- **a12-dmkits** reads these models as the pointers state, in the generator's encoding and in its interpreter. Where its interpreter's account differs from `SPEC-2026-11-19-04` on spellings or from the rows gate 3 names, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Profile and bytes.** `test-data-v16` replaces `test-data-v15`, which retires, and `test-data-v16-with-smt2` replaces `test-data-v15-with-smt2`. Should another request take `test-data-v16` first, this request takes the next free number as the contract's `profile` states: every `test-data-v15` in this file and in the contract section, the comparison base in `unchanged` included, then reads the profile this one builds on, and every `test-data-v16` the next free number.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v16`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - every Q1 and Q2 result for a model that `test-data-v16`'s `profile` admits and its `refused` does not refuse, now an answer or the first refusal later in the order.

    Q3's results change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Q2-P11's own contract-revision field keeps its pin, as FC11 left it, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v15` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: `SPEC-2026-11-19-04` is this request's semantic basis for spelled nominations; its other parts are FC3c's `placements`, `second` and `root` requests'. Gate 3 requires the interpreter's agreement on the evaluation rows; the handback states whether the interpreter agreed or was corrected.
- **This repository** owns the semantics in `spec/` and the contract in FC3c, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** Run these models at their requests' clock, `2026-11-14T23:30:00.700Z`, through the operations of the table under both acceptance relations.

   | Model | `model generate-test-data` | `model detect-contradictions` |
   |---|---|---|
   | [`CPathU`](../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/CPathU.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `Two` and the index declaration of `/P/R` |
   | [`CPathUpU`](../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/CPathUpU.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `Two` and the index declaration of `/P/R` |
   | [`CSpellOutU`](../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/CSpellOutU.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `Two` and the index declaration of `/P/R` |
   | [`CSpellOutM`](../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/CSpellOutM.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `KFill`, `NeedR` and the index declaration of `/P/R` |
   | [`CPathM`](../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/CPathM.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `KFill`, `NeedN` and the index declaration of `/P/N` |
   | [`PSpellInner`](../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/PSpellInner.json) | refused, `indexRoles` | refused, `indexRoles` |

   Each answer control's only index declaration is its spelled nomination, `./K` in `CPathU` and `CPathM`, `../R/K` in `CPathUpU` and `../K` in `CSpellOutU` and `CSpellOutM`, whose roots also hold a String `K`; its constraints are exactly the explanation's members. In the `U` controls `Two` asks two rows of a group indexed by a one-value Enumeration: rows keyed by that value draw the uniqueness check and rows with an empty key the mandatory check, so the index declaration rejects every document `Two` accepts within the declared values, the empty-key arm measured by `PPathRel`'s and `PPathUp`'s `missing` and `emptyRow` rows and each `U` control's `twoV` row where it has one.

   In `CPathM` `NeedN` asks content of the fixed nominating group, and in `CSpellOutM` `NeedR` a filled row of the nominating repeatable group, while `KFill` forbids its key, so the mandatory check rejects every document, a filled root `K` included in `CSpellOutM`. Each single removal of a member accepts a document, as the captures' `-without-` models measure, so each member is necessary, and every removal passes the model check, as each capture's `model-check.json` records.
2. **Witness agreement.** Every witness a gate-1 result carries, the explanations' included, under either relation, is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `validateFull`, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Evaluation.** Read these 94 rows from this repository at the pinned revision, each request at its own clock: the requests of `PPathRel` and `PPathUp` in the [placement capture](../../evidence/kernel-31.3.1/captures/fc3c-placements-2026-11-19/), those of `CPathU` with its `-without-` models in the [placement control capture](../../evidence/kernel-31.3.1/captures/fc3c-placement-controls-2026-11-19/), and every request of the [spelling capture](../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/). On each row the interpreter's messages equal the Kernel's in code, multiplicity and referenced fields. `PSpellInner`'s rows are the interpreter's alone, since the generator refuses that model.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's encoding, its admission or its explanation and nowhere else, is killed by a gate-1 answer. Where the encoder reads a nomination the interpreter's model loader resolves, an encoding mutant is planted at the encoder's read of that nomination. A kill is any answer other than the expected one, a refusal, `replayRejected` and a failed run included. The interpreter's own seams are gate 3's.
   - Admission: a spelled nomination still refused: killed by every answer control.
   - Encoding: a spelled nomination arming no check, as when the whole spelling is looked up as a field name: killed by every answer control.
   - Encoding: a spelling resolved to the field its whole path lands on, armed as that field's own group's nomination: killed by `CSpellOutU` and `CSpellOutM`, whose `../K` lands on the root's `K`, so that no check is armed on `R`'s key and a witness replays rejected.
   - Encoding: `R`'s checks kept but each instance's key read at the field the whole path lands on: killed by `CSpellOutM`, which a filled root `K` then satisfies, a witness of a row without its own key replaying rejected.
   - Explanation's constraint classification: a spelled nomination's index declaration classified as fixed: killed by every answer control's explanation, which names it.
   - Admission: a spelled nomination at `test-data-v15`'s `inner` placement admitted: killed by `PSpellInner`.

   No gate-1 answer separates these generator seams, and gate 2 catches a generator mutant here only if it changes a witness:
   - A spelled nomination at `test-data-v15`'s `self` placement, or at any other placement, admitted: the handback names the admission test with a refused and an admitted input.
   - The refusals beside a spelled nomination, of a keyed read, a default, a computation and Q3, and the kept refusal of a second nomination: the handback names each admission test with a refused and an admitted input.
   - A spelling outside the admitted form, such as `K/`, `./K/` or `R//K`: the handback names the admission test with a refused and an admitted input.
   - A spelled Number key: no row measures one, and the handback names the encoding test with a spelled and an unspelled Number key encoded alike.
   - Q1's reading of a spelled nomination, which no gate here answers.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs this request's gates 1 to 4 end to end, publishing from the pinned contract archive as a12-dmkits has since `acac5d679`. The earlier requests' gates may be shown by receipts at the same revision, as the FC9 to FC11 reviews accepted. At that revision the original test data generator request's gates 1 to 4 still pass, as do the gates of Q2-P9, Q2-P10, Q2-P11, FC1 to FC11, FC2b, FC3b, FC3c `keyed`, FC3c `placements`, FC3c `pointers` if landed, Q3 and every FC1b request landed by then. It reports:
- per control, each answer and its explanation;
- the mutation kill table;
- per admission test of `spelled` and `refused`, an input it admits and one it refuses, and the encoding test gate 4 names;
- the inputs an interpreter correction changed from their `test-data-v15` answer;
- per SPEC entry of `spec-delta`, the interpreter's agreement or correction;
- a public API change, as an observation;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

A spelled nomination at a placement FC3 does not admit, `test-data-v15`'s `inner` and `self` among them, any second nomination beside a spelled one, a spelling outside the admitted form, a keyed read, default or computation beside a spelled nomination, Q3 over one, a nomination under a partial call (FC10b), FC3c's `root`, `depth`, `kinds` and `pointers`, a gated Q1 answer on an admitted model, the retained corpus's closure (FC12) and certified UNSAT.
