# FC3c depth: index nominations at any depth and in any number in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the `depth` request of item FC3c of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Sent as `a12-kernel-lean-agent-20261120T043839Z-fc3c-depth` at `43205d5d7f812e2f13fd50744de4b489e3f993eb`. The wording fixes after the third, blocker-free dry run, the measured list, the partial detail's resolved form, `PRootN`'s basis, the clock and the touching mutant's construction, are unreviewed until the handback. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, admits into Q1's and Q2's operations a model holding any number of index nominations on any of its groups, each otherwise of FC3's kinds and spelled by name or in `spellings`' admitted form, which `test-data-v19` refuses under the feature `indexRoles` unless the set is one that FC3 or an earlier FC3c request admits. It does so under a new profile `test-data-v20`, defined by [FC3c nominations at any depth](../MODEL-ANALYSIS-CONTRACT.md#fc3c-index-depth): `test-data-v19` with that refusal lifted for exactly a model that `test-data-v20`'s `profile` admits and its `refused` does not refuse. Q3 keeps refusing every new model.

The work builds on FC3c's `root` request, `test-data-v19`; it starts from the revision that lands that request's handback or a later one.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Which checks each nomination arms, wherever it lies and beside any others | [spec/03 §B.4](../../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique), ledger entry [`SPEC-2026-11-19-04`](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-19-04) | [`IndexDepthLocks`](../../A12Kernel/Reference/Dm/IndexDepthLocks.lean) |
| What is admitted and what stays refused | [FC3c nominations at any depth](../MODEL-ANALYSIS-CONTRACT.md#fc3c-index-depth) | gate 1 |
| Contradiction, witness and refusal controls | `CD3M`, `CDRU`, `CThreeU`, `CSpellPairU`, `CDUS` and `PJoinDeep` of the [depth](../sources/fc3c-index-key-probes.md#src-fc3c-depth) checkpoint, with the contradiction controls' single-removal models, a removal of a non-member index checked by the model check alone, as the capture's `model-check.json` records; `PRootN` of the [root](../sources/fc3c-index-key-probes.md#src-fc3c-root) checkpoint and `PSpellInner` of the [spelling](../sources/fc3c-index-key-probes.md#src-fc3c-spellings) checkpoint, earlier refusal controls this profile admits, as unforced witness controls, `PRootN` model-checked only | `IndexDepthLocks` for codes and acceptance, and the spelling locks for `PSpellInner`'s rows, `PRootN` resting on spec/03 §B.4 and gate 2; the captured Kernel artifacts for referenced fields and addresses |
| Evaluation rows | the requests gate 3 names | as above |

In short, the contract deciding where this is shorter:
- Any set of nominations is admitted, each on any group, by name or by `spellings`' admitted form, of FC3's kinds, within the profile's single repetition level; a Number key, spelled nominations off FC3's placements but `PSpellInner`'s, a fixed key's content gate over content nested below its group and compositions not measured are assumed to arm alike, **unverified**.
- Each nomination arms its own group kind's checks within its own group, beside any others: a fixed key is required where its group holds content and never compared across the rows of any repeatable group enclosing it, a repeatable key is required at each row holding content or created empty and unique across its group's rows.
- In a new model a keyed read, a default, a computation, a rule touching two unnested repeatable groups (whatever its shape, a sibling pair's join included) and Q3 draw `indexRoles`, `modelCheck` and `nestedRepetition` preceding; any later refusal now answers.

## Responsibilities

- **a12-dmkits** reads these models as the pointers state, in the generator's encoding and in its interpreter. Where its interpreter's account differs from `SPEC-2026-11-19-04` at these placements or from the rows gate 3 names, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Profile and bytes.** `test-data-v20` replaces `test-data-v19`, which retires, and `test-data-v20-with-smt2` replaces `test-data-v19-with-smt2`. Should another request take `test-data-v20` first, this request takes the next free number as the contract's `profile` states: every `test-data-v19` in this file and in the contract section, the comparison base in `unchanged` included, then reads the profile this one builds on, and every `test-data-v20` the next free number.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v20`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - every Q1 and Q2 result that `test-data-v19` answers with `indexRoles` for a model that `test-data-v20`'s `profile` admits and its `refused` does not refuse, now an answer or the first refusal later in the order than `indexRoles`; a model a refusal earlier in the order answers keeps it.


    Q3's results change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Q2-P11's own contract-revision field keeps its pin, as FC11 left it, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v19` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: `SPEC-2026-11-19-04` is this request's semantic basis for nominations at any depth and in any number; its other parts are FC3c's `placements`, `spellings`, `second` and `root` requests'. Gate 3 requires the interpreter's agreement on the evaluation rows; the handback states whether the interpreter agreed or was corrected.
- **This repository** owns the semantics in `spec/` and the contract in FC3c, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** Run these models at the clock `2026-11-14T23:30:00.700Z`, through the operations of the table under both acceptance relations. A witness is any accepted document; the table names what a witness must hold where it is forced. Every contradiction control's explanation lists no constraint fixed by admission.

   | Model | `model generate-test-data` | `model detect-contradictions` |
   |---|---|---|
   | [`CD3M`](../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/CD3M.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `KFill`, `NeedW` and the index declaration of `/P/F/G/N` |
   | [`CDRU`](../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/CDRU.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `Two` and the index declaration of `/P/F/G/R` |
   | [`CThreeU`](../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/CThreeU.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `Two` and the index declaration of `/P/R` |
   | [`CSpellPairU`](../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/CSpellPairU.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `Two` and the index declaration of `/P/R1` |
   | [`CDUS`](../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/CDUS.json) | `verifiedSat`: two rows of `U`, each holding `F/N` keyed `A` | `verifiedSat` |
   | [`PRootN`](../../evidence/kernel-31.3.1/captures/fc3c-root-2026-11-20/PRootN.json) | `verifiedSat` | `verifiedSat` |
   | [`PSpellInner`](../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/PSpellInner.json) | `verifiedSat` | `verifiedSat` |
   | [`PJoinDeep`](../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/PJoinDeep.json) | refused, `indexRoles` | refused, `indexRoles` |

   In `CD3M` `NeedW` asks a filled `W` of the fixed `N` three groups deep while `KFill` forbids its key, so the mandatory check rejects every document. In `CDRU`, `CThreeU` and `CSpellPairU` `Two` asks two rows of the explained repeatable group, keyed by a one-value Enumeration: rows keyed by that value draw the uniqueness check and rows with an empty key the mandatory check, so its index declaration rejects every document `Two` accepts within the declared values; in `CSpellPairU` that group's nomination is spelled `./K`.

   Each single removal of a member accepts a document, as the capture's `-without-` models measure (`empty`, `w` or `wk` in `CD3M`, `empty` or `twoA` in the others), so each member is necessary; the other index declarations are no members, since the named members alone already reject every document, and every removal passes the model check, as the capture's `model-check.json` records. In `CDUS` `NeedTwo` asks two filled keys of the one-value Enumeration in `U`'s two rows, so every accepted document holds the same key in both.
2. **Witness agreement.** Every witness a gate-1 result carries, the explanations' included, under either relation, is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `validateFull`, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Evaluation.** Read these 57 rows from this repository at the pinned revision, each request at its own clock: those of `CD3M`, `CDRU`, `CThreeU` and `CSpellPairU`, each with its run `-without-` models, and of `CDUS` in the [depth capture](../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/), and that of `PSpellInner` in the [spelling capture](../../evidence/kernel-31.3.1/captures/fc3c-spellings-2026-11-20/). On each row the interpreter's messages equal the Kernel's in code, multiplicity, referenced fields and the message's `field` address, compared in the capture's notation. `PJoinDeep`'s rows are FC3c `joins`' later requests'.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's encoding, its admission or its explanation and nowhere else, is killed by a gate-1 answer. A kill is any answer other than the expected one, a witness violating what the table forces, a refusal, `replayRejected` and a failed run included. The interpreter's own seams are gate 3's.
   - Admission: a new model still refused: killed by every control but `PJoinDeep`.
   - Admission: a touching rule admitted in a new model, a construction admitting `PJoinDeep`'s `J` among them: killed by `PJoinDeep`.
   - Encoding: a nomination off the placements earlier requests admit left unarmed: killed by `CD3M` and `CDRU`.
   - Encoding: only the first two nominations in element pre-order encoded: killed by `CThreeU`, whose explained nomination `R` comes third.
   - Encoding: a fixed nomination's uniqueness check armed across the rows of a repeatable group enclosing it: killed by `CDUS`, which then answers `solverReportedUnsatWithinBounds`.
   - Encoding: a spelled nomination beside another left unarmed: killed by `CSpellPairU`.
   - Explanation's constraint classification: an index declaration of a new model classified as fixed: killed by the explanations of `CD3M`, `CDRU`, `CThreeU` and `CSpellPairU`, each of which names it and lists no constraint fixed by admission.

   No gate-1 answer separates these generator seams, and gate 2 catches a generator mutant here only if it changes a witness:
   - a Number key, a spelled nomination off FC3's placements, whose resolution `PSpellInner`'s witness does not force, and compositions not measured;
   - a fixed nomination's content gate read from an ancestor's content or ignoring content nested below its group, since `CD3M` fills only `N`'s own `W`: the handback names an encoding test of each;
   - the refusals of a keyed read, a default, a computation and Q3 in a new model, and of a touching rule in one by each of `second`'s touching arms, the `joining` shape between siblings beside a further nomination included, the partial refusal a new model now draws and a later refusal now answering one: the handback names each admission test with a refused and an admitted input;
   - Q1's reading of a new model, and field and entity fillability over one, which no gate here answers.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs this request's gates 1 to 4 end to end, publishing from the pinned contract archive as a12-dmkits has since `acac5d679`. The earlier requests' gates may be shown by receipts at the same revision, as the FC9 to FC11 reviews accepted. At that revision the original test data generator request's gates 1 to 4 still pass, as do the gates of Q2-P9, Q2-P10, Q2-P11, FC1 to FC11, FC2b, FC3b, FC3c `keyed`, `placements`, `spellings`, `second`, `joins` and `root`, FC3c `pointers` if landed, Q3 and every FC1b request landed by then.

From those gates, every gate row, mutant and admission test whose model or refused input `test-data-v20` admits, or answers with a refusal later in the order than `indexRoles`, is excepted and answers as this request states, an excepted admission test taking a refused input outside the profile, such as `PJoinDeep`'s. These include `root`'s `PRootN` row and `spellings`' `PSpellInner` row, each of which at `test-data-v20` answers `verifiedSat` under both operations, as gate 1 states; `root`'s mutant admitting a second nomination beside a root nomination and `spellings`' mutant admitting a spelled nomination at the `inner` placement, which `test-data-v20` retires; and every earlier admission test whose refused input is a nomination set this profile admits, such as a third nomination, a pair `second` does not list, a spelled nomination beside another or off FC3's placements, and a second nomination beside a root nomination.

The handback reports:
- per control, each answer and its explanation, with its constraints fixed by admission, or its witness;
- the mutation kill table;
- per admission test of `profile` and `refused`, an input it admits and one it refuses;
- the inputs an interpreter correction changed from their `test-data-v19` answer;
- per SPEC entry of `spec-delta`, the interpreter's agreement or correction;
- a public API change, as an observation;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

A keyed read, default or computation in a new model, a rule touching two unnested repeatable groups in one (FC3c `joins`), Q3 over one, a nomination under a partial call (FC10b), nested repetition (FC4b), FC3c's `kinds` and `pointers`, the retained corpus's closure (FC12) and certified UNSAT.
