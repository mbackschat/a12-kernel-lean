# FC3c joins, wider: comparison leaves and Number, Boolean and temporal join keys in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the second `joins` request of item FC3c of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Sent as `a12-kernel-lean-agent-20261120T070547Z-fc3c-joins-wide` at `c96862c2758a8f655f4cc01881e750212eb5b84c`. The wording fixes after the fifth, blocker-free dry run, the closed `measured` statement's reach to captured models at other values, the scale gate on Number `==` and `!=`, fraction-digit minima, the other refused shapes, leaves in a rule across a pair and the index removals' outcomes, are unreviewed until the handback. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, admits into Q1's and Q2's operations a keyed join that FC3c's first `joins` request leaves refused under `indexRoles`: a rule of its `joining` shape that also compares fields across or within the two siblings, and a join whose two keys are Number, Boolean or temporal keys of one kind. It does so under a new profile `test-data-v22`, defined by [FC3c keyed joins over comparisons and further key kinds](../MODEL-ANALYSIS-CONTRACT.md#fc3c-index-joins-wide): `test-data-v21` with that refusal lifted for exactly a model that `test-data-v22`'s `profile` admits and its `refused` does not refuse. Q3 keeps refusing every model holding a joining rule.

The work builds on FC3c's `kinds` request, `test-data-v21`; it starts from the revision that lands that request's handback or a later one.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| How a joining rule reads a joined row and how keys pair | [spec/07 §2.3](../../spec/07-repetition-and-iteration.md#23-join-construction), [§2.4](../../spec/07-repetition-and-iteration.md#24-reading-the-joined-row) and [§3.6](../../spec/07-repetition-and-iteration.md#36-value-identity), ledger entry [`SPEC-2026-11-20-02`](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-20-02) | [`IndexJoinWideLocks`](../../A12Kernel/Reference/Dm/IndexJoinWideLocks.lean) |
| What is admitted and what stays refused | [FC3c keyed joins over comparisons and further key kinds](../MODEL-ANALYSIS-CONTRACT.md#fc3c-index-joins-wide) | gate 1 |
| Contradiction and witness controls | `JCmpOuterU`, `JCmpPartnerU`, `JKNumU`, `JKDateU`, `JKEnumU`, `JKBoolU`, `JStrS` and `JKDateFmtS` of the [join-control](../sources/fc3c-index-key-probes.md#src-fc3c-join-controls) checkpoint, with the contradiction controls' single-removal models and their check-only index-removal models, which only the model check reads | `IndexJoinWideLocks` for codes and acceptance; the captured Kernel artifacts for referenced fields and addresses; the index removals' outcomes in the capture's `model-check.json` |
| Evaluation rows | the requests gate 3 names | as above |

In short, the contract deciding where this is shorter:
- A joining rule may hold comparing leaves between unstarred fields directly in either sibling or a literal, `==` and `!=` over Strings and all six comparisons over Numbers, beside its presence leaves; a String ordering, and an `==` or `!=` across scales the model check refuses unless waived, keep the model check's refusal. An unmatched side reads empty: a Number as the fillable `0`, so a comparison against it fires as its value decides, at the `-5` address on the error side; a String comparison against an empty operand never fires.
- The pair's keys may be String, Enumeration, Number, Boolean or temporal keys of one kind. Number keys pair by value, visited once per token each side's declaration renders by [spec/07 §2.3](../../spec/07-repetition-and-iteration.md#23-join-construction), stripping trailing fractional zeros and padding to its minimum fraction digits, so `5` beside `5.00` fires twice under minima `0` and `2` (`JKNumU`) and once under equal minima (`JKNum`); temporal keys by stored text, so one day in two formats never pairs; Boolean and Enumeration keys by value.
- Measured: only the two captures' models, each varying one dimension at a time, as the contract's `measured` states: `==` and `!=` over Strings and `>` and `<` over Numbers between the two siblings' same field under String keys, and the presence join under Enumeration, Number, Boolean and Date keys. For every other newly admitted model, combinations of these dimensions included, every claim the contract makes, its model-check outcomes included, is assumed alike, **unverified**. Comparisons over Enumeration, Boolean or temporal operands, other leaves across a pair, Confirm, custom or mixed-kind keys and Q3 keep `indexRoles`.

## Responsibilities

- **a12-dmkits** reads these models as the pointers state, in the generator's encoding and in its interpreter. Where its interpreter's account differs from spec/07 §2.3, §2.4 and §3.6, `SPEC-2026-11-20-02` or the rows gate 3 names, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Profile and bytes.** `test-data-v22` replaces `test-data-v21`, which retires, and `test-data-v22-with-smt2` replaces `test-data-v21-with-smt2`. Should another request take `test-data-v22` first, this request takes the next free number as the contract's `profile` states: every `test-data-v21` in this file and in the contract section, the comparison base in `unchanged` included, then reads the profile this one builds on, and every `test-data-v22` the next free number.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v22`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - every Q1 and Q2 result that `test-data-v21` answers with `indexRoles` for a model that `test-data-v22`'s `profile` admits and its `refused` does not refuse, now an answer or the first refusal later in the order than `indexRoles`; a model a refusal earlier in the order answers keeps it.

    Q3's results change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Q2-P11's own contract-revision field keeps its pin, as FC11 left it, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v21` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: `SPEC-2026-11-20-02` and spec/07 §2.3, §2.4 and §3.6 are this request's semantic basis. Gate 3 requires the interpreter's agreement on the evaluation rows; the handback states whether the interpreter agreed or was corrected.
- **This repository** owns the semantics in `spec/` and the contract in FC3c, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** Run these models at the clock `2026-11-14T23:30:00.700Z`, through the operations of the table under both acceptance relations. A witness is any accepted document; the table names what a witness must hold where it is forced. Every contradiction control's explanation lists the index declarations of `/P/R1` and `/P/R2` as fixed by admission.

   | Model | `model generate-test-data` | `model detect-contradictions` |
   |---|---|---|
   | [`JCmpOuterU`](../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JCmpOuterU.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `J`, `Pos`, `NeedN` and `NoR2` |
   | [`JCmpPartnerU`](../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JCmpPartnerU.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `J`, `Neg`, `NeedN` and `NoR1` |
   | [`JKNumU`](../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JKNumU.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `J`, `Pin1`, `Pin2`, `NeedV1` and `NeedV2` |
   | [`JKDateU`](../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JKDateU.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `J`, `Pin1`, `Pin2`, `NeedV1` and `NeedV2` |
   | [`JKEnumU`](../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JKEnumU.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `J`, `Pin1`, `Pin2`, `NeedV1` and `NeedV2` |
   | [`JKBoolU`](../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JKBoolU.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `J`, `Pin1`, `Pin2`, `NeedV1` and `NeedV2` |
   | [`JStrS`](../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JStrS.json) | `verifiedSat`: an `R1` row holding `V` and no row of `R2` | `verifiedSat` |
   | [`JKDateFmtS`](../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/JKDateFmtS.json) | `verifiedSat`: an `R1` row keyed `2020-01-02` and an `R2` row keyed `02.01.2020`, each holding `V` | `verifiedSat` |

   Each sibling row holding content carries a key, which its index's mandatory check asks, so each such row joins. In `JCmpOuterU` `NeedN` asks a filled `N` of `R1`, `Pos` holds every filled one above `0` and `NoR2` forbids a row of `R2`, so the `R1` row's key has no partner and `J`, `[N] > [/P/R2/N]`, reads the partner's `N` as the fillable `0` and fires. In `JCmpPartnerU` `NeedN` asks a filled `N` of `R2`, `Neg` holds every filled one below `0` and `NoR1` forbids a row of `R1`, so `J` reads the unmatched error side's `N` as `0` and fires at its `-5` address. In the four key controls `Pin1` and `Pin2` hold every filled key of each side at one value, `JKNumU`'s `R2` key written `5.00` by its minimum of two fraction digits, and `NeedV1` and `NeedV2` ask a filled `V` on each side, so the two rows pair by the key's identity and the presence `J` fires.

   Each single removal of a rule accepts a document, as the capture's `-without-` models measure, so each rule is necessary, and every removal passes the model check, while removing either sibling's index declaration fails it, as the capture's `model-check.json` records. In `JStrS` `NeedV` asks a filled `V` of `R1` and `NoR2` forbids `R2`, and `J`, `[V] != [/P/R2/V]`, reads the absent partner's String as empty and stays silent. In `JKDateFmtS` the pins force the same day in both formats, which never pair.
2. **Witness agreement.** Every witness a gate-1 result carries, the explanations' included, under either relation, is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `validateFull`, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Evaluation.** Read these 209 rows from this repository at the pinned revision, each request at its own clock: every request of the [join-control capture](../../evidence/kernel-31.3.1/captures/fc3c-join-controls-2026-11-20/) and of the [join-leaf capture](../../evidence/kernel-31.3.1/captures/fc3c-join-leaves-2026-11-20/). On each row the interpreter's messages equal the Kernel's in code, multiplicity, referenced fields and the message's `field` address, compared in the capture's notation.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's encoding, its admission or its explanation and nowhere else, is killed by a gate-1 answer. A kill is any answer other than the expected one, a witness violating what the table forces, a refusal, `replayRejected` and a failed run included. The interpreter's own seams are gate 3's.
   - Admission: a comparing leaf still refused: killed by `JCmpOuterU`, `JCmpPartnerU` and `JStrS`.
   - Admission: Number, Boolean or temporal join keys still refused: killed for Number by `JKNumU`, for Boolean by `JKBoolU` and for temporal keys by `JKDateU` and `JKDateFmtS`.
   - Encoding: an unmatched partner's Number read so that a comparison against it does not fire: killed by `JCmpOuterU`.
   - Encoding: an unmatched error side's comparison not visited or not reading `0`: killed by `JCmpPartnerU`.
   - Encoding: a String comparison firing against an empty operand: killed by `JStrS`, which then answers `solverReportedUnsatWithinBounds`.
   - Encoding: Number keys paired by text: killed by `JKNumU`, whose `5` and `5.00` would then not pair.
   - Encoding: temporal keys paired by value: killed by `JKDateFmtS`, which then answers `solverReportedUnsatWithinBounds`.
   - Encoding: Boolean, Enumeration or same-format Date keys never paired: killed by `JKBoolU`, `JKEnumU` and `JKDateU` respectively.
   - Explanation's constraint classification: a joined index declaration classified as removable: killed by the six contradiction controls' explanations, each of which lists both as fixed by admission.

   No gate-1 answer separates these generator seams, and gate 2 catches a generator mutant here only if it changes a witness:
   - every model the contract's `measured` leaves assumed; a comparing leaf over a matched pair, of either kind; `<`, String `==`, and a String comparison at an unmatched error side or against a matched empty field, which no control forces; and a Number scale's second visit, which changes no acceptance;
   - the refusals of other leaves in a rule across a pair, of Confirm, custom and mixed-kind keys, of Q3 over a joining rule, the partial refusal a new model now draws and a later refusal now answering one: the handback names each admission test with a refused and an admitted input;
   - Q1's reading of a new model, and field and entity fillability over one, which no gate here answers.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs this request's gates 1 to 4 end to end, publishing from the pinned contract archive as a12-dmkits has since `acac5d679`. The earlier requests' gates may be shown by receipts at the same revision, as the FC9 to FC11 reviews accepted. At that revision the original test data generator request's gates 1 to 4 still pass, as do the gates of Q2-P9, Q2-P10, Q2-P11, FC1 to FC11, FC2b, FC3b, FC3c `keyed`, `placements`, `spellings`, `second`, `joins`, `root`, `depth` and `kinds`, FC3c `pointers` if landed, Q3 and every FC1b request landed by then.

From those gates, every gate row, mutant and admission test whose model or refused input `test-data-v22` admits, or answers with a refusal later in the order than `indexRoles`, is excepted and answers as this request states, an excepted admission test taking a refused input outside the profile. These include the first `joins` request's `PJoin1` row, whose comparison `[V] == [/P/R2/V]` is admitted and which at `test-data-v22` answers `verifiedSat` under both operations, and its mutant admitting a value comparison between the siblings, which `test-data-v22` retires; and every earlier admission test whose refused input is a joining rule with a comparing leaf or a pair keyed by Number, Boolean or temporal keys of one kind.

The handback reports:
- per control, each answer and its explanation, with its constraints fixed by admission, or its witness;
- the mutation kill table;
- per admission test of `profile` and `refused`, an input it admits and one it refuses;
- the inputs an interpreter correction changed from their `test-data-v21` answer;
- per SPEC entry of `spec-delta`, the interpreter's agreement or correction;
- a public API change, as an observation;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

Other leaves in a rule across a pair, such as `Length`, a value list, a category read, arithmetic, `Not`, a group operand or a comparison over Enumeration, Boolean or temporal operands; Confirm, custom-typed or mixed-kind join keys; Q3 over a joining rule (FC1b `joins`); a join under a frame or beside nested repetition (FC4b); a partial call (FC10b); FC3c's `pointers`; the retained corpus's closure (FC12) and certified UNSAT.
