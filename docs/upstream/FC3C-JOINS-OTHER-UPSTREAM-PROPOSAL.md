# FC3c joins over further leaves and key classes in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the third `joins` request of item FC3c of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Undry-run: its dry run waits for FC4b `goals`' profile to land, as FC10b's do. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, admits into Q1's and Q2's operations a keyed join that FC3c's second `joins` request leaves refused under `indexRoles`:

- a rule of its `joining` shape that also holds an Enumeration, Boolean, Date, `Length` or value-list leaf over fields directly in either sibling;
- a join under two Confirm keys, two keys of one custom type over String, a String key beside such a custom key, or two keys of different kinds among Date, DateTime, Time and date fragment;
- a join whose sides lie inside fixed groups or beside further nominations;
- a joining rule that also reads a field outside its pair in a non-repeatable group.

It does so under a new profile `test-data-v36`, defined by [FC3c keyed joins over further leaves and key classes](../MODEL-ANALYSIS-CONTRACT.md#fc3c-index-joins-other): `test-data-v35` with that refusal lifted for exactly a model that `test-data-v36`'s `profile` admits and its `refused` does not refuse. Q3 keeps refusing every model holding a joining rule.

The work builds on the newest profile the requests before it land, at least FC3c's second `joins` request's `test-data-v22`; should another request take this number first, it takes the next free number, as the `Profile and bytes` paragraph states.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| How these leaves read a joined row and how these keys pair | [spec/07 §2.2](../../spec/07-repetition-and-iteration.md#22-static-gates), [§2.4](../../spec/07-repetition-and-iteration.md#24-reading-the-joined-row) and [§3.6](../../spec/07-repetition-and-iteration.md#36-value-identity), ledger entries [`SPEC-2026-12-02-01`](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-12-02-01) to [`-03`](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-12-02-03) | [`IndexJoinLeafLocks`](../../A12Kernel/Reference/Dm/IndexJoinLeafLocks.lean) and [`IndexJoinKindLocks`](../../A12Kernel/Reference/Dm/IndexJoinKindLocks.lean) |
| How these shapes join and read outside the pair | [spec/07 §2.1](../../spec/07-repetition-and-iteration.md#21-frames) and [§2.4](../../spec/07-repetition-and-iteration.md#24-reading-the-joined-row), ledger entries [`SPEC-2026-12-02-04`](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-12-02-04), [`-05`](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-12-02-05) and [`SPEC-2026-11-19-04`](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-19-04)'s `PJoinDeep` rows | [`IndexJoinShapeLocks`](../../A12Kernel/Reference/Dm/IndexJoinShapeLocks.lean), [`IndexJoinOutsideLocks`](../../A12Kernel/Reference/Dm/IndexJoinOutsideLocks.lean) and [`IndexDepthLocks`](../../A12Kernel/Reference/Dm/IndexDepthLocks.lean) |
| What is admitted and what stays refused | [FC3c keyed joins over further leaves and key classes](../MODEL-ANALYSIS-CONTRACT.md#fc3c-index-joins-other) | gate 1 |
| Contradiction controls | the nine controls of the [other-leaves control](../sources/fc3c-index-key-probes.md#src-fc3c-join-other-controls) checkpoint and the four each of the [join-shape](../sources/fc3c-index-key-probes.md#src-fc3c-join-shapes) and [outside-read](../sources/fc3c-index-key-probes.md#src-fc3c-join-outside-reads) checkpoints, with their single-removal models and their check-only index-removal models, which only the model check reads | [`IndexJoinLeafControlLocks`](../../A12Kernel/Reference/Dm/IndexJoinLeafControlLocks.lean), [`IndexJoinShapeLocks`](../../A12Kernel/Reference/Dm/IndexJoinShapeLocks.lean) and [`IndexJoinOutsideLocks`](../../A12Kernel/Reference/Dm/IndexJoinOutsideLocks.lean) for codes, acceptance and the index removals' classes; the captured Kernel artifacts for referenced fields and addresses |
| Evaluation rows | the requests gate 3 names | as above |

In short, the contract deciding where this is shorter:
- A joining rule may also hold `==` and `!=` over Enumerations of the same values and over Booleans, all six comparisons over two Dates of one format and over two `Length`s of String fields or a `Length` and a whole number, and `FieldValueIncludedInValueList` and its negation over a String field, each operand unstarred and directly in either sibling or a literal. These leaves never fire against an empty operand, an unmatched side's included, except a `Length`, which reads such a field as `0`, so `Length(V) > Length(/P/R2/V)` fires on an unmatched partner.
- The pair's keys may also be two Confirm keys, which always pair; two keys of one custom type over String, or a String key beside one, which pair by equal text; a custom key its registered validator rejects draws its finding and pairs with no row; two temporal keys of different kinds pair by equal stored text, so only under one shared format.
- The pair's sides may each lie inside fixed groups below the root, and the model may hold further nominations outside both sides that no rule touching both reads. A fixed group above a side is transparent to the join, and an unread further nomination leaves it unchanged.
- A joining rule's leaves may also read a field of a non-repeatable group outside the pair, a root field or a fixed further nomination's field or key, which reads its one value at every visit.
- Measured: only the six captures' models and `PJoinDeep`, each varying one dimension from a String-keyed pair at a time, as the contract's `measured` states. For every other newly admitted model, combinations of these dimensions included, every claim the contract makes, its model-check outcomes included, is assumed alike, **unverified**. A comparison across kinds or temporal formats, other leaves, a repeatable further nomination a joining rule reads and Q3 keep `indexRoles`.

## Responsibilities

- **a12-dmkits** reads these models as the pointers state, in the generator's encoding and in its interpreter. Where its interpreter's account differs from spec/07 §2.1, §2.2, §2.4 and §3.6, the SPEC entries `spec-delta` names or the rows gate 3 names, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Profile and bytes.** `test-data-v36` replaces `test-data-v35`, which retires, and `test-data-v36-with-smt2` replaces `test-data-v35-with-smt2`. Should another request take this number first, this request takes the next free number as the contract's `numbering` states: every `test-data-v35` in this file, the comparison base in `unchanged` included, then reads the profile this one builds on, and every `test-data-v36` the next free number.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v36`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - every Q1 and Q2 result that `test-data-v35` answers with `indexRoles` for a model that `test-data-v36`'s `profile` admits and its `refused` does not refuse, now an answer or the first refusal later in the order than `indexRoles`; a model a refusal earlier in the order answers keeps it.

    Q3's results change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Q2-P11's own contract-revision field keeps its pin, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v35` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: `SPEC-2026-12-02-01` to `-05` and `SPEC-2026-11-19-04`'s `PJoinDeep` rows are this request's semantic basis. Gate 3 requires the interpreter's agreement on the evaluation rows; the handback states for each entry whether the interpreter agreed or was corrected.
- **This repository** owns the semantics in `spec/` and the contract in FC3c, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** Run these models of the [control capture](../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/) the [join-shape capture](../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/) and the [outside-read capture](../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/) at the clock `2026-11-14T23:30:00.700Z`, through `model generate-test-data` and `model detect-contradictions` under both acceptance relations, `JKCustU` and `JKStrCustU` with the call's registry registering `Code` by the pattern `[A-Z]{2}[0-9]`, as their requests declare. Each answers `solverReportedUnsatWithinBounds` under both operations, explained by exactly the rules the table names, and lists the index declarations of both sides as fixed by admission: `/P/R1` and `/P/R2`, `JDeepU`'s `/P/F/R1` and `/P/R2`, and `JDeepBothU`'s `/P/F1/R1` and `/P/F2/R2`.

   | Model | Explanation members |
   |---|---|
   | `JLEnEqU`, `JLEnNeU` | `J`, `PinK1`, `PinK2`, `PinE1`, `PinE2`, `NeedE1`, `NeedE2` |
   | `JLBoEqU` | `J`, `PinK1`, `PinK2`, `PinB1`, `PinB2`, `NeedB1`, `NeedB2` |
   | `JLDaLtU` | `J`, `PinK1`, `PinK2`, `PinD1`, `PinD2`, `NeedD1`, `NeedD2` |
   | `JLLenU` | `J`, `NeedV1`, `NoR2` |
   | `JLListU` | `J`, `PinK1`, `PinK2`, `PinV2`, `NeedV1`, `NeedV2` |
   | `JKConfU` | `J`, `NeedV1`, `NeedV2` |
   | `JKCustU`, `JKStrCustU` | `J`, `PinK1`, `PinK2`, `NeedV1`, `NeedV2` |
   | `JDeepU`, `JDeepBothU`, `JBesideRU`, `JBesideFU` | `J`, `PinK1`, `PinK2`, `NeedV1`, `NeedV2` |
   | `JOCU` | `J`, `PinK1`, `PinK2`, `NeedV1`, `NeedV2`, `NeedC` |
   | `JONWU` | `J`, `PinK1`, `PinK2`, `NeedV1`, `NeedV2`, `NeedW` |
   | `JONKU` | `J`, `PinK1`, `PinK2`, `NeedV1`, `NeedV2`, `PinV1`, `NeedNK`, `PinNK` |
   | `JOCEqU` | `J`, `PinK1`, `PinK2`, `NeedV1`, `NeedV2`, `PinV1`, `NeedC`, `PinC` |

   Each sibling row holding content carries a key, which its index's mandatory check asks, so each such row joins. In the leaf controls but `JLLenU`, `PinK1` and `PinK2` hold both String keys at `a`, the `Need` rules ask the compared field filled on each side and the other pins fix its value, so the two rows pair and `J` fires on their values: `A` beside `A` under `==` and `A` beside `B` under `!=`, two `true` Booleans, `2020-01-02` before `2020-01-03`, and the partner's `V` at the listed `ab`. In `JLLenU` `NeedV1` asks a filled `V` of `R1` and `NoR2` forbids a row of `R2`, so `J` reads the unmatched partner's `Length` as `0` and fires. In the key controls the `Need` rules ask a filled `V` on each side, two Confirm keys hold `true`, and the pins hold the custom and String keys at `AB1`, so the rows pair and the presence `J` fires.

   In the shape controls `PinK1` and `PinK2` hold both String keys at `a` and the `Need` rules ask a filled `V` on each side, so the rows pair through the fixed groups above them, or beside `R3` or `N`, and `J` fires. In the outside-read controls the same rules pair the rows, `NeedC` or `NeedW` fills the root's `C` or `N`'s `W`, and in `JONKU` and `JOCEqU` `PinV1` holds `R1`'s `V` at `x` while `NeedNK` and `PinNK`, or `NeedC` and `PinC`, hold `N`'s key or `C` at `x`, so `J` fires.

   Each single removal of a rule accepts a document, as the capture's `-without-` models measure, so each rule is necessary, and every removal passes the model check, while removing either side's index declaration fails it, as each capture's `model-check.json` records; removing `JBesideRU`'s `R3`, or `JBesideFU`'s or an outside-read control's `N` index declaration passes it.

   **Admission.** Over the 121 `JX` models of the [join-kind capture](../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/), each a presence join `FieldFilled(V) And FieldFilled(/P/R2/V)` under one ordered pair of eleven key kinds, with no registry, `model generate-test-data` under both relations answers the 25 pairs the model check admits, `JXC_C`, `JXX_X`, `JXS_X`, `JXX_S` and the twelve pairs of two different kinds among Date, DateTime, Time and date fragment newly, and refuses the other 96 under `modelCheck`, as the capture's `model-check.json` records.
2. **Witness agreement.** Every witness a gate-1 result carries, the explanations' included, under either relation, is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `validateFull`, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Evaluation.** Read these 908 rows from this repository at the pinned revision, each request at its own clock and with its declared registry:
   - every request of the [control capture](../../evidence/kernel-31.3.1/captures/fc3c-join-other-controls-2026-12-02/), of the [join-shape capture](../../evidence/kernel-31.3.1/captures/fc3c-join-shapes-2026-12-02/), of the [outside-read capture](../../evidence/kernel-31.3.1/captures/fc3c-join-outside-reads-2026-12-02/), of the [other-leaves capture](../../evidence/kernel-31.3.1/captures/fc3c-join-other-leaves-2026-12-02/) and of the [temporal-kind capture](../../evidence/kernel-31.3.1/captures/fc3c-join-temporal-kinds-2026-12-02/);
   - the [depth capture](../../evidence/kernel-31.3.1/captures/fc3c-depth-2026-11-20/)'s `request-PJoinDeep.json`;
   - the [join-kind capture](../../evidence/kernel-31.3.1/captures/fc3c-join-kinds-2026-12-02/)'s `request-JKConf.json` and `request-JKCust.json`.

   On each row the interpreter's messages equal the Kernel's in code, multiplicity, referenced fields and the message's `field` address, compared in the capture's notation.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's encoding, its admission or its explanation and nowhere else, is killed by a gate-1 answer. A kill is any answer other than the expected one, a refusal, `replayRejected` and a failed run included. The interpreter's own seams are gate 3's.
   - Admission: these leaves still refused: killed by `JLEnEqU`, `JLEnNeU`, `JLBoEqU`, `JLDaLtU`, `JLLenU` and `JLListU`.
   - Admission: Confirm, custom or String-beside-custom keys still refused: killed by `JKConfU`, `JKCustU`, `JKStrCustU`, `JXC_C`, `JXX_X`, `JXS_X` and `JXX_S`.
   - Admission: two keys of different temporal kinds still refused: killed by the twelve such `JX` models.
   - Admission: a fixed-nested pair or a pair beside a further nomination still refused: killed by `JDeepU` and `JDeepBothU`, and by `JBesideRU` and `JBesideFU`.
   - Admission: a joining rule reading a field outside the pair still refused: killed by `JOCU`, `JONWU`, `JONKU` and `JOCEqU`.
   - Encoding: an Enumeration or Boolean `==` never firing on a matched pair: killed by `JLEnEqU` and `JLBoEqU`, which then answer `verifiedSat`.
   - Encoding: an Enumeration `!=` never firing on a matched pair: killed by `JLEnNeU`.
   - Encoding: an unmatched partner's `Length` not reading `0`: killed by `JLLenU`.
   - Encoding: the value list read on the error side's field: killed by `JLListU`.
   - Encoding: Confirm, custom or String-beside-custom keys never paired: killed by `JKConfU`, `JKCustU` and `JKStrCustU` respectively.
   - Encoding: a side inside a fixed group never paired: killed by `JDeepU` and `JDeepBothU`.
   - Encoding: an outside field read as empty beside a joined row: killed by `JOCU`, `JONWU`, `JONKU` and `JOCEqU`.
   - Explanation's constraint classification: a joined index declaration classified as removable: killed by the seventeen controls' explanations, each of which lists both as fixed by admission.

   No gate-1 answer separates these generator seams, and gate 2 catches a generator mutant here only if it changes a witness:
   - every model the contract's `measured` leaves assumed; a leaf firing against an empty or unmatched operand where it must not, which no contradiction control forces; a `false` Boolean read as unfilled; a custom key its validator rejects pairing; two keys of different temporal kinds paired by the day they name rather than their text; Dates ordered by their text or day of month rather than their day, which no control separates: text order equals day order for any two `yyyy-MM-dd` dates, and `JLDaLtU`'s two lie one day apart in one month; and an unread further nomination joined into the pair, whose keys then add only unmatched visits that no control's rule fires on;
   - the refusals of other leaves in a rule across a pair, of Q3 over a joining rule, the partial refusal a new model now draws and a later refusal now answering one: the handback names each admission test with a refused and an admitted input;
   - Q1's reading of a new model, and field and entity fillability over one, which no gate here answers.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs this request's gates 1 to 4 end to end, publishing from the pinned contract archive. The earlier requests' gates may be shown by receipts at the same revision. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, each re-pinned only where this request's `changed` reaches it, or as the checkpoint cadence the programme rules for this request's group allows.

From those gates, every gate row, mutant and admission test whose model or refused input `test-data-v36` admits, or answers with a refusal later in the order than `indexRoles`, is excepted and answers as this request states, an excepted admission test taking a refused input outside the profile; the handback lists each.

The handback reports:
- per control, each answer and its explanation, with its constraints fixed by admission;
- per `JX` model, its answer or refusal;
- the mutation kill table;
- per admission test of `profile` and `refused`, an input it admits and one it refuses;
- the inputs an interpreter correction changed from their `test-data-v35` answer;
- per SPEC entry of `spec-delta`, the interpreter's agreement or correction;
- a public API change, as an observation;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

Arithmetic, `Not`, a category read, a group operand, or a comparison across kinds or temporal formats in a rule across a pair; a repeatable further nomination a joining rule reads, such as a three-group join; Q3 over a joining rule (FC1b `joins`); a join under a frame or beside nested repetition (FC4b); a partial call (FC10b); FC3c's `pointers`; the retained corpus's closure (FC12) and certified UNSAT.
