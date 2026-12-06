# FC3c joins over group presence, group and field lists and counts in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the fourth `joins` request of item FC3c of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Undry-run: its dry run follows the [third `joins` request](FC3C-JOINS-OTHER-UPSTREAM-PROPOSAL.md)'s, whose profile it builds on. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, admits into Q1's and Q2's operations a keyed join that FC3c's third `joins` request leaves refused under `indexRoles`: a rule of its `joining` shape that also holds `GroupFilled` or `GroupNotFilled` of either side, a group list or `NumberOfFilledGroups` over the sides, or a field list or `NumberOfFilledFields` over fields directly in either side or over the sides themselves, and a starred side or side field under `AtLeastOneGroupFilled`, `NumberOfFilledGroups`, `AtLeastOneFieldFilled` or `NumberOfFilledFields`. It does so under a new profile `test-data-v37`, defined by [FC3c keyed joins over group presence, group and field lists and counts](../MODEL-ANALYSIS-CONTRACT.md#fc3c-index-joins-lists): `test-data-v36` with that refusal lifted for exactly a model that `test-data-v37`'s `profile` admits and its `refused` does not refuse. Q3 keeps refusing every model holding a joining rule.

The work builds on the newest profile the requests before it land, at least the third `joins` request's `test-data-v36`; should another request take this number first, it takes the next free number, as the `Profile and bytes` paragraph states.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| How these leaves read a joined row | [spec/07 §2.4](../../spec/07-repetition-and-iteration.md#24-reading-the-joined-row), ledger entries [`SPEC-2026-12-02-06`](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-12-02-06) and [`SPEC-2026-12-02-07`](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-12-02-07) | [`IndexJoinListLocks`](../../A12Kernel/Reference/Dm/IndexJoinListLocks.lean), [`IndexJoinGroupListLocks`](../../A12Kernel/Reference/Dm/IndexJoinGroupListLocks.lean) |
| What is admitted and what stays refused | [FC3c keyed joins over group presence, group and field lists and counts](../MODEL-ANALYSIS-CONTRACT.md#fc3c-index-joins-lists) | gate 1 |
| Contradiction controls | the fifteen controls of the [list-leaf](../sources/fc3c-index-key-probes.md#src-fc3c-join-list-leaves) checkpoint, the twelve of the [group-list controls](../sources/fc3c-index-key-probes.md#src-fc3c-join-group-list-controls) checkpoint and the five of the [starred controls](../sources/fc3c-index-key-probes.md#src-fc3c-join-star-controls) checkpoint, with their single-removal models and, for the first two, their check-only index-removal models, which only the model check reads | [`IndexJoinListLocks`](../../A12Kernel/Reference/Dm/IndexJoinListLocks.lean) and [`IndexJoinGroupListLocks`](../../A12Kernel/Reference/Dm/IndexJoinGroupListLocks.lean) for codes, acceptance and the index removals' classes; the captured Kernel artifacts for referenced fields and addresses |
| Evaluation rows | the requests gate 3 names | as above |

In short, the contract deciding where this is shorter:
- A joining rule may also hold `GroupFilled` and `GroupNotFilled` of either side; `AllGroupsFilled`, `AtLeastOneGroupFilled`, `NoGroupFilled`, `NotAllGroupsFilled` and `GroupsNotCollectivelyFilled` over the sides and `NumberOfFilledGroups` over both; and `AllFieldsFilled`, `AtLeastOneFieldFilled`, `MoreThanOneFieldFilled`, `NoFieldFilled`, `NotAllFieldsFilled`, `NotExactlyOneFieldFilled`, `FieldsNotCollectivelyFilled` and `NumberOfFilledFields` over fields directly in either side or over the sides. Beside a read of each side's field it may also hold `AtLeastOneGroupFilled` or `NumberOfFilledGroups` of one starred side, or `AtLeastOneFieldFilled` or `NumberOfFilledFields` of one starred side's field.
- A side holding only its key is a filled group. `GroupNotFilled` of a side holds exactly where the join leaves that side unmatched, the error side's at its `-5` address. A group list or group count reads each side as `GroupFilled` does. A field list or field count counts both joined rows' fields, a side operand naming its fields, its key included, and an unmatched side reads empty. A starred side ranges over every row of that side, the joined row or not.
- Measured: only the list-leaf, group-list, group-list controls and starred controls captures' models, lists and counts over the two sides or one field per side under String keys. For every other newly admitted model, every claim the contract makes, its model-check outcomes included, is assumed alike, **unverified**. Another starred operand or a group operand other than a side keeps `indexRoles`, as does Q3.

## Responsibilities

- **a12-dmkits** reads these models as the pointers state, in the generator's encoding and in its interpreter. Where its interpreter's account differs from spec/07 §2.4, the SPEC entry `spec-delta` names or the rows gate 3 names, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Profile and bytes.** `test-data-v37` replaces `test-data-v36`, which retires, and `test-data-v37-with-smt2` replaces `test-data-v36-with-smt2`. Should another request take this number first, this request takes the next free number as the contract's `numbering` states: every `test-data-v36` in this file, the comparison base in `unchanged` included, then reads the profile this one builds on, and every `test-data-v37` the next free number.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v37`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - every Q1 and Q2 result that `test-data-v36` answers with `indexRoles` for a model that `test-data-v37`'s `profile` admits and its `refused` does not refuse, now an answer or the first refusal later in the order than `indexRoles`; a model a refusal earlier in the order answers keeps it.

    Q3's results change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Q2-P11's own contract-revision field keeps its pin, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v36` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: `SPEC-2026-12-02-06` and `SPEC-2026-12-02-07` are this request's semantic basis. Gate 3 requires the interpreter's agreement on the evaluation rows; the handback states whether the interpreter agreed or was corrected.
- **This repository** owns the semantics in `spec/` and the contract in FC3c, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** Run these models of the [list-leaf capture](../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/), the [group-list controls capture](../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/) and the [starred controls capture](../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/) at the clock `2026-11-14T23:30:00.700Z`, through `model generate-test-data` and `model detect-contradictions` under both acceptance relations. Each answers `solverReportedUnsatWithinBounds` under both operations, explained by exactly the rules the table names, and lists the index declarations of `/P/R1` and `/P/R2` as fixed by admission.

   | Model | Explanation members |
   |---|---|
   | `JGAllU`, `JGMoreU`, `JGNotOneGU`, `JRSideFldAllU`, `JRSideFldCntU`, `JRFldCntU` | `J`, `PinK1`, `PinK2`, `NeedV1`, `NeedV2` |
   | `JGNotOneEqU` | `J`, `PinK1`, `PinK2`, `NeedV1`, `NeedV2`, `PinV1`, `PinV2` |
   | `JGBothGroupU`, `JRAllBothU`, `JRCntGt1U` | `J`, `PinK1`, `PinK2`, `NeedR1`, `NeedR2` |
   | `JGLeftGroupU` | `J`, `PinK1`, `PinK2`, `NeedR1`, `NeedV2` |
   | `JGRightGroupU` | `J`, `PinK1`, `PinK2`, `NeedV1`, `NeedR2` |
   | `JGLeftOrU`, `JRAnyBothU` | `J`, `NeedR1` |
   | `JRGncfBothU`, `JRCntEq1U` | `J`, `NeedR1`, `NoR2` |
   | `JGAnyU` | `J`, `NeedV1` |
   | `JGMissLeftU` | `J`, `NeedV2`, `NoR1` |
   | `JGMissRightU`, `JGFncfU`, `JRNoneRightU`, `JRNotAllGU`, `JRCntLt2GU`, `JRSideFldNoneU` | `J`, `NeedV1`, `NoR2` |
   | `JGNotAllGU` | `J`, `NeedV1`, `NoV2` |
   | `JGNotAllPGU` | `J`, `NeedV2`, `NoV1` |
   | `JGNoneGU` | `J`, `NeedR1`, `NoV1`, `NoV2` |
   | `JRStarFldAnyU`, `JRStarGrpAnyU` | `J`, `PinK1`, `PinK2`, `ReqV1`, `ReqV2`, `NeedR1`, `NeedR2` |
   | `JRStarFldCntU`, `JRStarGrpCntU` | `J`, `PinK1`, `PinK2`, `ReqV1`, `ReqV2`, `NeedR1`, `NeedTwoR2` |
   | `JRStarGrpOwnU` | `J`, `PinK1`, `PinK2`, `ReqV1`, `ReqV2`, `NeedTwoR1`, `NeedR2` |

   Each row holding content carries a key, which its index's mandatory check asks. `PinK1` and `PinK2` hold both keys at `a`, so a row on each side pairs; `Need…` rules ask a row or a filled `V` on a side and `No…` rules forbid one. So `J` fires on the forced rows: both `V` filled for `All`, `More` and `NotOneG`, both at `x` for `NotOneEq`, a key-only row on each side for `BothGroup`, an `R1` row and a filled partner `V`, or the reverse, for `LeftGroup` and `RightGroup`, any `R1` row for `LeftOr`, a filled `R1` `V` for `Any`, a partner key `R1` lacks for `MissLeft`, an `R1` `V` without a partner for `MissRight` and `Fncf`, an `R1` `V` beside an empty partner `V` for `NotAllG`, a partner `V` beside an empty `R1` `V` for `NotAllPG`, and an `R1` row with no `V` on either side for `NoneG`.

   Among the `JR…U` controls, `J` fires on a key-only row on each side for `AllBoth` and `CntGt1`, on both `V` filled for `SideFldAll`, `SideFldCnt` and `FldCnt`, on any `R1` row for `AnyBoth`, on an `R1` row without a partner for `GncfBoth` and `CntEq1`, and on an `R1` `V` without a partner for `NoneRight`, `NotAllG`, `CntLt2G` and `SideFldNone`.

   In the `JRStar…U` controls `J` reads `FieldFilled(V) And FieldFilled(/P/R2/V)` beside its starred leaf, and `ReqV1` and `ReqV2` ask a `V` in every row holding a key. `JRStarFldAnyU` and `JRStarGrpAnyU` pin both keys at `a`, so `J` fires on the forced pair. `JRStarFldCntU` and `JRStarGrpCntU` pin `R1`'s key at `a` and `R2`'s at `a` or `b` and ask two `R2` rows; `JRStarGrpOwnU` the reverse, so `J` fires on the pair at `a` only because the starred side's unmatched row at `b` counts.

   Each single removal of a rule accepts a document, as each capture's `-without-` models measure, so each rule is necessary, and every removal passes the model check, while removing either side's index declaration fails it, as the list-leaf and group-list controls captures' `model-check.json` record; the starred controls capture measures no index removal, so for its five controls that failure is **unverified** and assumed from the other captures.
2. **Witness agreement.** Every witness a gate-1 result carries, the explanations' included, under either relation, is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `validateFull`, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Evaluation.** Read these 1,344 rows from this repository at the pinned revision: every request of the [list-leaf capture](../../evidence/kernel-31.3.1/captures/fc3c-join-list-leaves-2026-12-02/), the [group-list capture](../../evidence/kernel-31.3.1/captures/fc3c-join-group-lists-2026-12-02/) the [group-list controls capture](../../evidence/kernel-31.3.1/captures/fc3c-join-group-list-controls-2026-12-02/) and the [starred controls capture](../../evidence/kernel-31.3.1/captures/fc3c-join-star-controls-2026-12-04/), each at its own clock. On each row the interpreter's messages equal the Kernel's in code, multiplicity, referenced fields and the message's `field` address, compared in the capture's notation.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's encoding, its admission or its explanation and nowhere else, is killed by a gate-1 answer. A kill is any answer other than the expected one, a refusal, `replayRejected` and a failed run included. The interpreter's own seams are gate 3's.
   - Admission: group presence, group or field lists or counts across a pair still refused: killed by the twenty-seven unstarred controls; a starred side leaf still refused: killed by the five `JRStar…U` controls.
   - Encoding: a starred side read as the joined row alone: killed by `JRStarFldCntU`, `JRStarGrpCntU` and `JRStarGrpOwnU`, whose forced pair then escapes `J`.
   - Encoding: a starred side read as empty: killed by the five `JRStar…U` controls likewise.
   - Encoding: a side holding only its key read as an empty group: killed by `JGBothGroupU`, `JGNoneGU`, `JRAllBothU` and `JRCntGt1U`.
   - Encoding: an unmatched side counted as a filled group: killed by `JRGncfBothU`, `JRCntEq1U`, `JRCntLt2GU`, `JRNoneRightU` and `JRNotAllGU`.
   - Encoding: a side operand of a field count dropping the side's key: killed by `JRSideFldCntU`.
   - Encoding: `GroupNotFilled` of the error side never firing for a key only the partner carries: killed by `JGMissLeftU`.
   - Encoding: an unmatched partner's field read as filled: killed by `JGFncfU` and `JGNotAllGU`.
   - Encoding: a field list reading a matched partner's field as empty: killed by `JGAllU`, `JGMoreU` and `JGNotOneGU`.
   - Explanation's constraint classification: a joined index declaration classified as removable: killed by the twenty-seven unstarred controls' explanations, each of which lists both as fixed by admission; the five starred controls are left out because their index removal was not measured.

   No gate-1 answer separates these generator seams, and gate 2 catches a generator mutant here only if it changes a witness:
   - every model the contract's `measured` leaves assumed, lists over more than one field per side among them; `JGNoneEq` and `JGNotAllEq`, which fire on no document;
   - the refusals of starred operands outside the admitted `star` leaves, of group operands other than a side and of Q3 over a joining rule, the partial refusal a new model now draws and a later refusal now answering one: the handback names each admission test with a refused and an admitted input;
   - Q1's reading of a new model, and field and entity fillability over one, which no gate here answers.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs this request's gates 1 to 4 end to end, publishing from the pinned contract archive. The earlier requests' gates may be shown by receipts at the same revision. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, each re-pinned only where this request's `changed` reaches it, or as the checkpoint cadence the programme rules for this request's group allows.

From those gates, every gate row, mutant and admission test whose model or refused input `test-data-v37` admits, or answers with a refusal later in the order than `indexRoles`, is excepted and answers as this request states, an excepted admission test taking a refused input outside the profile; the handback lists each.

The handback reports:
- per control, each answer and its explanation, with its constraints fixed by admission;
- the mutation kill table;
- per admission test of `profile` and `refused`, an input it admits and one it refuses;
- the inputs an interpreter correction changed from their `test-data-v36` answer;
- for `SPEC-2026-12-02-06` and `SPEC-2026-12-02-07`, the interpreter's agreement or correction;
- a public API change, as an observation;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

A starred operand outside the contract's `star` leaves or a group operand other than a side; Q3 over a joining rule (FC1b `joins`); a join under a frame or beside nested repetition (FC4b); a partial call (FC10b); FC3c's `pointers`; the retained corpus's closure (FC12) and certified UNSAT.
