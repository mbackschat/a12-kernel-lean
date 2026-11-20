# FC3c keyed value comparisons and group presences over further key kinds in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the keyed-leaf request of item FC3c's `kinds` of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Sent as `a12-kernel-lean-agent-20261120T162240Z-fc3c-keyed-kind-leaves` at `e4865dc7db3d0fb114403c1f0b5da452ae4e352e`. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, admits into Q1's and Q2's operations the keyed reads that FC3c's keyed-kinds request leaves refused under `indexRoles` in its closed shape: over a nomination whose key is a Date, Time, DateTime, date range, date fragment, Boolean, Confirm, Number allowing leading zeros or custom-typed key, a keyed value comparison and a keyed group presence. It does so under a new profile `test-data-v24`, defined by [FC3c keyed value comparisons and group presences over further key kinds](../MODEL-ANALYSIS-CONTRACT.md#fc3c-keyed-kind-leaves): `test-data-v23` with that refusal lifted for exactly a model that `test-data-v24`'s `profile` admits and its `refused` does not refuse. Q3 keeps refusing every keyed read.

The work builds on FC3c's keyed-kinds request, `test-data-v23`; it starts from the revision that lands that request's handback or a later one.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| How a key selects a row, and how each position reads it | [spec/08 §4](../../spec/08-paths-and-references.md#key-identity-at-lookup)'s key identity at lookup and §4.1's reading, ledger entries [`SPEC-2026-11-20-03`](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-20-03) and [`SPEC-2026-11-20-04`](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-20-04) | [`IndexKeyedKindLeafLocks`](../../A12Kernel/Reference/Dm/IndexKeyedKindLeafLocks.lean) |
| What is admitted and what stays refused | [FC3c keyed value comparisons and group presences over further key kinds](../MODEL-ANALYSIS-CONTRACT.md#fc3c-keyed-kind-leaves), building on [FC3c keyed reads over further key kinds](../MODEL-ANALYSIS-CONTRACT.md#fc3c-keyed-kinds) | gate 1 |
| Contradiction controls | the `A` and `B` control of each kind of the [keyed-kind leaf control](../sources/fc3c-index-key-probes.md#src-fc3c-keyed-kind-leaf-controls) checkpoint, with their single-removal models and their check-only index-removal models, which only the model check reads | [`IndexKeyedKindLeafControlLocks`](../../A12Kernel/Reference/Dm/IndexKeyedKindLeafControlLocks.lean) for codes and acceptance; the captured Kernel artifacts for referenced fields and addresses; the index removals' outcomes in the capture's `model-check.json` |
| Evaluation rows | the requests gate 3 names | as above |

In short, the contract deciding where this is shorter:
- `test-data-v23`'s closed `shape` stays, with its leaf widened: the model's only nomination `G`, of these kinds, directly below a non-repeatable root `P`; a validation rule declared directly in `P`, reporting on a field directly in `P`, every reference in whose condition beyond its leaves' operands is to a field directly in `P`. Besides `test-data-v23`'s field presences, a leaf is now `[G/F For k]`, `F` a direct Number field of `G`, as one whole side of `==` or `!=` whose other side is a Number literal or a Number field directly in `P`, or `GroupFilled(G For k)` or `GroupNotFilled(G For k)`.
- The keys are `test-data-v23`'s, unchanged, and a key selects by spec/08 §4's identity, the stored text for every kind but a Number key, as `test-data-v23` states.
- Each leaf reads the selected row as for String, Enumeration and Number keys: a row holding only its key is a filled group, and a no-match, an empty field key and an absent group read as a clean no-match, the Number's empty value being spec/08 §4.1's fillable `0`, so `!= 5` fires there and `== 5` does not, measured for a literal key no row carries and an absent group, while `== 0` fires, **unverified** over these kinds, and the negations fire, measured for a literal key and for `GroupNotFilled` by an empty or unmatched field key; the field-key `!=` and the other field-key negations are **unverified**. A stored custom key its registered validator rejects compromises the key column, so a key no clean row carries reads UNKNOWN and no leaf over it fires, either polarity included, as measured with the rejected key as its group's only row; a clean match beside a rejected row is **unverified**.
- Measured: only the two captures' models, as the contract's `measured` states: a repeatable `R` of three slots directly below the root, every position by a literal key, the value `==` and the group presences by a root field key, one format per temporal kind but Date's. For every other newly admitted model, and for a captured model read beyond what the cells name, every claim the contract makes, its model-check outcomes included, is assumed alike, **unverified**. Every keyed read of these kinds outside the contract's `leaf`, `nomination` and `rule`, a key of another type, among them a Date field key whose spellings coincide with the index's, as `ddMM` over `MMdd`, and a Date field key declaring a clock format over a Time index, which the captures measure for a later request, computations and Q3 keep `indexRoles`.

## Responsibilities

- **a12-dmkits** reads these models as the pointers state, in the generator's encoding and in its interpreter. Where its interpreter's account differs from spec/08 §4's key identity, `SPEC-2026-11-20-03`, `SPEC-2026-11-20-04` or the rows gate 3 names, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Profile and bytes.** `test-data-v24` replaces `test-data-v23`, which retires, and `test-data-v24-with-smt2` replaces `test-data-v23-with-smt2`. Should another request take `test-data-v24` first, this request takes the next free number as the contract's `profile` states: every `test-data-v23` in this file and in the contract section, the comparison base in `unchanged` included, then reads the profile this one builds on, and every `test-data-v24` the next free number.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v24`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - every Q1 and Q2 result that `test-data-v23` answers with `indexRoles` for a model that `test-data-v24`'s `profile` admits and its `refused` does not refuse, now an answer or the first refusal later in the order than `indexRoles`; a model a refusal earlier in the order answers keeps it.

    Q3's results change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Q2-P11's own contract-revision field keeps its pin, as FC11 left it, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v23` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: `SPEC-2026-11-20-04`'s extension of the key kinds' measured scope to the value comparisons and presences is this request's semantic delta, on spec/08 §4's key identity, whose `SPEC-2026-11-20-03` part FC3c keyed kinds carries and reports; its coinciding-spelling part, which gate 3's rows read, is admitted by a later request. Gate 3 requires the interpreter's agreement on the evaluation rows; the handback states, for `SPEC-2026-11-20-04`, whether the interpreter agreed or was corrected.
- **This repository** owns the semantics in `spec/` and the contract in FC3c, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** Run these models at the clock `2026-11-14T23:30:00.700Z`, `KLCustomA` and `KLCustomB` with the registry their captured requests name, through the operations of the table under both acceptance relations. Every control's explanation lists the index declaration of `/P/R` as fixed by admission.

   | Model | `model generate-test-data` | `model detect-contradictions` |
   |---|---|---|
   | [`KLDateA`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLDateA.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `A`, `C`, `PinN` and `ZOff` |
   | [`KLTimeA`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLTimeA.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `A`, `C`, `PinN` and `ZOff` |
   | [`KLDateTimeA`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLDateTimeA.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `A`, `C`, `PinN` and `ZOff` |
   | [`KLRangeA`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLRangeA.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `A`, `C`, `PinN` and `ZOff` |
   | [`KLFragA`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLFragA.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `A`, `C`, `PinN` and `ZOff` |
   | [`KLBoolA`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLBoolA.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `A`, `C`, `PinN` and `ZOff` |
   | [`KLConfirmA`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLConfirmA.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `A`, `C`, `PinN` and `ZOff` |
   | [`KLLzA`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLLzA.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `A`, `C`, `PinN` and `ZOff` |
   | [`KLCustomA`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLCustomA.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `A`, `C`, `PinN` and `ZOff` |
   | [`KLDateB`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLDateB.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `B`, `D`, `PinQ` and `ZOff` |
   | [`KLTimeB`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLTimeB.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `B`, `D`, `PinQ` and `ZOff` |
   | [`KLDateTimeB`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLDateTimeB.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `B`, `D`, `PinQ` and `ZOff` |
   | [`KLRangeB`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLRangeB.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `B`, `D`, `PinQ` and `ZOff` |
   | [`KLFragB`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLFragB.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `B`, `D`, `PinQ` and `ZOff` |
   | [`KLBoolB`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLBoolB.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `B`, `D`, `PinQ` and `ZOff` |
   | [`KLConfirmB`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLConfirmB.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `B`, `D`, `PinQ` and `ZOff` |
   | [`KLLzB`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLLzB.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `B`, `D`, `PinQ` and `ZOff` |
   | [`KLCustomB`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLCustomB.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `B`, `D`, `PinQ` and `ZOff` |

   Each rule of `P` ends `And FieldNotFilled(Z)` but `ZOff`, `FieldFilled(Z)`, which keeps `Z` empty; `k` is the kind's literal key.
   - The `A` controls hold `A`, `[/P/R/N For k] == 5`, which forbids 5 at the selected row, `C`, `FieldNotFilled(/P/R/N For k)`, which asks a row keyed `k` holding `N`, and in `R` `PinN`, `FieldFilled(N) And [N] != 5`, which holds every filled `N` at 5.
   - The `B` controls hold `B`, `[/P/R/N For k] != 5`, which fires on a no-match and so asks a row keyed `k` holding 5, `D`, `GroupFilled(/P/R For Q)`, which forbids a row keyed `Q`, and `PinQ`, `(FieldNotFilled(Q) Or …) And FieldNotFilled(Z)`, which asks `Q` filled and holds it at the literal's value, or, for Confirm and custom keys, whose only sound key is the literal's, only asks `Q` filled. `KLLzB`'s index allows leading zeros and no fraction digits, so a `Q` of `007` selects the row keyed `7`.

   In each control, each single removal of a rule accepts a document, as the capture's `-without-` models measure, so each rule is necessary, and every removal passes the model check, while removing the index declaration fails it with `MVK_NO_INDEX_FIELD`, as the capture's `model-check.json` records.
2. **Witness agreement.** Every witness a gate-1 result carries, the explanations' included, under either relation, is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `validateFull`, under kernel 31.3.1 at the same clock and registry, both strategies agreeing.
3. **Evaluation.** Read these 559 rows from this repository at the pinned revision, each request at its own clock and with its own registry: every request of the [keyed-kind leaf control capture](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/) and of the [keyed-kind leaf capture](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/). On each row the interpreter's messages equal the Kernel's in code, multiplicity, referenced fields and the message's `field` address, compared in the capture's notation.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's encoding, its admission or its explanation and nowhere else, is killed by a gate-1 answer. A kill is any answer other than the expected one, a witness violating what the table forces, a refusal, `replayRejected` and a failed run included. The interpreter's own seams are gate 3's.
   - Admission: a keyed value comparison over one of these kinds still refused: killed by that kind's `A` and `B` controls; a keyed group presence still refused: killed by that kind's `B` control.
   - Encoding: a keyed value read never selecting its row: killed by the `A` control of its kind, which then accepts a row keyed `k` holding 5.
   - Encoding: a no-match value read as unknown or false rather than empty, so `!=` stays silent there: killed by the `B` control of each kind, which then accepts a document without a row keyed `k`.
   - Encoding: a keyed group presence by a field key never selecting its row: killed by the `B` control of each kind, which then accepts `Q` beside the row it keys.
   - Explanation's constraint classification: the index declaration classified as removable: killed by the eighteen controls' explanations, each of which lists it as fixed by admission.

   No gate-1 answer separates these generator seams, and gate 2 catches a generator mutant here only if it changes a witness:
   - every model the contract's `measured` leaves assumed, such as a value comparison against a Number field or against `0`, `!=` by a field key, a fixed nomination, other formats and an unregistered custom key;
   - measured seams no control separates: `==` by a field key, `GroupFilled` and `GroupNotFilled` by a literal key and `GroupNotFilled` by a field key, which no control holds; a row holding only its key read as an empty group, and its empty Number cell read other than as `0`, which the `B` controls' `D` rejects before it matters; a leading-zero Number key, literal or field, selecting by text, which a witness may avoid by spelling the row as the key; an empty field key read other than as a clean no-match, which no control's witness needs; a value comparison firing over a root holding nothing, which the root's content gate keeps silent and no control's contradiction reaches; and a rejected stored key leaving the reads silent, which draws its own finding wherever it stands;
   - the refusals of keyed reads outside the contract's `leaf`, `nomination` and `rule`, of a key of another type, of a keyed read in a computation, of Q3 over a keyed read, the partial refusal a new model now draws and a later refusal now answering one: the handback names each admission test with a refused and an admitted input;
   - Q1's reading of a new model, and field and entity fillability over one, which no gate here answers.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs this request's gates 1 to 4 end to end, publishing from the pinned contract archive as a12-dmkits has since `acac5d679`. The earlier requests' gates may be shown by receipts at the same revision, as the FC9 to FC11 reviews accepted. At that revision the original test data generator request's gates 1 to 4 still pass, as do the gates of Q2-P9, Q2-P10, Q2-P11, FC1 to FC11, FC2b, FC3b, FC3c `keyed`, `placements`, `spellings`, `second`, `joins` (both requests), `root`, `depth`, `kinds` and keyed kinds, FC3c `pointers` if landed, Q3 and every FC1b request landed by then.

From those gates, every gate row, mutant and admission test whose model or refused input `test-data-v24` admits, or answers with a refusal later in the order than `indexRoles`, is excepted and answers as this request states, an excepted admission test taking a refused input outside the profile. These include every earlier admission test whose refused input is a keyed value comparison or group presence over a nomination of a kind `test-data-v23` names, such as FC3c keyed kinds' own, within the contract's `leaf`, `nomination` and `rule`.

The handback reports:
- per control, each answer and its explanation, with its constraints fixed by admission, or its witness;
- the mutation kill table;
- per admission test of `profile`, `leaf`, `keys` and `refused`, an input it admits and one it refuses;
- the inputs an interpreter correction changed from their `test-data-v23` answer;
- per SPEC entry of `spec-delta`, the interpreter's agreement or correction;
- a public API change, as an observation;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

Keyed reads of these kinds outside the contract's `leaf`, `nomination` and `rule`, such as an aggregate, list, filter, quantifier or category operand, a value read beside arithmetic, a nomination placed elsewhere or a rule declared elsewhere (FC3c `kinds`' later requests); a field key of another declared type, the two complete-date formats `test-data-v23` pairs excepted, a Date field declaring `ddMM` over a Date index declaring `MMdd` and the converse among them (FC3c `kinds`' later requests); a keyed read in a computation and Q3 over one (FC1b `index`'s `keyed`); keyed reads below a key's frame or beside nested repetition (FC4b); a partial call (FC10b); FC3c's `pointers`; the retained corpus's closure (FC12) and certified UNSAT.
