# FC3c keyed reads over further key kinds: temporal, Boolean, Confirm, leading-zero Number and custom keys in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the keyed-read request of item FC3c's `kinds` of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Sent as `a12-kernel-lean-agent-20261120T091148Z-fc3c-keyed-kinds` at `608e4d50757f182fdebe65da55555bc6786e4f5c`. The wording fixes after the seventh, blocker-free dry run, the Excluded clause's declared Date formats, the refusals-table row's root placement and the lock docstrings' wrapping, are unreviewed until the handback. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, admits into Q1's and Q2's operations a keyed read that FC3c's `kinds` request leaves refused under `indexRoles`: a keyed read of a nomination whose key is a Date, Time, DateTime, date range, date fragment, Boolean, Confirm, Number allowing leading zeros or custom-typed key, as a keyed field presence in a rule of the root group whose every other reference is to a field directly in the root. It does so under a new profile `test-data-v23`, defined by [FC3c keyed reads over further key kinds](../MODEL-ANALYSIS-CONTRACT.md#fc3c-keyed-kinds): `test-data-v22` with that refusal lifted for exactly a model that `test-data-v23`'s `profile` admits and its `refused` does not refuse. Q3 keeps refusing every keyed read.

The work builds on FC3c's second `joins` request, `test-data-v22`; it starts from the revision that lands that request's handback or a later one.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| How a key selects a row over each key kind | [spec/08 §4](../../spec/08-paths-and-references.md#key-identity-at-lookup)'s key identity at lookup, ledger entry [`SPEC-2026-11-20-03`](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-20-03) | [`IndexKeyedKindLocks`](../../A12Kernel/Reference/Dm/IndexKeyedKindLocks.lean) |
| What is admitted and what stays refused | [FC3c keyed reads over further key kinds](../MODEL-ANALYSIS-CONTRACT.md#fc3c-keyed-kinds), building on [FC3c keyed reads](../MODEL-ANALYSIS-CONTRACT.md#fc3c-keyed-reads) | gate 1 |
| Contradiction and witness controls | `KRDateU`, `KRTimeU`, `KRDateTimeU`, `KRRangeU`, `KRFragU`, `KRBoolU`, `KRConfirmU`, `KRLzU`, `KRCustomU` and `KRDateFmtS` of the [keyed-kind control](../sources/fc3c-index-key-probes.md#src-fc3c-keyed-kind-controls) checkpoint, with the contradiction controls' single-removal models and their check-only index-removal models, which only the model check reads | `IndexKeyedKindLocks` for codes and acceptance; the captured Kernel artifacts for referenced fields and addresses; the index removals' outcomes in the capture's `model-check.json` |
| Evaluation rows | the requests gate 3 names | as above |

In short, the contract deciding where this is shorter:
- One closed shape is admitted, the contract's `shape`: the model's only nomination `G`, of these kinds, directly below a non-repeatable root `P`; the keyed leaf `FieldFilled(G/F For k)` or `FieldNotFilled(G/F For k)`, `F` a direct Number or String field of `G`; a validation rule declared directly in `P`, reporting on a field directly in `P`, every reference in whose condition other than a leaf's `G/F` operand, each field key included, is to a field directly in `P`. The key is a quoted literal the model check admits, a field directly in `P` whose `fieldType` equals the index field's as a JSON value, or over a Date index declaring the format `yyyy-MM-dd` or `dd.MM.yyyy` a Date field directly in `P` declaring the other.
- A Number key allowing leading zeros selects by value, as each literal key `7`, `007` and `7.00` selecting each stored key `7`, `007` and `7.00`, and the field keys `007`, `7` and `07` selecting the stored keys `7`, `007` and `7.00` respectively, measure; other key pairs, stored spellings such as `07` included, are **unverified**. Every other kind selects by the exact stored text: a temporal key only a row whose index stores its own spelling, so a Date field key in the other of those two formats selects nothing in either direction; a Boolean key the row of its value; a Confirm key `"true"` the row holding `true`. A stored key its registered validator rejects is selected by no key, as measured for a pattern rejection; other formal findings are **unverified**.
- Measured: only the two captures' models, as the contract's `measured` states: `FieldFilled(/P/R/V For k)` in rules of the root over a repeatable group directly below it, by literal and root-field keys, one format per temporal kind but Date's two. For every other newly admitted model, and for a captured model read beyond what the cells name, every claim the contract makes, its model-check outcomes included, is assumed alike, **unverified**. Every keyed read of these kinds outside that shape, value comparisons and group presences included, a key of another type, computations and Q3 keep `indexRoles`.

## Responsibilities

- **a12-dmkits** reads these models as the pointers state, in the generator's encoding and in its interpreter. Where its interpreter's account differs from spec/08 §4's key identity, `SPEC-2026-11-20-03` or the rows gate 3 names, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Profile and bytes.** `test-data-v23` replaces `test-data-v22`, which retires, and `test-data-v23-with-smt2` replaces `test-data-v22-with-smt2`. Should another request take `test-data-v23` first, this request takes the next free number as the contract's `profile` states: every `test-data-v22` in this file and in the contract section, the comparison base in `unchanged` included, then reads the profile this one builds on, and every `test-data-v23` the next free number.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v23`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - every Q1 and Q2 result that `test-data-v22` answers with `indexRoles` for a model that `test-data-v23`'s `profile` admits and its `refused` does not refuse, now an answer or the first refusal later in the order than `indexRoles`; a model a refusal earlier in the order answers keeps it.

    Q3's results change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Q2-P11's own contract-revision field keeps its pin, as FC11 left it, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v22` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: `SPEC-2026-11-20-03` and spec/08 §4's key identity are this request's semantic basis. Gate 3 requires the interpreter's agreement on the evaluation rows; the handback states whether the interpreter agreed or was corrected.
- **This repository** owns the semantics in `spec/` and the contract in FC3c, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** Run these models at the clock `2026-11-14T23:30:00.700Z`, `KRCustomU` with the registry its captured request names, through the operations of the table under both acceptance relations. A witness is any accepted document; the table names what a witness must hold where it is forced. Every contradiction control's explanation lists the index declaration of `/P/R` as fixed by admission.

   | Model | `model generate-test-data` | `model detect-contradictions` |
   |---|---|---|
   | [`KRDateU`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRDateU.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `L`, `NeedV` and `Pin` |
   | [`KRTimeU`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRTimeU.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `L`, `NeedV` and `Pin` |
   | [`KRDateTimeU`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRDateTimeU.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `L`, `NeedV` and `Pin` |
   | [`KRRangeU`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRRangeU.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `L`, `NeedV` and `Pin` |
   | [`KRFragU`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRFragU.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `L`, `NeedV` and `Pin` |
   | [`KRBoolU`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRBoolU.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `L`, `NeedV` and `Pin` |
   | [`KRConfirmU`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRConfirmU.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `L` and `NeedV` |
   | [`KRLzU`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRLzU.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `L`, `NeedV` and `Pin` |
   | [`KRCustomU`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRCustomU.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `L` and `NeedV` |
   | [`KRDateFmtS`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/KRDateFmtS.json) | `verifiedSat`: `Q` at `02.01.2020` and an `R` row keyed `2020-01-02` holding `V` | `verifiedSat` |

   In each contradiction control `L`, `FieldFilled(/P/R/V For k) And FieldNotFilled(Z)` with `k` a literal, and `NeedV`, `NumberOfFilledFields(/P/R*/V) < 1 Or FieldFilled(Z)`, ask a filled `V` beside an empty `Z`. The row holding it carries a key, which the index's mandatory check asks ([spec/03 §B.4](../../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique)), and `Pin`, in `R`, holds every filled key at the literal's value, so the row is selected and `L` fires. `KRLzU`'s index allows leading zeros and no fraction digits, and its key `"7"` selects a row keyed `007` as well. `KRConfirmU` needs no pin, a Confirm key being `true` or formally invalid, and `KRCustomU` none, its registered pattern `A` admitting only the key `A`.

   In each contradiction control, each single removal of a rule accepts a document, as the capture's `-without-` models measure, so each rule is necessary, and every removal passes the model check, while removing the index declaration fails it with `MVK_NO_INDEX_FIELD`, as the capture's `model-check.json` records. In `KRDateFmtS` `NeedV`, `NeedQ`, `Pin` and `PinQ` force a filled `V`, the `yyyy-MM-dd` key and the `dd.MM.yyyy` field `Q` on 2 January 2020, and `J`, `FieldFilled(/P/R/V For Q) And FieldNotFilled(Z)`, stays silent, since the two spellings never select one another.
2. **Witness agreement.** Every witness a gate-1 result carries, the explanations' included, under either relation, is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `validateFull`, under kernel 31.3.1 at the same clock and registry, both strategies agreeing.
3. **Evaluation.** Read these 129 rows from this repository at the pinned revision, each request at its own clock and with its own registry: every request of the [keyed-kind control capture](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-controls-2026-11-20/) and of the [keyed-kind capture](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kinds-2026-11-20/). On each row the interpreter's messages equal the Kernel's in code, multiplicity, referenced fields and the message's `field` address, compared in the capture's notation.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's encoding, its admission or its explanation and nowhere else, is killed by a gate-1 answer. A kill is any answer other than the expected one, a witness violating what the table forces, a refusal, `replayRejected` and a failed run included. The interpreter's own seams are gate 3's.
   - Admission: a keyed read over a temporal key still refused: killed by `KRDateU`, `KRTimeU`, `KRDateTimeU`, `KRRangeU`, `KRFragU` and `KRDateFmtS`; over a Boolean, Confirm, leading-zero Number or custom key: killed by `KRBoolU`, `KRConfirmU`, `KRLzU` and `KRCustomU` respectively.
   - Encoding: a temporal key selecting by the instant it names rather than its stored text: killed by `KRDateFmtS`, which then answers `solverReportedUnsatWithinBounds`.
   - Encoding: a temporal, Boolean, Confirm or custom key never selecting its row: killed by the contradiction control of its kind, which then accepts a document.
   - Encoding: a leading-zero Number key selecting by text: killed by `KRLzU`, which then accepts a row keyed with leading zeros.
   - Encoding: a Confirm key `false` read as a sound key: killed by `KRConfirmU`, which then accepts a document whose replay rejects it, or answers a witness keyed `false`.
   - Explanation's constraint classification: the index declaration classified as removable: killed by the nine contradiction controls' explanations, each of which lists it as fixed by admission.

   No gate-1 answer separates these generator seams, and gate 2 catches a generator mutant here only if it changes a witness:
   - every model the contract's `measured` leaves assumed, such as a Number `F`, `FieldNotFilled`, a fixed nomination, other formats, an unregistered custom key and a key whose other spelling no control forces;
   - measured seams no control separates: a Boolean `"false"` key; a field key of the index's type, which no control lets select, so a mutant refusing it or never letting it select passes, and only gate 3's interpreter rows read it; and a stored key its validator rejects being selected, which draws its own finding wherever it stands;
   - the refusals of keyed reads outside the contract's `shape`, of a key of another type, of a keyed read in a computation, of Q3 over a keyed read, the partial refusal a new model now draws and a later refusal now answering one: the handback names each admission test with a refused and an admitted input;
   - Q1's reading of a new model, and field and entity fillability over one, which no gate here answers.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs this request's gates 1 to 4 end to end, publishing from the pinned contract archive as a12-dmkits has since `acac5d679`. The earlier requests' gates may be shown by receipts at the same revision, as the FC9 to FC11 reviews accepted. At that revision the original test data generator request's gates 1 to 4 still pass, as do the gates of Q2-P9, Q2-P10, Q2-P11, FC1 to FC11, FC2b, FC3b, FC3c `keyed`, `placements`, `spellings`, `second`, `joins` (both requests), `root`, `depth` and `kinds`, FC3c `pointers` if landed, Q3 and every FC1b request landed by then.

From those gates, every gate row, mutant and admission test whose model or refused input `test-data-v23` admits, or answers with a refusal later in the order than `indexRoles`, is excepted and answers as this request states, an excepted admission test taking a refused input outside the profile. These include every earlier admission test whose refused input is a keyed read of a nomination of a kind this profile names, such as FC3c `kinds`' keyed read, in the contract's `shape`.

The handback reports:
- per control, each answer and its explanation, with its constraints fixed by admission, or its witness;
- the mutation kill table;
- per admission test of `profile`, `shape`, `keys` and `refused`, an input it admits and one it refuses;
- the inputs an interpreter correction changed from their `test-data-v22` answer;
- per SPEC entry of `spec-delta`, the interpreter's agreement or correction;
- a public API change, as an observation;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

Keyed reads of these kinds outside the contract's `shape`, such as a value comparison or a group presence (FC3c `kinds`' later requests) or an aggregate, list, filter or category operand; a field key of another declared type, a Date field declaring `dd.MM.yyyy` over a Date index declaring `yyyy-MM-dd`, and the converse, excepted; a keyed read in a computation and Q3 over one (FC1b `index`'s `keyed`); keyed reads below a key's frame or beside nested repetition (FC4b); a partial call (FC10b); FC3c's `pointers`; the retained corpus's closure (FC12) and certified UNSAT.
