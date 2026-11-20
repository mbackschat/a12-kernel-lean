# FC3c keyed reads by a coinciding Date key in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the coinciding-key request of item FC3c's `kinds` of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Sent as `a12-kernel-lean-agent-20261120T165242Z-fc3c-keyed-coinciding` at `0a8bbf388e2ff99b3ba21e9864d0790b95a192c1`. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, admits into Q1's and Q2's operations a keyed read that FC3c's keyed-leaf request leaves refused under `indexRoles` by its key: over a Date index declaring `MMdd` or `ddMM`, a Date field key directly in the root declaring the other of these two formats, whose spellings coincide for different days, in every leaf that request admits. It does so under a new profile `test-data-v25`, defined by [FC3c keyed reads by a coinciding Date key](../MODEL-ANALYSIS-CONTRACT.md#fc3c-keyed-coinciding): `test-data-v24` with that refusal lifted for exactly a model that `test-data-v25`'s `profile` admits and its `refused` does not refuse. Q3 keeps refusing every keyed read.

The work builds on FC3c's keyed-leaf request, `test-data-v24`; it starts from the revision that lands that request's handback or a later one.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| How the key selects a row | [spec/08 §4](../../spec/08-paths-and-references.md#key-identity-at-lookup)'s key identity at lookup, ledger entries [`SPEC-2026-11-20-04`](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-20-04) and [`SPEC-2026-11-20-05`](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-20-05) | [`IndexKeyedKindLeafLocks`](../../A12Kernel/Reference/Dm/IndexKeyedKindLeafLocks.lean) |
| What is admitted and what stays refused | [FC3c keyed reads by a coinciding Date key](../MODEL-ANALYSIS-CONTRACT.md#fc3c-keyed-coinciding), building on [FC3c keyed value comparisons and group presences over further key kinds](../MODEL-ANALYSIS-CONTRACT.md#fc3c-keyed-kind-leaves) | gate 1 |
| Contradiction control | `KLCoU` of the [keyed-kind leaf control](../sources/fc3c-index-key-probes.md#src-fc3c-keyed-kind-leaf-controls) checkpoint, with its single-removal models and its check-only index-removal model, which only the model check reads | [`IndexKeyedKindLeafControlLocks`](../../A12Kernel/Reference/Dm/IndexKeyedKindLeafControlLocks.lean) for codes and acceptance; the captured Kernel artifacts for referenced fields and addresses; the index removal's outcome in the capture's `model-check.json` |
| Evaluation rows | the requests gate 3 names | as above |

In short, the contract deciding where this is shorter:
- `test-data-v24`'s `leaf`, `nomination` and `rule` stay; only the keys widen: over a Date index declaring `MMdd` or `ddMM`, a Date field directly in `P` declaring the other.
- The key selects by spec/08 §4's identity, the stored text, whatever day the formats name: over an `MMdd` index the `ddMM` key `0102`, the first of February, selects the row `0102`, the second of January, and the row's own day, spelled `0201` in `ddMM`, selects nothing; over a `ddMM` index the `MMdd` key `0102` selects the row `0102` of another day alike. Both directions are measured.
- Measured: only the captures' models, as the contract's `measured` states: by the coinciding key, `==` of a Number field against a Number literal, `FieldFilled` of a String field, and both group presences, over a repeatable group of three slots below the root. Every other leaf by this key, and every other newly admitted model, is assumed alike, **unverified**. Every other key of another type, a Date field key declaring a clock format over a Time index among them, keeps `indexRoles`.

## Responsibilities

- **a12-dmkits** reads these models as the pointers state, in the generator's encoding and in its interpreter. Where its interpreter's account differs from spec/08 §4's key identity, `SPEC-2026-11-20-05` or the rows gate 3 names, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Profile and bytes.** `test-data-v25` replaces `test-data-v24`, which retires, and `test-data-v25-with-smt2` replaces `test-data-v24-with-smt2`. Should another request take `test-data-v25` first, this request takes the next free number as the contract's `profile` states: every `test-data-v24` in this file and in the contract section, the comparison base in `unchanged` included, then reads the profile this one builds on, and every `test-data-v25` the next free number.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v25`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - every Q1 and Q2 result that `test-data-v24` answers with `indexRoles` for a model that `test-data-v25`'s `profile` admits and its `refused` does not refuse, now an answer or the first refusal later in the order than `indexRoles`; a model a refusal earlier in the order answers keeps it.

    Q3's results change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Q2-P11's own contract-revision field keeps its pin, as FC11 left it, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v24` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: `SPEC-2026-11-20-05` is this request's semantic delta, on spec/08 §4's key identity, whose coinciding-spelling clause `SPEC-2026-11-20-04` states and FC3c's keyed-leaf request carries and reports. Gate 3 requires the interpreter's agreement on the evaluation rows; the handback states, for `SPEC-2026-11-20-05`, whether the interpreter agreed or was corrected.
- **This repository** owns the semantics in `spec/` and the contract in FC3c, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** Run this model at the clock `2026-11-14T23:30:00.700Z` through the operations of the table under both acceptance relations. Its explanation lists the index declaration of `/P/R` as fixed by admission.

   | Model | `model generate-test-data` | `model detect-contradictions` |
   |---|---|---|
   | [`KLCoU`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/KLCoU.json) | `solverReportedUnsatWithinBounds` | `solverReportedUnsatWithinBounds`, explained by `J`, `NeedR`, `PinQ` and `ZOff` |

   `KLCoU`'s index `/P/R/K` is a Date at `MMdd` and its root field `Q` a Date at `ddMM`. Each rule of `P` ends `And FieldNotFilled(Z)` but `ZOff`, `FieldFilled(Z)`, which keeps `Z` empty. `NeedR`, `GroupNotFilled(/P/R For "0102")`, asks the row `0102`, the second of January; `PinQ`, `(FieldNotFilled(Q) Or MonthFromDate(Q) != 2 Or DayFromDate(Q) != 1) And FieldNotFilled(Z)`, asks `Q` filled on the first of February, which `ddMM` spells `0102`; and `J`, `GroupFilled(/P/R For Q)`, then selects that row by its text and fires. Each single removal of a rule accepts a document, as the capture's `-without-` models measure, so each rule is necessary, and every removal passes the model check, while removing the index declaration fails it with `MVK_NO_INDEX_FIELD`, as the capture's `model-check.json` records.
2. **Witness agreement.** Every witness a gate-1 result carries, the explanation's included, under either relation, is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `validateFull`, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Evaluation.** Read these 34 rows from this repository at the pinned revision, each request at its own clock: the requests of `KLCoU` and its four `-without-` models in the [keyed-kind leaf control capture](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaf-controls-2026-11-20/), of `KLCoDate` in the [keyed-kind leaf capture](../../evidence/kernel-31.3.1/captures/fc3c-keyed-kind-leaves-2026-11-20/), and of `KLCoDateRev` in the [converse capture](../../evidence/kernel-31.3.1/captures/fc3c-keyed-coinciding-2026-11-20/). On each row the interpreter's messages equal the Kernel's in code, multiplicity, referenced fields and the message's `field` address, compared in the capture's notation.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's encoding, its admission or its explanation and nowhere else, is killed by a gate-1 answer. A kill is any answer other than the expected one, a witness violating what the table forces, a refusal, `replayRejected` and a failed run included. The interpreter's own seams are gate 3's.
   - Admission: the coinciding field key still refused: killed by `KLCoU`.
   - Encoding: the coinciding field key selecting by the day it names rather than its stored text: killed by `KLCoU`, which then accepts `Q` `0102` beside the row `0102`.
   - Encoding: the coinciding field key never selecting its row: killed by `KLCoU`, which then accepts the same document.
   - Encoding: `NeedR`'s keyed `GroupNotFilled` by a literal key, a `test-data-v24` leaf, never selecting its row: killed by `KLCoU`, since `NeedR` then fires on every document leaving `Z` empty and `NeedR` with `ZOff` alone answers the contradiction, so the expected explanation is no longer one; or never firing: killed by `KLCoU`, which then accepts a document without the row `0102`.
   - Explanation's constraint classification: the index declaration classified as removable: killed by `KLCoU`'s explanation, which lists it as fixed by admission.

   No gate-1 answer separates these generator seams, and gate 2 catches a generator mutant here only if it changes a witness:
   - every model the contract's `measured` leaves assumed, such as `!=`, `FieldNotFilled` or a Number `F`'s presence by this key, a fixed nomination and another nomination placement `test-data-v24` admits;
   - measured seams no control separates: the coinciding key also selecting the row of the day it names, which `KLCoU` never needs, since it forces the text match; `==`, `FieldFilled` and `GroupNotFilled` by the coinciding key, which no control holds; an empty coinciding key read other than as a clean no-match; and the `ddMM` index read by an `MMdd` key, whose encoding only gate 3's `KLCoDateRev` rows read, through the interpreter, and whose admission only the handback's `keys` admission test shows;
   - the refusals of a key of another type, a clock-format Date key over a Time index among them, and of every other shape `test-data-v24` refuses, its coinciding `MMdd` and `ddMM` Date field key excepted, the partial refusal a new model now draws and a later refusal now answering one: the handback names each admission test with a refused and an admitted input;
   - Q1's reading of a new model, and field and entity fillability over one, which no gate here answers.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs this request's gates 1 to 4 end to end, publishing from the pinned contract archive as a12-dmkits has since `acac5d679`. The earlier requests' gates may be shown by receipts at the same revision, as the FC9 to FC11 reviews accepted. At that revision the original test data generator request's gates 1 to 4 still pass, as do the gates of Q2-P9, Q2-P10, Q2-P11, FC1 to FC11, FC2b, FC3b, FC3c `keyed`, `placements`, `spellings`, `second`, `joins` (both requests), `root`, `depth`, `kinds`, keyed kinds and keyed leaves, FC3c `pointers` if landed, Q3 and every FC1b request landed by then.

From those gates, every gate row, mutant and admission test whose model or refused input `test-data-v25` admits, or answers with a refusal later in the order than `indexRoles`, is excepted and answers as this request states, an excepted admission test taking a refused input outside the profile. These include every earlier admission test whose refused input is a keyed read by a Date field key of `MMdd` over `ddMM` or the converse within `test-data-v24`'s `leaf`, `nomination` and `rule`.

The handback reports:
- `KLCoU`'s answers and explanation, with its constraints fixed by admission;
- the mutation kill table;
- per admission test of `profile`, `keys` and `refused`, an input it admits and one it refuses, `keys`' admitted inputs including both directions, an `MMdd` index read by a `ddMM` key and a `ddMM` index read by an `MMdd` key;
- the inputs an interpreter correction changed from their `test-data-v24` answer;
- per SPEC entry of `spec-delta`, the interpreter's agreement or correction;
- a public API change, as an observation;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

Any other key of another declared type, a Date field key declaring a clock format over a Time index and other format pairs among them (FC3c `kinds`' later requests); every other shape `test-data-v24` refuses, its coinciding `MMdd` and `ddMM` Date field key excepted; a keyed read in a computation and Q3 over one (FC1b `index`'s `keyed`); a partial call (FC10b); FC3c's `pointers`; the retained corpus's closure (FC12) and certified UNSAT.
