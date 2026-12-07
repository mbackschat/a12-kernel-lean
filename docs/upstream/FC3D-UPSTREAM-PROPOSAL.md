# FC3d untypeable index defaults in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, item FC3d of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Undry-run: its dry run follows the [FC8b request](FC8B-PATTERNS-UPSTREAM-PROPOSAL.md)'s, whose profile it builds on. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, admits into Q1's and Q2's operations an Enumeration index whose `sValue` no document can type only because of its surrounding whitespace, a declared value padded with spaces or a tab or a lone space, and reads its staged default as the Kernel does. It does so under a new profile `test-data-v43`, defined by [FC3d untypeable index defaults](../MODEL-ANALYSIS-CONTRACT.md#fc3d-untypeable-defaults): `test-data-v42` with the `indexRoles` refusal lifted for exactly a model that `test-data-v43`'s `profile` admits and its `refused` does not refuse. Q3 keeps refusing every non-empty `sValue`.

The work builds on the newest profile the requests before it land, at least FC8b's `test-data-v42`; should another request take this number first, it takes the next free number, as the `Profile and bytes` paragraph states.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| How a staged untypeable default reads, and the `sValue`'s static classes | [spec/03 §B.4](../../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique), [spec/04](../../spec/04-numbers-and-decimals.md) and [spec/01](../../spec/01-data-model.md#enumeration-declarations), changed by [SPEC-2026-12-04-02](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-12-04-02) | [`IndexDefaultReaderLocks`](../../A12Kernel/Reference/Dm/IndexDefaultReaderLocks.lean) |
| What is admitted and what stays refused | [FC3d untypeable index defaults](../MODEL-ANALYSIS-CONTRACT.md#fc3d-untypeable-defaults), building on [FC3b](../MODEL-ANALYSIS-CONTRACT.md#fc3b-index-defaults) | gate 1 |
| Contradiction and answer controls | `FPadU` and `FNumU` of the [untypeable-default checkpoint](../sources/fc3b-index-default-probes.md#src-fc3d-untypeable-default), `IPad` and `IPadRep` of the [index-default checkpoint](../sources/fc3c-index-key-probes.md#src-fc3-index-default) | `IndexDefaultReaderLocks` and [`IndexSampleControlLocks`](../../A12Kernel/Reference/Dm/IndexSampleControlLocks.lean) |
| Evaluation rows | the requests gate 3 names | as above |

In short, the contract deciding where this is shorter:
- Admitted: an `sValue` holding no CR or LF whose Java `String.trim` is a declared value or empty, wherever FC3b admits a typeable default.
- The staged default is the text as written. It reads filled, equal to no declared value, and a computation copies it unchanged. Reaching `FieldValueAsNumber` over it raises, so a validation rule comparing it fires with no references whatever the comparison, `== 1` and `== 2` alike, as the [conversion checkpoint](../sources/fc3b-index-default-probes.md#src-fc3d-number-conversion) measures.
- Measured: five padded or blank texts and four padded numbers, in a fixed group below the root and a two-slot repeatable group. Every other reader and placement is assumed alike, **unverified**. An `sValue` holding a line break, FC3b's other refused shapes and Q3 stay refused.

## Responsibilities

- **a12-dmkits** reads these models as the pointers state, in the generator's encoding and in its interpreter. Where its interpreter's account differs from spec/03 §B.4, spec/04 and spec/01's S-value law or the rows gate 3 names, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Profile and bytes.** `test-data-v43` replaces `test-data-v42`, which retires, and `test-data-v43-with-smt2` replaces `test-data-v42-with-smt2`. Should another request take this number first, this request takes the next free number as the contract's `numbering` states: every `test-data-v42` in this file, the comparison base in `unchanged` included, then reads the profile this one builds on, and every `test-data-v43` the next free number.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v43`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - every Q1 and Q2 result that `test-data-v42` answers with `indexRoles` for a model that `test-data-v43`'s `profile` admits and its `refused` does not refuse, now an answer or the first refusal later in the order than `indexRoles`; a model a refusal earlier in the order answers keeps it.

    Q3's results change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Q2-P11's own contract-revision field keeps its pin, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v42` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: [SPEC-2026-12-04-02](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-12-04-02): spec/03 §B.4 and spec/04 now state how an untypeable default reads, and spec/01 its line-break class, which the capture measures. Gate 3 requires the interpreter's agreement on the evaluation rows and the static gate's on the capture's model-check classes; the handback states whether each agreed or was corrected, and the entry's disposition follows it.
- **This repository** owns the semantics in `spec/` and the contract in FC3d, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** Run these models at the clock `2026-11-14T23:30:00.700Z`, through `model generate-test-data` and `model detect-contradictions` under both acceptance relations.

   | Model | Answer under both operations |
   |---|---|
   | `FPadU` | `solverReportedUnsatWithinBounds`, explained by `NotA`, `NotB`, `NotOther`, `VFill` and the index declaration |
   | `FNumU` | `solverReportedUnsatWithinBounds`, explained by `NotTwo`, `IsOne`, `VFill` and the index declaration |
   | `IPad`, `IPadRep` | `verifiedSat`, every witness leaving the key to its default |

   `FPadU` and `FNumU` are in the [untypeable-default capture](../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/), `IPad` and `IPadRep` in the [index-default capture](../../evidence/kernel-31.3.1/captures/fc3-index-default-2026-11-14/). In `FPadU` a non-repeatable `N` nominates an index `K` of `A` and `B` defaulting to ` A`, beside a required `V` (`VFill`); `NotA` and `NotB` reject either typed value and `NotOther` a filled key that is neither, which only the staged default is. `FNumU`'s index of `1` and `2` defaults to ` 1`; `NotTwo` rejects a typed `2` and `IsOne`, `FieldValueAsNumber(K) == 1`, both a typed `1` and the staged default, so `NotOne` is no member.

   Each single removal of a member, the index declaration's included, accepts a document, as the capture's `-without-` models measure, and passes the model check. `IPad` and `IPadRep` reject an explicit `A` or `B` and accept a key left to its default beside a filled `V`, in one instance and in a repeatable group of two slots; `IPad` rejects a document without `V`, and `IPadRep` two rows, neither of which the default fills.
2. **Witness agreement.** Every witness a gate-1 result carries, the explanations' included, under either relation, is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `validateFull`, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Evaluation.** Read these 125 rows from this repository at the pinned revision, each at its own clock: every request of the [untypeable-default capture](../../evidence/kernel-31.3.1/captures/fc3d-untypeable-default-2026-12-04/), 114 rows, and the requests over `IPad` and `IPadRep` of the [index-default capture](../../evidence/kernel-31.3.1/captures/fc3-index-default-2026-11-14/), 11. On each row the interpreter's messages and, where the request observes `compute`, computed outcomes equal the Kernel's, messages in code, multiplicity, referenced fields and the message's `field` address, compared in the capture's notation. The static gate gives each of the untypeable-default capture's 33 models its `model-check.json` class, a codeless diagnostic as `null`.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's encoding or its admission and nowhere else, is killed by a gate-1 answer. A kill is any answer other than the expected one, a refusal, `replayRejected` and a failed run included. The interpreter's own seams are gate 3's.
   - Admission: an untypeable default still refused: killed by the four controls.
   - Encoding: the staged default read as the declared value it trims to: killed by `IPad` and `IPadRep`, the default then meeting `NotA`, and by `FPadU`, whose explanation then drops `NotOther`.
   - Encoding: the default not staged, the key read empty: killed by `IPad` and `IPadRep`, the empty key then meeting `KEmpty` or the mandatory check, and by `FPadU`, which then accepts the empty key or, where the mandatory check rejects it, explains without `NotOther`.
   - Encoding: `FieldValueAsNumber` reading the default as no number or as 0: killed by `FNumU`, the default then escaping `IsOne`.
   - Encoding: `FieldValueAsNumber` trimming the default and reading 1: killed by the conversion checkpoint's `== 2` rule, which then stays silent.

   No gate-1 answer separates these generator seams, and gate 2 catches a generator mutant here only if it changes a witness:
   - a computation's copy of the default, which no control reads; gate 3's reader rows separate it for the interpreter;
   - the line-break class of a trimmed `sValue`, a static seam gate 3's classes separate;
   - every model the contract's `measured` leaves assumed;
   - the refusals `refused` keeps: the handback names each admission test with a refused and an admitted input;
   - Q1's reading of a new model, and field and entity fillability over one, which no gate here answers.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs this request's gates 1 to 4 end to end, publishing from the pinned contract archive. The earlier requests' gates may be shown by receipts at the same revision. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, each re-pinned only where this request's `changed` reaches it, or as the checkpoint cadence the programme rules for this request's group allows.

From those gates, every gate row, mutant and admission test whose model or refused input `test-data-v43` admits, or answers with a refusal later in the order than `indexRoles`, is excepted and answers as this request states, an excepted admission test taking a refused input outside the profile; the handback lists each.

The handback reports:
- per control, each answer and its explanation;
- the mutation kill table;
- per admission test of `profile` and `refused`, an input it admits and one it refuses;
- the inputs an interpreter correction changed from their `test-data-v42` answer;
- the interpreter's agreement or correction on gate 3's rows;
- a public API change, as an observation;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

An `sValue` holding a CR or LF; FC3b's other refused shapes, a category read, `Valid` and `Invalid` over the key, a `CustomCondition` beside it and a key carrying a requiredness among them, which stay FC3d's later requests; Q3 over any non-empty `sValue`; a partial call (FC10); the retained corpus's closure (FC12) and certified UNSAT.
