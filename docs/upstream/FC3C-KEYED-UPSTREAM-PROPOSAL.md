# FC3c keyed: keyed reads in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the `keyed` request of item FC3c of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Sent as `a12-kernel-lean-agent-20261119T223730Z-fc3c-keyed` at `9eb233a93d2bff0be1c9cf52e27da466fdefc1a0`. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted. The wording fixes after the third, blocker-free dry run, to the pointer's admitted indexes and its equal members, the handback's pointer sample, the `NK` goal model and the `NK` kill reason, are unreviewed until the handback.

## Request

The owner, as a12-dmkits' owner, admits into Q1's and Q2's operations a model whose validation rule holds a keyed read, which `test-data-v13` refuses under the feature `indexRoles`. It does so under a new profile `test-data-v14`, defined by [FC3c keyed reads](../MODEL-ANALYSIS-CONTRACT.md#fc3c-keyed-reads): `test-data-v13` with that refusal lifted for exactly the keyed-read positions, keys and rule placements the contract's `reads` lists, every other keyed read keeping it. Every other `indexRoles` refusal stays, and Q3 keeps refusing every keyed read.

The work builds on FC3b's request, `test-data-v13`; it starts from the revision that lands FC3b's handback or a later one.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| What a key selects, how a no-match reads, and which levels a keyed read iterates | [spec/08 §4](../../spec/08-paths-and-references.md#4-rows-are-addressed-by-semantic-key-never-by-position-), [spec/07 §1.1](../../spec/07-repetition-and-iteration.md#11-iteration-scope) and [§1.3](../../spec/07-repetition-and-iteration.md#13-evaluation-domains), ledger entry [`SPEC-2026-11-19-03`](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-19-03) | [`IndexSampleControlLocks`](../../A12Kernel/Reference/Dm/IndexSampleControlLocks.lean) |
| What is admitted and what stays refused, and how a message pointer at a keyed no-match is written | [FC3c keyed reads](../MODEL-ANALYSIS-CONTRACT.md#fc3c-keyed-reads) | gate 1 |
| Answer controls | the [keyed forcing](../sources/fc3c-index-key-probes.md#src-fc3c-keyed-force) checkpoint's `KForce`, `KForceRep` and `KForceG`, the [separator](../sources/fc3c-index-key-probes.md#src-fc3c-keyed-separators) checkpoint's `KSep`, `KSepN`, `KSepG` and `KRF`, and the [key](../sources/kernel-31-calibration-probes.md#src-fc3-index-keys) checkpoint's `NK`, with goal models captured for the forcing and separator controls but `KRF`, and for `NK` | [`IndexSampleControlLocks`](../../A12Kernel/Reference/Dm/IndexSampleControlLocks.lean), locking the captured rows the answers derive from |
| Model check | the [key](../sources/kernel-31-calibration-probes.md#src-fc3-index-keys) checkpoint's `model-check.json` for `NK` and its goal model, and each FC3c capture's | the Kernel's `dmtool model check`, recorded |
| Refusal control | the [non-repeatable keyed](../sources/fc3c-index-key-probes.md#src-fc3c-keyed-nonrep) checkpoint's `KR1`, which passes the model check | its rows are captured, not locked; [`IndexSampleControlLocks`](../../A12Kernel/Reference/Dm/IndexSampleControlLocks.lean) locks only Lean's own refusal of it, and no Lean lock decides a profile refusal |
| Evaluation rows | the [key](../sources/kernel-31-calibration-probes.md#src-fc3-index-keys), [non-repeatable keyed](../sources/fc3c-index-key-probes.md#src-fc3c-keyed-nonrep), [keyed forcing](../sources/fc3c-index-key-probes.md#src-fc3c-keyed-force), [keyed locus](../sources/fc3c-index-key-probes.md#src-fc3c-keyed-loci) and [separator](../sources/fc3c-index-key-probes.md#src-fc3c-keyed-separators) checkpoints | [`IndexSampleControlLocks`](../../A12Kernel/Reference/Dm/IndexSampleControlLocks.lean) |

In short:
- A keyed read is admitted in a closed list of positions: a Number value read compared by `==` or `!=`, a Number field's presence, and a group's presence, over a nomination directly below a non-repeatable root. A key selects the instance whose stored key equals it, a Number key by value.
- No match, an empty field key, and an absent or present-empty fixed instance read as a clean no-match: an empty value, the field not filled and the group not filled, never UNKNOWN.
- A keyed read adds no iteration level: a field key in a repeatable group iterates that group, and a rule whose only repeatable references are keyed runs once, wherever it is declared.
- A message at a keyed no-match keeps `-5` at the unresolved level in its pointers, which keep their two members; the key the interpreter carries on a possibly-causing member is not written.

The pointers decide where this summary is shorter.

## Responsibilities

- **a12-dmkits** reads these models as the pointers state, in the generator's encoding and in its interpreter. Where its interpreter's account differs from `SPEC-2026-11-19-03` or the captures, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Profile and bytes.** `test-data-v14` replaces `test-data-v13`, which retires, and `test-data-v14-with-smt2` replaces `test-data-v13-with-smt2`.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v14`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - every Q1 and Q2 result for a model whose `indexRoles` refusal came only from keyed reads in admitted positions, now an answer or a refusal later in the order; a model holding any other keyed read keeps its refusal;
    - a message pointer in a `verifiedSat` or `replayRejected` result, which may carry `-5`, as the contract's `pointers` states;
    - the `pointer` definition of `test-data-search-result.schema.json`, which admits an integer of at least 0 or exactly `-5`, and so the `test-data-result`, `rule-reachability-result` and `contradiction-detection-result` schemas that reference it, as they do at a12-dmkits `35bcbe2cd64a2620b878ac19926661b99fa414f4`; `computation-analysis-result` references that file's identity, clock and group definitions only, so Q3's schema and bytes stay as stated below.

    Q3's results change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Q2-P11's own contract-revision field keeps its pin, as FC11 left it, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v13` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: `SPEC-2026-11-19-03` is this request's semantic basis for keyed reads. Gate 3 requires the interpreter's agreement on the evaluation rows; the handback states whether the interpreter agreed or was corrected.
- **This repository** owns the semantics in `spec/` and the contract in FC3c, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** Run these models at their requests' clock, `2026-11-14T23:30:00.700Z`, through the operations of the table under both acceptance relations. A witness is any accepted document; the table names what a witness must hold where it is forced.

   | Model | `model generate-test-data` | `model detect-contradictions --field` |
   |---|---|---|
   | [`KForce`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/KForce.json) | `verifiedSat`: `Z` empty | `/P/Z`: `solverReportedUnsatWithinBounds`, explained by `KSel` and `KZ` together, the index declaration fixed |
   | [`KForceRep`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/KForceRep.json) | `verifiedSat`: `Z` empty | `/P/Z`: `solverReportedUnsatWithinBounds`, explained by `KSel` and `KZ` together, the index declaration fixed |
   | [`KForceG`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/KForceG.json) | `verifiedSat`: `Z` empty, `N` keyed `a` | `/P/Z`: `solverReportedUnsatWithinBounds`, explained by `KSel` and `KZ` together, the index declaration fixed |
   | [`KSep`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-separators-2026-11-19/KSep.json) | `verifiedSat` | `/P/Z`: `verifiedSat`: `Q` equal to the key of an `R` row holding `V` 7, and no row keyed `a` holding `V` 7 |
   | [`KSepN`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-separators-2026-11-19/KSepN.json) | `verifiedSat` | `/P/Z`: `verifiedSat`: `N` keyed `Q`'s value, other than `a`, holding `V` 7 |
   | [`KSepG`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-separators-2026-11-19/KSepG.json) | `verifiedSat` | `/P/Z`: `verifiedSat`: `N` keyed other than `a` |
   | [`KRF`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-separators-2026-11-19/KRF.json) | `verifiedSat` | `/P/Z`: `verifiedSat`: a row keyed `b` and none keyed `a` |
   | [`NK`](../../evidence/kernel-31.3.1/captures/fc3-index-keys-2026-11-14/NK.json) | `verifiedSat`: `Z` empty | `/P/R/V`: `verifiedSat`: `Z` empty, a row keyed `5` holding `V` 7 |
   | [`KR1`](../../evidence/kernel-31.3.1/captures/fc3c-keyed-nonrep-2026-11-19/KR1.json) | refused, `indexRoles` | not asked |

   In the forcing models `KSel` rejects a document unless the group keyed `a` holds `V` 7 or, in `KForceG`, exists, a root holding nothing excepted in the value forms, and `KZ` rejects a filled `Z` beside that selection, so no accepted document fills `Z`. The goal models `KForceGoal`, `KForceRepGoal` and `KForceGGoal` add field fillability's goal rule `GZ`, `FieldNotFilled(Z)`, declared in the root as [field fillability](../MODEL-ANALYSIS-CONTRACT.md#q2-field-fillability) states. Each single removal of `KSel` and `KZ` admits a document filling `Z`, as the capture measures on the `GoalNoSel` and `GoalNoZ` models, so each member is necessary.

   The index declaration is fixed, since the model check refuses its removal with `MVK_NO_INDEX_FIELD`, as `model-check.json` records for the `GoalNoIdx` models. In the separator models `KA` and `KB` admit a filled `Z` only beside a group keyed other than `a`, so a read blind to its key would make `Z` unfillable. In `NK` each of the rules `K5`, `K05`, `K500` and `K50` reads `[/P/R/V For k] != 7 Or FieldFilled(Z)` with its own spelling of `5`, so only a row keyed `5` by value holding `V` 7 fills `V`. `KR1` reads `GroupFilled(/P/R For "a")` reporting on `R`.
2. **Witness agreement.** Every witness a gate-1 result carries, under either relation, is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `validateFull`, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Evaluation.** Read these 224 rows from this repository at the pinned revision, each request at its own clock: `KIn`, `LC`, `LK` and `NK` of the [key capture](../../evidence/kernel-31.3.1/captures/fc3-index-keys-2026-11-14/), `NKey` and `NKeyG` of the [non-repeatable keyed capture](../../evidence/kernel-31.3.1/captures/fc3c-keyed-nonrep-2026-11-19/), and every request of the [keyed forcing](../../evidence/kernel-31.3.1/captures/fc3c-keyed-force-2026-11-19/), [keyed locus](../../evidence/kernel-31.3.1/captures/fc3c-keyed-loci-2026-11-19/) and [separator](../../evidence/kernel-31.3.1/captures/fc3c-keyed-separators-2026-11-19/) captures. On each row the interpreter's messages equal the Kernel's in code, multiplicity and referenced fields.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's encoding or its admission and nowhere else, is killed by a gate-1 answer. A kill is any answer other than the expected one, a witness violating what the table forces, a refusal and `replayRejected` included. The interpreter's own seams are gate 3's.
   - Keyed reads still refused: killed by every answer control.
   - A no-match read as UNKNOWN in the encoding, so that its comparison does not fire: killed by `KForce`'s and `KForceRep`'s `--field`, which no longer answer `solverReportedUnsatWithinBounds`, a witness filling `Z` beside no selection replaying rejected.
   - A value read blind to its key, selecting the first or the only instance: killed by `KSep`'s and `KSepN`'s `--field`, which turn `solverReportedUnsatWithinBounds`.
   - A group presence blind to its key: killed by `KSepG`'s and `KRF`'s `--field`.
   - A field key left unread, read as empty: killed by `KSep`'s and `KSepN`'s `--field`.
   - The index declaration classified as removable, planted in the explanation's constraint classification, or `KSel` or `KZ` missing from the explanation: killed by the forcing models' explanations, which state the index fixed.
   - A Number key matched by its text rather than its value: killed by `NK`'s `--field`, which answers `solverReportedUnsatWithinBounds`: no stored key of a Number index refusing leading zeros reads `05`, so `K05` fires on every document filling `V`.
   - Every keyed group presence admitted on a group target: killed by `KR1`.

   No gate-1 answer separates these generator seams; gate 3 checks only the interpreter on the evaluation rows, and gate 2 catches a generator mutant here only if it changes a witness:
   - A keyed level counted in a reading rule's declared product: `KL3`'s rows.
   - A rule in a fixed group gated otherwise than a root rule: `KM`'s and `KNIn`'s rows.
   - An Enumeration key matched otherwise than by its stored value: `KEnum`'s rows.
   - A pointer at a keyed no-match written otherwise than `pointers` states, its `-5` dropped or the interpreter's key written: no gate-1 witness carries a message, so the handback shows one serialized message at a keyed no-match.
   - A keyed read in a position `reads` does not list admitted, or a listed one refused: no gate-1 model holds such a shape but `KR1`, and the handback names each admission test with a refused and an admitted input.
   - Q1's reading of a keyed read, which no gate here answers.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs this request's gates 1 to 4 end to end, publishing from the pinned contract archive as a12-dmkits has since `acac5d679`. The earlier requests' gates may be shown by receipts at the same revision, as the FC9 to FC11 reviews accepted. At that revision the original test data generator request's gates 1 to 4 still pass, as do the gates of Q2-P9, Q2-P10, Q2-P11, FC1 to FC11, FC2b, FC3b, Q3 and every FC1b request landed by then. It reports:
- per control, each answer and its witness or explanation;
- the mutation kill table;
- per admission test of `reads`, an input it admits and one it refuses, the admitted inputs including a rule in a repeatable group other than `G` whose keyed reads take literal keys, which no capture measures and spec/07 §1.1 decides, with its witness replayed as gate 2 replays;
- one serialized message at a keyed no-match whose `groupsOfPossiblyCausingEntities` holds a member on which the interpreter carries a key, shown beside the interpreter's pointer, so that its `-5` is written and its key is not;
- the inputs an interpreter correction changed from their `test-data-v13` answer;
- per SPEC entry of `spec-delta`, the interpreter's agreement or correction;
- a public API change, as an observation;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

Writing the interpreter's `semanticIndexValueForUnknownIndexGroup` (FC3c `pointers`), Q3's and a computation's keyed reads, the other `refused` shapes, a keyed read under a partial call (FC10b), FC3c's `placements` and `kinds`, a gated Q1 answer on an admitted model, the retained corpus's closure (FC12) and certified UNSAT.
