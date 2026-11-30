# FC10b partial keyed reads in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the `keyed` request of item FC10b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, lets Q2's operations answer a partial call over a model holding an index nomination and keyed reads, under a new profile `test-data-v35` defined by [FC10b partial keyed reads](../MODEL-ANALYSIS-CONTRACT.md#fc10b-keyed): one String index without an `sValue`, written by its name, on a repeatable group directly below a non-repeatable root, its generated checks, and keyed reads of that group's direct fields and of the group itself in root rules, keyed by a String literal or a root String field. A remaining index refusal's detail names the nominated field as spec/01 resolves it. Every other construct FC10 and FC10b `extents` refuse keeps `partialOutsideFragment`, as the contract's `refused` lists.

The work builds on the newest profile the requests before it land, at least [FC10b `extents`](FC10B-EXTENTS-UPSTREAM-PROPOSAL.md)' `test-data-v34`, whose group count one control uses; should another request take this number first, it takes the next free number, as the `Profile and bytes` paragraph states. Everything those requests leave unchanged stays unchanged in meaning here, the relevant-set spelling, the encoder's rows and samples, the solver protocol, model check, value domains, acceptance relations, the world and the interpreter replay among them.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| What is admitted, what stays refused, the index detail, wire and constraints | [FC10b partial keyed reads](../MODEL-ANALYSIS-CONTRACT.md#fc10b-keyed) | gate 1 and the handback's admission tests |
| A keyed selection under a partial call | [spec/10 §5.5](../../spec/10-validation-and-polarity.md#55-a-selection-that-resolves-to-no-row) | [`PartialKeyedControlLocks`](../../A12Kernel/Reference/Dm/PartialKeyedControlLocks.lean) |
| The generated index checks under a partial call | [spec/10 §5.2](../../spec/10-validation-and-polarity.md#52-which-rules-run-and-where), [spec/03 §B.4](../../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique) | the same |
| Separating controls | the [keyed forcing](../sources/fc10b-partial-probes.md#src-fc10b-keyed-forcing) and [index forcing](../sources/fc10b-partial-probes.md#src-fc10b-index-forcing) checkpoints, beside the keyed, touched-row, keyed-remaining and keyed-group checkpoints | the same |

In short, the pointers deciding where this is shorter:
- A key is looked up among covered index cells only; a key read from a field needs that field covered.
- A match is decided where the selected row's key and target are covered, a concrete pattern included; the key column alone decides nothing but `GroupFilled` of the keyed group.
- A selection matching no row is decided only under wildcards of the index column and the target, or the group; naming every row concretely leaves it UNKNOWN.
- The generated `mandatoryField` fires at a covered empty key and `uniqueIndex` only with both duplicates covered.
- Measured: only the six captures' shapes, as the contract's `measured` states; every other admitted call is assumed alike, **unverified**.

## Responsibilities

- **a12-dmkits** encodes the index's generated checks and each admitted keyed read over the call's set under spec/10 §5.5; how it represents them is its choice. Where its interpreter's account differs from the captures, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Admission.** `partialOutsideFragment` stays for every model and rule the contract's `refused` keeps, with its current detail but for the contract's `index detail`; no token is added. A call is newly admitted exactly when its model's index and keyed reads are those the contract's `admitted` lists and the rest is in FC10's `fragment` and FC10b `extents`' `operands`.
- **Profile and bytes.** `test-data-v35` replaces `test-data-v34`, which retires, and `test-data-v35-with-smt2` replaces `test-data-v34-with-smt2`. Should another request take this number first, this request takes the next free number as the contract's `numbering` states: every `test-data-v34` in this file, the comparison base in `unchanged` included, then reads the profile this one builds on, and every `test-data-v35` the next free number.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v35`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - every partial call over a newly admitted model, which `test-data-v34` refuses under `partialOutsideFragment`, now answered, or answered by the first refusal later in the order;
    - the `field` detail of an index refusal over a path-spelled nomination, as the contract's `index detail` states.

    Q3's results, and Q1's other than those the last two bullets change, change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Q2-P11's own contract-revision field keeps its pin, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v34` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: none; the semantics are spec/10's, spec/03's and spec/01's as the contract cites them, and the captures add no ledger entry.
- **This repository** owns the semantics in `spec/` and the contract, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

Relevant sets are written in `--relevant`'s spelling, as [FC10](../MODEL-ANALYSIS-CONTRACT.md#fc10-partial-validation)'s gates write them. The table abbreviates them, each also holding `/P/V`:

| Name | Set beside `/P/V` |
|---|---|
| `v` | nothing more |
| `k`, `kq` | `/P/Rows[0]/K`; `/P/Rows[0]/K`, `/P/Rows[0]/Qty` |
| `kqQ` | `/P/Q`, `/P/Rows[0]/K`, `/P/Rows[0]/Qty` |
| `group`, `rg` | `/P/Rows[0]`; `/P/Rows[1]`, `/P/Rows[2]` |
| `row1` | `/P/Rows[1]/K`, `/P/Rows[1]/Qty` |
| `rows` | `/P/Rows[1]/K`, `/P/Rows[2]/K`, `/P/Rows[1]/Qty`, `/P/Rows[2]/Qty` |

1. **Controls.** For the models of the [keyed forcing capture](../../evidence/kernel-31.3.1/captures/fc10b-keyed-forcing-2026-11-30) and the [index forcing capture](../../evidence/kernel-31.3.1/captures/fc10b-index-forcing-2026-11-30), at the clock `2026-11-14T23:30:00.700Z`, `model generate-test-data` under both acceptance relations with each listed set, with `--max-rows` at its default, and for `GUniq` also `model detect-contradictions`. A witness is any accepted document; the table names what a witness must hold where it is forced, and every witness holds `V`.

   | Model | `verifiedSat` | `solverReportedUnsatWithinBounds` |
   |---|---|---|
   | `GLit`, `GMiss` | `v`, `k`; `row1`, its witness's first row, if any, not keyed `A`; `rows`, its witness holding no row keyed `A` | `kq`, `group` |
   | `GField` | `kq` | `kqQ` |
   | `GGroup` | `v`; `k`, its witness holding no row keyed `A`; `row1`, its witness's first row, if any, not keyed `A` | `kq`, `group` |
   | `GUniq` | none | `group`, `rg` |

   The keyed forcing models hold `ReqV`, which asks `V` filled, and one rule `FieldFilled(V) And` a condition true wherever its keyed selection is decided, so a set deciding the selection leaves no accepted document. `GUniq` holds `ReqV`, `Two`, which asks two `Rows` rows, and `KB`, which asks each filled key to be `B`, so two `B` keys draw `uniqueIndex` and an empty key `mandatoryField`. Each answer follows from the capture's rows: every listed document is accepted under each `verifiedSat` set, those its witness constraint allows where one is named, and rejected under each `solverReportedUnsatWithinBounds` set.

   Under `group`, `GUniq`'s `model detect-contradictions` returns a verified explanation whose members are the rules `/P/ReqV`, `/P/Two` and `/P/Rows/KB` and the index declaration of `/P/Rows`. Each single removal accepts a document, as the capture's removal models measure under `group` and `rg`: `GUniq-noReqV` accepts `noVb`, `GUniq-noTwo` `none` and `b`, `GUniq-noKB` `bc` and `ab`, and `GUniq-noIndex` `bb`, `empty2` and `eb`; so each member is necessary, and each removal model answers `verifiedSat` under `model generate-test-data` under both relations, at the same clock and `--max-rows`. `K` declares no length bound and `Qty` no value bound. The explanation's irreducibility is verified on the generator's own reduced models, and every removal passes the model check, as the capture's `model-check.json` records.
2. **Witness agreement.** Every witness gate 1 returns, the removal models' included, under either relation, is accepted by the model it answers under the interpreter's `validatePart` with its set and, through the existing `:adapter:kernelProbe` route observing `validatePart` with the set's request spelling, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Interpreter agreement.** Read the six captures' rows from this repository at the pinned revision: the [keyed](../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-2026-11-25) capture's 135, the [touched-row](../../evidence/kernel-31.3.1/captures/fc10b-partial-touched-rows-2026-11-25) capture's 13, the [keyed-remaining](../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-remaining-2026-11-27) capture's 94, the [keyed-group](../../evidence/kernel-31.3.1/captures/fc10b-partial-keyed-groups-2026-11-27) capture's 50, and the two forcing captures' 137 and 90. On each row, under the request's declared registry, the interpreter's full messages and its partial messages under the row's set equal the Kernel's in codes and multiplicity; a row whose model the 31.3.1 model check refuses, as its capture's `model-check.json` records, is compared by that refusal.
4. **Seeded mutations** (this request's gate 4, distinct from Q2's fail-closed fixtures). One mutant at each named seam, planted in the generator's admission, encoding or explanation and nowhere else, is killed by a gate-1 answer. A kill is any answer other than the expected one, a witness violating what the table forces, a refusal, `replayRejected` and a failed run included. The interpreter's own seams are gate 3's.
   - Admission: a newly admitted call still refused: killed by every row.
   - Encoding: a key read from an uncovered field taken as its value: killed by `GField` under `kq`, then `solverReportedUnsatWithinBounds`.
   - Encoding: a selection matching no row decided by every row named concretely: killed by `GLit` and `GMiss` under `rows`.
   - Encoding: a field selection decided from the key column alone, the target's coverage ignored: killed by `GLit` and `GMiss` under `k`.
   - Encoding: the generated `uniqueIndex` left out of the partial call: killed by `GUniq` under `group`, then `verifiedSat` with two `B` keys.
   - Encoding: the generated `mandatoryField` left out of the partial call: killed by `GUniq` under `group`, then `verifiedSat` with an empty key.
   - Explanation's constraint classification: the index declaration classified as fixed: killed by `GUniq`'s explanation, which then lists the index under `fixedByAdmission` and not among its members.

   No gate-1 answer need separate these, and gate 2 catches a mutant here only if it changes a witness; the handback names an encoding or admission test of each, with a refused and an admitted input where it is admission:
   - a key looked up among uncovered index cells, and a generated check fired at an uncovered key, each judged by gate 3's keyed-remaining and touched-row rows;
   - `GroupFilled` of the keyed group requiring its fields' coverage beside the key column;
   - another capacity or target kind, and several keyed reads in one rule;
   - every shape the contract's `refused` keeps, each with its detail, the `index detail` among them, and a later refusal now answering one.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs gates 1 to 4. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, FC10's and FC10b `extents`' among them, each re-pinned only where this request's `changed` reaches it, or as the checkpoint cadence the programme rules for this request's group allows. A gate or test expecting `partialOutsideFragment` for a newly admitted call moves to a shape the contract's `refused` keeps, and the handback lists each. It reports:
- per gate 1 row: its answer and its witness or explanation;
- the mutation kill table, and the tests gate 4 names;
- each input whose answer an interpreter correction changes, with its correction, as `unchanged` requires;
- a public API change as an observation;
- any semantic disagreement as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

Everything the contract's `refused` keeps: an index of another kind, with an `sValue`, path-spelled or placed otherwise, keyed reads in a repeatable group's rules, selected lists, keyed counts and aggregates, keyed reads in filters, semantic-index reads, and the other FC10b units (parallel rules, computations, root-target rules, parent-relative requiredness, `CurrentRepetition`, `CustomCondition` and custom field types under a partial call); nested repetition under a partial call; certified UNSAT.
