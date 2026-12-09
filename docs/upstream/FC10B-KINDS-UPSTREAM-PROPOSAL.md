# FC10b partial keyed reads over every key kind and placement in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the `kinds` batch of item FC10b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Its entry profile is `test-data-v68`, batch Q3 M2c-2's exit, and its exit profile is `test-data-v69`. Three implementer dry runs reviewed it; the first two found blockers, which a [generated-check capture](../sources/fc10b-partial-probes.md#src-fc10b-kinds-checks) and wording fixes settled, and the third found none, its wording fixes changing no gate. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, lets Q1's and Q2's operations answer a partial call over a model holding keyed reads in root rules over an index of any key kind and in any of four further placements, under the profile `test-data-v69` that [FC10b partial keyed reads over every key kind and placement](../MODEL-ANALYSIS-CONTRACT.md#fc10b-kinds) defines. FC10b `keyed`'s `test-data-v35` admits these reads over one String index on a repeatable group directly below the root; this batch widens the nomination and states its generated checks per placement, not the reads or the rule placement. At `test-data-v67` each control's partial call refuses under `indexRoles`, and the repeatable root's under `partialOutsideFragment`, while its full call answers ([kinds forcing](../sources/fc10b-partial-probes.md#src-fc10b-kinds-forcing)'s `q2`).

The work builds on the newest profile the requests before it land, at least `test-data-v68`. Everything those requests leave unchanged stays unchanged in meaning here: the relevant-set spelling, the encoder's rows and samples, the solver protocol, model check, value domains, acceptance relations, the world and the interpreter replay among them. The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| What is admitted, in which model, what stays refused and which refusal a newly unblocked call draws | the contract section's `profile`, `admitted` and `refused` | gate 1 and the handback's admission tests |
| A keyed selection under a partial call | [spec/10 §5.5](../../spec/10-validation-and-polarity.md#55-a-selection-that-resolves-to-no-row) | [`PartialKeyedKindLocks`](../../A12Kernel/Reference/Dm/PartialKeyedKindLocks.lean) |
| Key spelling and identity per kind | [FC3c keyed reads over further key kinds](../MODEL-ANALYSIS-CONTRACT.md#fc3c-keyed-kinds)' `keys` and `selection` | the same |
| The generated checks per placement | the section's `generated`, with [spec/03 B.4](../../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique) | the same |
| Separating controls | the [kinds forcing](../sources/fc10b-partial-probes.md#src-fc10b-kinds-forcing) and [generated-check](../sources/fc10b-partial-probes.md#src-fc10b-kinds-checks) checkpoints | the same |

In short, the pointers deciding where this is shorter:
- Each kind and placement answers as FC10b `keyed`'s String account does: a key is looked up among covered index cells only; a match is decided where the selected row's key and target are covered; a selection matching no row is decided only under wildcards of the index column and the target, or the group, and not while a covered key is malformed; `GroupFilled` of the keyed group is decided from the key column.
- With several nominations each read is decided alone, and a rule reading several is decided only where each read is.
- Generated checks fire only at covered cells: on a repeatable group `mandatoryField` at a covered empty key and `uniqueIndex` at duplicates both covered, compared by the key's identity; on a non-repeatable group `mandatoryField` alone, where the call also covers the group's content.
- A covered malformed key draws its kind's formal finding and an uncovered one none.
- Measured: only the 33 controls' shapes, as the contract's `measured` states; every other admitted call is assumed alike, **unverified**.

## Responsibilities

- **a12-dmkits** admits and encodes each nomination the contract's `admitted` lists, with its generated checks, under spec/10 §5.5, as its `test-data-v35` encoding reads the String nomination; how it represents them is its choice. Where its interpreter's account differs from the captures, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Admission.** A partial call is newly admitted exactly when its model's full call is admitted, its nominations and keyed reads are those `admitted` lists, and the rest is admitted by the profiles the contract's `profile` names. A partial call `test-data-v68` refuses only for such a nomination or its keyed reads answers where no later check refuses it, and otherwise draws the first later refusal with its current detail, as a custom-typed non-key field beside a custom-typed key draws `partialOutsideFragment` with the detail `field <path>`; a refusal the admitting layer writes without a detail stays without one. Every other call keeps its `test-data-v68` refusal, feature, detail and place in the order; no token is added. Q1's partial calls, `model detect-dead-rules` with `--relevant`, share Q2's admission.
- **Profile and bytes.** `test-data-v69` replaces `test-data-v68`, which retires, and `test-data-v69-with-smt2` replaces `test-data-v68-with-smt2`. Should another request take either number first, this batch takes the next free numbers, as the section's `profile` states.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v69`;
    - every result's `contractRevision` and `computationContractRevision`, each reading the a12-kernel-lean revision the sending message pins, and the schema constants naming them; `reachabilityContractRevision` keeps its pin;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, the profile constant and descriptions in the result schemas, and the CLI's command descriptions, contracts and examples;
    - every Q1 or Q2 partial call newly admitted, now answered or drawing the first refusal later in the order.
  - `unchanged`: for every other input `test-data-v68` answers or refuses, Q3's included, every byte stays, apart from the `changed` places, run identity, and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
- **This repository** owns the semantics in `spec/` and the contract, and answers a semantic disagreement through the contract, never through a fixture. The captures carry [SPEC-2026-12-09-01](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-12-09-01), whose acceptance is gate 3.

## Acceptance gates

Models are named relative to `evidence/kernel-31.3.1/captures/` at the a12-kernel-lean revision the request is sent at. Each model of `fc10b-kinds-forcing-2026-12-09/` holds `ReqV`, which asks `V` filled, and one rule `R`, `FieldFilled(V) And` a condition true wherever its keyed selection is decided, so a set deciding the selection leaves no accepted document; `fc10b-kinds-checks-2026-12-09/` holds the eleven key-kind models, each `F…` renamed `CF…`, and `FFixed`'s model as `CFixed`, under other documents. Calls over `FCustom` and `CFCustom` take `--callbacks` with a file holding their request's `customFieldTypes`; no other call takes it.

Relevant sets are written in `--relevant`'s spelling. Each holds `/P/V` and, for `G` the model's keyed group, `/P/Rows` but `/P/O/Rows` in `FDeep` and `/R2` in `FRoot`:

| Name | Set beside `/P/V` |
|---|---|
| `v` | nothing more |
| `k`, `kq`, `g` | `G[0]/K`; `G[0]/K`, `G[0]/Qty`; `G[0]` |
| `r1`, `r2` | `G[1]/K`, `G[1]/Qty`; `G[2]/K`, `G[2]/Qty` |
| `r12` | `r1`'s and `r2`'s entries |
| `o` | `/P/O`, in `FDeep` only |
| `FFixed`'s `k`, `q`, `kq`, `g` | `/P/Box/K`; `/P/Box/Amt`; both; `/P/Box` |
| `FTwoBoth`'s sets | each set above with the same entries of `/P/Bins` over `L` and `Amt` beside it, and `rowsOnly`, `kq` over `/P/Rows` alone |

1. **Controls.** For each of the 21 forcing models, at the clock `2026-11-14T23:30:00.700Z`, `model generate-test-data` under both acceptance relations with each set its request names, with `--max-rows` at its default:
   - `kq`, `g` and `FDeep`'s `o` answer `solverReportedUnsatWithinBounds`;
   - every other set answers `verifiedSat`.

   Each answer follows from the capture's rows: some listed document is accepted under each `verifiedSat` set and every listed document is rejected under each `solverReportedUnsatWithinBounds` set.

   Over the whole searched domain the second is derived by hand from measured behaviour: under those sets every row's key and target are covered, so a matching row decides the read, no matching row decides a miss, an empty Number target reads `0` by [spec/03 A.1](../../spec/03-empty-and-required.md#a1-the-per-kind-default), and a covered key that is empty, duplicated or malformed draws `mandatoryField`, `uniqueIndex` or its formal finding, as the generated-check controls measure for every kind; a `Box` with content and an empty key draws `mandatoryField` under `kq` and `g`; `FRoot`'s checks are the [keyed-remaining](../sources/fc10b-partial-probes.md#src-fc10b-partial-keyed-remaining) controls' over a String key, and `FDeep`'s `generated`'s assumption, **unverified**. A different answer is reported with its witness or bounds, not failed.

   For `FNum` and `FFixed`, `model detect-dead-rules --rule /P/R --relevant` with the `kq` set answers `verifiedSat`, `R` firing on every searched document holding `V`, since every searched document holds the index's generated checks, and with the `v` set `solverReportedUnsatWithinBounds`, no document deciding its selection; each at the same clock and default bounds, a newly admitted Q1 partial call.
2. **Witness agreement.** Every witness gate 1 returns, under either relation, is accepted by the model it answers under the interpreter's `validatePart` with its set and, through the existing `:adapter:kernelProbe` route observing `validatePart` with the set's request spelling, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Interpreter agreement.** On each of the two captures' 672 and 229 rows, under the request's declared registry, the interpreter's full messages and its partial messages under the row's set equal the Kernel's in codes and multiplicity, generated findings included.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's admission or encoding and nowhere else, is killed by a gate-1 answer; a kill is any answer other than the expected one, a refusal, `replayRejected` and a failed run included:
   - Admission: a newly admitted call still refused: killed by every gate-1 call.
   - Encoding: a selection over a key of a kind other than String left undecided: killed by each such model under `kq`, then `verifiedSat`.
   - Encoding: a read decided only where a second nomination's cells are covered too: killed by `FTwo` under `kq`, then `verifiedSat`.
   - Encoding: coverage of a nomination's cells read at a wrong path, `/P/Rows` for `FDeep`'s `/P/O/Rows`, `/P/R2` for `FRoot`'s `/R2`, or a fixed group's key cell read as uncovered: killed by `FDeep`, `FRoot` and `FFixed` under `kq`, then `verifiedSat`.

   No gate-1 answer separates these, and gate 2 catches a mutant here only if it changes a witness; the handback names an encoding or admission test of each, with a refused and an admitted input where it is admission:
   - each kind's key identity, `7` and `007` of a Number allowing leading zeros among them, and a field key of each kind;
   - each generated check at covered and uncovered cells, a fixed group's content read over covered cells, and a covered malformed key's formal finding beside a covered match and a covered miss;
   - a custom-typed key admitted while a custom-typed non-key field draws `partialOutsideFragment`;
   - a non-repeatable root nominating its own field, and every other shape the contract's `refused` keeps, each with its `test-data-v68` refusal.

## Handback

One message naming:

- the landing revision and the one command that runs gates 1 to 4;
- each gate's outcome with counts, waived runs listed apart, the Q1 answers, and the mutation kill table with the tests gate 4 names;
- each input whose answer an interpreter correction changes, with its correction;
- any default taken where the contract left a choice open, and any answer that differs from gate 1's, with its witness or bounds.

At that revision every gate of Q2-P9, Q2-P10, Q2-P11, Q3 and each FC request the revision implements still passes, re-pinned only where this request's bytes reach it; a gate or test expecting a refusal for a newly admitted call moves to a shape `refused` keeps, and the handback lists each.

## Excluded

- The contract section's `refused` list: an `sValue`, a nomination below another repeatable group or under another root, a non-repeatable root's own field, keyed reads in a repeatable group's rules, keyed lists, counts and aggregates, keyed reads in filters, semantic-index reads and joins over the new kinds and placements, which FC10b's `iterated` batch owns where it owns them.
- Computations and nested repetition under a partial call, FC10b's `computed` batch; multi-cell operands in repeatable-group rules, its `rows` batch.
- Full calls of Q1 and Q2, and Q3, whose answers change only as `unchanged` allows; certified UNSAT.
