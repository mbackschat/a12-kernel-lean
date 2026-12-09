# FC10b partial joins over every pair key kind and placement in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the `join keys` batch of item FC10b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Its entry profile is `test-data-v69`, FC10b `kinds`' exit, and its exit profile is `test-data-v70`. Three implementer dry runs reviewed it; the first two found blockers, a fixed-nested count outside the extents fragment, the sets' spelling, a per-leaf outside read and the Q1 witnesses' replay, which the `counts` admission and wording fixes settled, and the third found none, its wording fixes changing no gate. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, lets Q1's and Q2's operations answer a partial call over a model holding a joining rule over a pair of keys of any pair of kinds the contract's `keys` lists, in a fixed-nested placement or beside further nominations, reading fields outside the pair, and counting a fixed-nested side's rows, under the profile `test-data-v70` that [FC10b partial joins over every pair key kind and placement](../MODEL-ANALYSIS-CONTRACT.md#fc10b-join-keys) defines. FC10b's `test-data-v44` admits such a rule's `FieldFilled` and `FieldNotFilled` leaves over one String pair of repeatable siblings directly in the root; this batch widens the pair, its placement, the fields its leaves read and a count over a fixed-nested side, not the leaves or the rule placement.

At `test-data-v69` each forcing control's partial call refuses under `partialOutsideFragment` with the detail `field /P/Demand/Dept`, `field /P/F1/Demand/Dept` in `JDeep` and `rule /P/Demand/R` in `JOutC`, while its full call answers ([join-key forcing](../sources/fc10b-partial-probes.md#src-fc10b-join-keys-forcing)'s `q2`).

The work builds on the newest profile the requests before it land, at least `test-data-v69`. Everything those requests leave unchanged stays unchanged in meaning here: the relevant-set spelling, the encoder's rows and samples, the solver protocol, model check, value domains, acceptance relations, the world and the interpreter replay among them. The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| What is admitted, in which model, what stays refused and which refusal a newly unblocked call draws | the contract section's `profile`, `admitted` and `refused` | gate 1 and the handback's admission tests |
| A join under a partial call | [spec/10 §5.7](../../spec/10-validation-and-polarity.md#57-parallel-iteration-under-partial-validation) | [`PartialJoinKeyLocks`](../../A12Kernel/Reference/Dm/PartialJoinKeyLocks.lean) |
| Key pairing per kind and pair of kinds | [FC3c keyed joins over comparisons and further key kinds](../MODEL-ANALYSIS-CONTRACT.md#fc3c-index-joins-wide)' `identity` and `number`, and [FC3c keyed joins over further leaves and key classes](../MODEL-ANALYSIS-CONTRACT.md#fc3c-index-joins-other)' key classes | the same |
| The placements and outside reads | FC3c keyed joins over further leaves and key classes' `shapes`, with the contract section's `placements`, `outside reads` and `counts` | the same |
| Each side's generated checks and a compromised key's row | the section's `generated`, with [spec/07 §2.3](../../spec/07-repetition-and-iteration.md#23-join-construction) | the same |
| Separating controls | the [join-key forcing](../sources/fc10b-partial-probes.md#src-fc10b-join-keys-forcing) and [generated-check](../sources/fc10b-partial-probes.md#src-fc10b-join-keys-checks) checkpoints | the same |

In short, the pointers deciding where this is shorter:
- Each pair of kinds and each placement answers as `test-data-v44`'s String pair does: the partner's keys come only from covered index cells; a matched pair is decided where both sides' keys and the read targets are covered; an unmatched side is decided only under wildcards of its partner's key column and target, or the group.
- Keys pair by the full call's identity: `7` with `007` of a Number allowing leading zeros, `5` with `5.00` across minimum fraction digits 0 and 2, visited once per token, a Date with a DateTime by stored text, so only where their formats coincide.
- A leaf reading a field outside the pair reads UNKNOWN where the call does not cover that field, as spec/10 §5.3 reads any uncovered operand, so the measured rule `And`-ing it with the join is decided only where the call covers both.
- `NumberOfFilledGroups` of a fixed-nested side reads as over a repeatable group directly below `P`.
- Each side's generated checks fire only at covered cells. A duplicated key takes its rows out of the join only where both duplicates are covered; a call covering one joins it. A row whose key is empty or malformed never pairs. While a covered key of the partner is empty, malformed or duplicated, an unmatched visit is not decided, as spec/07 §2.3 reads a compromised index.
- Measured: only the 26 controls' shapes, as the contract's `measured` states; every other admitted call is assumed alike, **unverified**.

## Responsibilities

- **a12-dmkits** admits and encodes each pair, placement, outside read and count the contract's `admitted` lists, with each side's generated checks, under spec/10 §5.7, as its `test-data-v44` encoding reads the String pair; how it represents them is its choice. Where its interpreter's account differs from the captures, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Admission.** A partial call is newly admitted exactly when its model's full call is admitted, its pair, nominations, joining rules and counts are those `admitted` lists, and the rest is admitted by the profiles the contract's `profile` names. A partial call `test-data-v69` refuses only for such a pair, its nominations, its joining rules or such a count answers where no later check refuses it, and otherwise draws the first later refusal with its current detail; a refusal the admitting layer writes without a detail stays without one. Every other call keeps its `test-data-v69` refusal, feature, detail and place in the order; no token is added. Q1's partial calls, `model detect-dead-rules` with `--relevant`, share Q2's admission.
- **Profile and bytes.** `test-data-v70` replaces `test-data-v69`, which retires, and `test-data-v70-with-smt2` replaces `test-data-v69-with-smt2`. Should another request take either number first, this batch takes the next free numbers, as the section's `profile` states.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v70`;
    - every result's `contractRevision` and `computationContractRevision`, each reading the a12-kernel-lean revision the sending message pins, and the schema constants naming them; `reachabilityContractRevision` keeps its pin;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, the profile constant and descriptions in the result schemas, and the CLI's command descriptions, contracts and examples;
    - every Q1 or Q2 partial call newly admitted, now answered or drawing the first refusal later in the order.
  - `unchanged`: for every other input `test-data-v69` answers or refuses, Q3's included, every byte stays, apart from the `changed` places, run identity, and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
- **This repository** owns the semantics in `spec/` and the contract, and answers a semantic disagreement through the contract, never through a fixture. The captures change no spec clause, so no ledger entry rides with them.

## Acceptance gates

Models are named relative to `evidence/kernel-31.3.1/captures/` at the a12-kernel-lean revision the request is sent at. Each model of `fc10b-join-keys-forcing-2026-12-09/` is the forcing pair: a root `P` holding a String `V`, `ReqV` asking it filled, `OneD` firing while `V` is filled and no `Demand` row is, and repeatable `Demand` and `Supply` of capacity two keyed by `Dept`, each holding a Number `Head`, beside the placement and outside-read models' root `C` or `N` with `K` and `W`, and in `JDeep` inside fixed `F1` and `F2`; `Demand` declares `HeadReq`, firing at a keyed row without `Head`, and the joining rule `R`, `FieldFilled(Head) And (FieldFilled(<Supply>/Head) Or FieldNotFilled(<Supply>/Head))`, reporting on `../Head`, in `JOutC` and `JOutNK` also `And` a tautology over `/P/C` or `/P/N/K`.

A set deciding the join therefore leaves no accepted document. `fc10b-join-keys-checks-2026-12-09/` holds five of these models, `CJNum`, `CJNumLz`, `CJEnum`, `CJDate` and `CJCustom`, and the String pair `CJStr`, `JNum`'s model with String keys, under other documents. Calls over `JCustom` and `JStrCustom` take `--callbacks` with a file holding their request's `customFieldTypes` object under that key, `{"customFieldTypes": {"Code": {"pattern": "[A-Z]{2}[0-9]"}}}`; no other call takes it.

Relevant sets are written in `--relevant`'s spelling, `[0]` naming every repetition. For `D` and `S` the model's `Demand` and `Supply`, `/P/F1/Demand` and `/P/F2/Supply` in `JDeep` and `/P/Demand` and `/P/Supply` elsewhere, and `O` the outside field, `/P/C` in `JOutC` and `/P/N/K` in `JOutNK`, each set holds `/P/V`, and in those two models `O` but under `allNoOut`, beside:

| Name | Set beside `/P/V` |
|---|---|
| `all` | `D[0]/Dept`, `D[0]/Head`, `S[0]/Dept`, `S[0]/Head` |
| `groups` | `D[0]`, `S[0]` |
| `noSD`, `noSH` | `D[0]`, `S[0]/Head`; `D[0]`, `S[0]/Dept` |
| `noDD`, `noDH` | `D[0]/Head`, `S[0]`; `D[0]/Dept`, `S[0]` |
| `rows1` | `D[1]`, `S[1]` |
| `allNoOut` | `all`'s entries without `O`, in `JOutC` and `JOutNK` only |

The captures' requests write the same sets in the probe's spelling, which reads an entry without `reps` as every repetition, so gate 2 copies them verbatim.

1. **Controls.** For each of the 20 forcing models, at the clock `2026-11-14T23:30:00.700Z`, `model generate-test-data` under both acceptance relations with each set its request names, with `--max-rows` at its default:
   - `all` and `groups` answer `solverReportedUnsatWithinBounds`;
   - every other set answers `verifiedSat`.

   Each answer follows from the capture's rows: some listed document is accepted under each `verifiedSat` set and every listed document is rejected under each `solverReportedUnsatWithinBounds` set.

   Over the whole searched domain the second is derived by hand from measured behaviour: under those sets both sides' keys and targets, and the outside field, are covered, so a `Demand` row with a clean key and `Head` decides `R`, matched or not; a row with a key and no `Head` fires `HeadReq`; a covered key that is empty, duplicated or malformed draws `mandatoryField`, `uniqueIndex` or its formal finding, as the generated-check controls measure for six kinds and the contract's `generated` states for the rest, assumed alike, **unverified**; and with no filled `Demand` row `OneD` or `ReqV` fires. An answer other than `solverReportedUnsatWithinBounds` under `all` or `groups` is reported with its witness or bounds, not failed; the answers the landed implementation returns are the baseline gate 4's mutants are judged against.

   For `JNum` and `JDeep`, `model detect-dead-rules --rule <D>/R --relevant` with the `all` set answers `verifiedSat`, its witness holding a `Demand` row with a clean key and `Head`, on which `R` fires, and with the `noSD` set `solverReportedUnsatWithinBounds`, no partner key being covered; each at the same clock and default bounds, a newly admitted Q1 partial call.
2. **Witness agreement.** Every Q2 witness gate 1 returns, under either relation, is accepted by the model it answers under the interpreter's `validatePart` with its set and, through the existing `:adapter:kernelProbe` route observing `validatePart` with the capture request's `relevant` entries verbatim, under kernel 31.3.1 at the same clock, both engines agreeing (`enginesAgree`); each Q1 witness instead fires `R` under both. A replay over `JCustom` or `JStrCustom` carries its capture request's `customFieldTypes`.
3. **Interpreter agreement.** On each of the two captures' 852 and 245 rows, under the request's declared registry, the interpreter's full messages and its partial messages under the row's set equal the Kernel's in codes and multiplicity, generated findings included.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's admission or encoding and nowhere else, is killed by a gate-1 answer; a kill is any answer other than the expected one, a refusal, `replayRejected` and a failed run included:
   - Admission: a newly admitted call still refused: killed by each gate-1 call it refuses.
   - Encoding: a join over keys of a kind or pair of kinds other than two Strings left undecided: killed by each such model under `all`, then an answer other than `solverReportedUnsatWithinBounds`.
   - Encoding: a side's coverage read at a wrong path, `/P/Demand` for `JDeep`'s `/P/F1/Demand`: killed by `JDeep` under `all`, then an answer other than `solverReportedUnsatWithinBounds`.
   - Encoding: the join decided only where a further nomination's cells are covered too: killed by `JBesideF` and `JBesideR` under `all`, then an answer other than `solverReportedUnsatWithinBounds`.
   - Encoding: a joining rule decided without its outside field covered: killed by `JOutC` and `JOutNK` under `allNoOut`, then `solverReportedUnsatWithinBounds`.

   No gate-1 answer separates these, and gate 2 catches a mutant here only if it changes a witness; the handback names an encoding or admission test of each, with a refused and an admitted input where it is admission:
   - each pair's key identity: `7` and `007`, `5` and `5.00` visited once per token, a Date beside a DateTime of the same and of another format, and a String beside a custom key;
   - each side's generated checks at covered and uncovered cells, a duplicated key out of the join with both duplicates covered and joined with one, and an empty or malformed key's row unpaired beside a covered match;
   - a custom-typed key admitted while a custom-typed non-key field draws `partialOutsideFragment`;
   - `NumberOfFilledGroups` of a fixed-nested side admitted while that of a fixed-nested repeatable group outside a pair keeps its refusal, and an outside leaf under `Or` reading UNKNOWN where its field is uncovered, an encoding test of the contract's reading that no capture measures;
   - each shape the contract's first two `refused` bullets name, each with its `test-data-v69` refusal.

## Handback

One message naming:

- the landing revision and the one command that runs gates 1 to 4;
- each gate's outcome with counts, waived runs listed apart, the Q1 answers, and the mutation kill table with the tests gate 4 names;
- each input whose answer an interpreter correction changes, with its correction;
- any default taken where the contract left a choice open, and any answer that differs from gate 1's, with its witness or bounds.

At that revision every gate of Q2-P9, Q2-P10, Q2-P11, Q3 and each FC request the revision implements still passes, re-pinned only where this request's bytes reach it; a gate or test expecting a refusal for a newly admitted call moves to a shape `refused` keeps, and the handback lists each.

## Excluded

- The contract section's `refused` list: further leaves over the joined rows, lists, group lists, counts and stars, which FC10b's `join leaves` batch owns; joins declared in the pair's parent and joins of three or four keyed groups; a pair below a repeatable group and outside reads into a repeatable group.
- Computations and nested repetition under a partial call, FC10b's `computed` batch; multi-cell operands in repeatable-group rules, its `rows` batch.
- Full calls of Q1 and Q2, and Q3, whose answers change only as `unchanged` allows; certified UNSAT.
