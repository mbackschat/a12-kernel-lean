# FC10b partial joins over starred leaves in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the `join stars` batch of item FC10b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule), the partition the review-convergence rule split from `join groups`. Its entry profile is `test-data-v72`, FC10b `join groups`' exit, and its exit profile is `test-data-v73`. Two implementer dry runs reviewed it; the first found a blocker, a star's decision claimed for every rule shape where only the controls' `And` shape bears it, and the second found none, its wording fixes changing no gate. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, lets Q1's and Q2's operations answer a partial call over a model whose joining rule holds a starred leaf, under the profile `test-data-v73` that [FC10b partial joins over starred leaves](../MODEL-ANALYSIS-CONTRACT.md#fc10b-join-stars) defines. FC10b `join groups`' `test-data-v72` admits the full call's [FC3c `lists`](../MODEL-ANALYSIS-CONTRACT.md#fc3c-index-joins-lists) but its `star` leaves; this batch admits those, not another pair, placement or rule placement.

At `test-data-v69` each control's partial call refuses under `partialOutsideFragment` with the detail `rule /P/Demand/R`, while its full call answers ([join-group forcing](../sources/fc10b-partial-probes.md#src-fc10b-join-groups-forcing)'s `q2`); `test-data-v70`, `test-data-v71` and `test-data-v72` leave that refusal in place.

The work builds on the newest profile the requests before it land, at least `test-data-v72`. Everything those requests leave unchanged stays unchanged in meaning here: the relevant-set spelling, the encoder's rows and samples, the solver protocol, model check, value domains, acceptance relations, the world and the interpreter replay among them. The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| What is admitted, in which model, what stays refused and which refusal a newly unblocked call draws | the contract section's `profile`, `admitted` and `refused` | gate 1 and the handback's admission tests |
| A join and its other leaves under a partial call | [spec/10 §5.7](../../spec/10-validation-and-polarity.md#57-parallel-iteration-under-partial-validation), FC10b `join keys`, `join leaves` and `join groups` | [`PartialJoinGroupLocks`](../../A12Kernel/Reference/Dm/PartialJoinGroupLocks.lean) and [`PartialJoinStarLocks`](../../A12Kernel/Reference/Dm/PartialJoinStarLocks.lean) |
| A starred leaf's reading | the section's `admitted`, with [spec/10 §5.4](../../spec/10-validation-and-polarity.md#54-the-extent-of-a-multi-cell-operand), [§5.6](../../spec/10-validation-and-polarity.md#56-group-presence-and-group-counts) and [spec/14's partial extent column](../../spec/14-operator-reference.md#partial-extent) | the same |
| The leaves admitted | the full call's FC3c `lists`' `star` | the same |
| Separating controls | the [join-group](../sources/fc10b-partial-probes.md#src-fc10b-join-groups-forcing) and [join-star](../sources/fc10b-partial-probes.md#src-fc10b-join-stars-forcing) forcing checkpoints | the same |

In short, the pointers deciding where this is shorter:
- A starred leaf ranges over every row of its side, the joined row or not, by its own extent class; `And`-ed with the partner read, as in every control, it decides the rule only where that read is decided.
- `AtLeastOneGroupFilled` takes `group relevance`: an instantiated row with a covered field, filled or not, decides it true, so a covered filled key does without the row's `Head` (`SGrpAny` under `noSH`).
- `NumberOfFilledGroups` takes the `group-count walk`: decided only where every declared row is wholly relevant, by a wildcard or by concrete rows naming every declared row, so `rows12` decides it, the error side's as the partner's, `rows1` leaves it UNKNOWN on either side and `noSH` on the partner (`SGrpCnt`), while `noSH` decides the error side's, which it names (`SGrpOwn`).
- `AtLeastOneFieldFilled` is read per slot, decided true by a covered filled cell (`SFldAny`, `SFldOwn`), and `NumberOfFilledFields` takes `all-rows`, UNKNOWN under any concrete row (`SFldCnt` under `rows12`).
- Measured: only the six controls' shapes, as the contract's `measured` states; every other admitted call is assumed alike, **unverified**.

## Responsibilities

- **a12-dmkits** admits and encodes each leaf the contract's `admitted` lists, in a joining rule `test-data-v72` would admit but for these leaves, under spec/10 §5.4, §5.6 and §5.7; how it represents them is its choice. Where its interpreter's account differs from the captures, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Admission.** A partial call is newly admitted exactly when its model's full call is admitted, its joining rules' leaves are those `admitted` lists or `test-data-v72`'s, and the rest is admitted by the profiles the contract's `profile` names. A partial call `test-data-v72` refuses only for such a leaf answers where no later check refuses it, and otherwise draws the first later refusal with its current detail; a refusal the admitting layer writes without a detail stays without one. Every other call keeps its `test-data-v72` refusal, feature, detail and place in the order; no token is added. Q1's partial calls, `model detect-dead-rules` with `--relevant`, share Q2's admission.
- **Profile and bytes.** `test-data-v73` replaces `test-data-v72`, which retires, and `test-data-v73-with-smt2` replaces `test-data-v72-with-smt2`. Should another request take either number first, this batch takes the next free numbers, as the section's `profile` states.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v73`;
    - every result's `contractRevision` and `computationContractRevision`, each reading the a12-kernel-lean revision the sending message pins, and the schema constants naming them; `reachabilityContractRevision` keeps its pin;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, the profile constant and descriptions in the result schemas, and the CLI's command descriptions, contracts and examples;
    - every Q1 or Q2 partial call newly admitted, now answered or drawing the first refusal later in the order.
  - `unchanged`: for every other input `test-data-v72` answers or refuses, Q3's included, every byte stays, apart from the `changed` places, run identity, and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
- **This repository** owns the semantics in `spec/` and the contract, and answers a semantic disagreement through the contract, never through a fixture. The captures change no spec clause, so no ledger entry rides with them.

## Acceptance gates

Models are named relative to `evidence/kernel-31.3.1/captures/` at the a12-kernel-lean revision the request is sent at. The six models `SGrpCnt`, `SGrpAny`, `SFldAny`, `SFldCnt`, `SGrpOwn` and `SFldOwn` appear byte-identical in `fc10b-join-groups-forcing-2026-12-10/` and `fc10b-join-stars-forcing-2026-12-10/`. Each is the `join leaves` forcing pair: a root `P` holding a String `V`, `ReqV` asking it filled, `OneD` firing while `V` is filled and no `Demand` row is, and repeatable `Demand` and `Supply` of capacity two keyed by a String `Dept`, each holding a Number `Head` and a String `W`.

`Demand` declares `HeadReq`, firing at a keyed row without `Head`, and the joining rule `R`, `FieldFilled(Head) And (L) And (FieldFilled(/P/Supply/W) Or FieldNotFilled(/P/Supply/W))`, reporting on `../Head`, where `L` is a tautology over one starred side or its `Head`: the model's `AtLeastOne…` leaf `Or` its count `< 1`, or its count `> 1` `Or` `<= 1`, so `R` fires wherever `L` and the partner's `W` are decided. No call takes `--callbacks`.

Relevant sets are written in `--relevant`'s spelling, `[0]` naming every repetition. Each holds `/P/V` beside:

| Name | Set beside `/P/V` |
|---|---|
| `all` | `/P/Demand[0]/Dept`, `/P/Demand[0]/Head`, `/P/Demand[0]/W`, `/P/Supply[0]/Dept`, `/P/Supply[0]/Head`, `/P/Supply[0]/W` |
| `groups` | `/P/Demand[0]`, `/P/Supply[0]` |
| `noSD`, `noST` | `/P/Demand[0]`, `/P/Supply[0]/Head`, `/P/Supply[0]/W`; `/P/Demand[0]`, `/P/Supply[0]/Dept` |
| `noDD`, `noDT` | `/P/Demand[0]/Head`, `/P/Demand[0]/W`, `/P/Supply[0]`; `/P/Demand[0]/Dept`, `/P/Supply[0]` |
| `rows1` | `/P/Demand[1]`, `/P/Supply[1]` |
| `noSH` | `/P/Demand[0]`, `/P/Supply[0]/Dept`, `/P/Supply[0]/W` |
| `rows12` | `/P/Demand[1]`, `/P/Demand[2]`, `/P/Supply[1]`, `/P/Supply[2]` |

The join-group capture's requests name the first seven sets and the join-star capture's the last two, in the probe's spelling, which reads an entry without `reps` as every repetition and names the root `1` in `rows1` and `rows12`; gate 2 copies them verbatim.

1. **Controls.** For each of the six models, at the clock `2026-11-14T23:30:00.700Z`, `model generate-test-data` under both acceptance relations with each of the nine sets, with `--max-rows` at its default:
   - `all` and `groups` answer `solverReportedUnsatWithinBounds`, and in `SGrpOwn` and `SFldOwn` also `noSH`;
   - every other set answers `verifiedSat`.

   Each answer follows from the capture's rows: some listed document is accepted under each `verifiedSat` set and every listed document is rejected under each `solverReportedUnsatWithinBounds` set.

   Over the whole searched domain the second is derived by hand from measured behaviour: under `all` and `groups` each side is covered by a wildcard of each of its fields or named, so each star's extent and the partner's `W` are decided, matched or not, and a `Demand` row with a clean key and `Head` fires `R`; in `SGrpOwn` and `SFldOwn` under `noSH` the error side is named, so its own star is decided, and the partner's key and `W` are wildcarded, so its `W` is decided, matched or not.

   Otherwise a row with a key and no `Head` fires `HeadReq`, a covered key that is empty or duplicated draws `mandatoryField` or `uniqueIndex`, as the [join-key generated-check](../sources/fc10b-partial-probes.md#src-fc10b-join-keys-checks) captures measure, with no `Demand` row `OneD` fires, or `ReqV` where `V` is empty, and a wholly empty row draws `mandatoryField` at its covered empty key, derived from the key's requiredness and unmeasured under a partial call; `OneD` itself is admitted by FC10b `extents`. An answer other than `solverReportedUnsatWithinBounds` under those sets, or in the three Q1 calls expecting it, is reported with its witness or bounds, not failed; the answers the landed implementation returns are the baseline gate 4's mutants are judged against.

   Five Q1 calls, `model detect-dead-rules --rule /P/Demand/R --relevant`, each at the same clock and default bounds, a newly admitted Q1 partial call:
   - `SGrpAny` with `noSH` answers `verifiedSat`, its witness holding a `Demand` row with a clean key and `Head` and a `Supply` row with a filled key, on which `R` fires;
   - `SFldAny` and `SGrpCnt` with `noSH` answer `solverReportedUnsatWithinBounds`: no `Supply` `Head` is ever covered, so no covered filled cell decides `AtLeastOneFieldFilled`, the `all-rows` count is never decided, and no `Supply` row is ever wholly relevant;
   - `SGrpCnt` with `rows12` answers `verifiedSat`, its witness holding a `Demand` row with a clean key and `Head` matched by a `Supply` row, on which `R` fires;
   - `SFldCnt` with `rows12` answers `solverReportedUnsatWithinBounds`: no set entry wildcards `Supply`, so the `all-rows` count is never decided.
2. **Witness agreement.** Every Q2 witness gate 1 returns, under either relation, is accepted by the model it answers under the interpreter's `validatePart` with its set and, through the existing `:adapter:kernelProbe` route observing `validatePart` with the capture request's `relevant` entries verbatim, under kernel 31.3.1 at the same clock, both engines agreeing (`enginesAgree`); each Q1 witness instead fires `R` under both.
3. **Interpreter agreement.** On the six models' 378 rows of the join-group capture and the 108 rows of the join-star capture, the interpreter's full messages and its partial messages under the row's set equal the Kernel's in codes and multiplicity; these rows hold no generated finding, which the [join-key generated-check](../sources/fc10b-partial-probes.md#src-fc10b-join-keys-checks) captures cover.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's admission or encoding and nowhere else, is killed by a gate-1 answer; a kill is any answer other than the expected one, a refusal, `replayRejected` and a failed run included:
   - Admission: a newly admitted call still refused: killed by each gate-1 call it refuses.
   - Encoding: a star left undecided where its side and the partner's `W` are decided: killed by each model holding that star class under `all`, then an answer other than the baseline's, expected `solverReportedUnsatWithinBounds`.
   - Encoding: a starred `AtLeastOneGroupFilled` decided true only by a row every field of which is covered: killed by `SGrpAny`'s Q1 call, then `solverReportedUnsatWithinBounds`.
   - Encoding: a starred `AtLeastOneFieldFilled` decided true by a filled cell the call does not cover: killed by `SFldAny`'s Q1 call, then `verifiedSat`.
   - Encoding: a starred `NumberOfFilledGroups` decided from the rows' presences without every declared row wholly relevant: killed by `SGrpCnt`'s Q1 call under `noSH`, then `verifiedSat`.
   - Encoding: a starred `NumberOfFilledGroups` decided only under a wildcard of the side: killed by `SGrpCnt`'s Q1 call under `rows12`, then `solverReportedUnsatWithinBounds`.
   - Encoding: a starred `NumberOfFilledFields` decided under concrete rows naming every declared row: killed by `SFldCnt`'s Q1 call, then `verifiedSat`.

   No gate-1 answer separates these, and gate 2 catches a mutant here only if it changes a witness; the handback names an encoding or admission test of each, with a refused and an admitted input where it is admission:
   - each admitted shape the controls do not measure, including a star over a side's `W` or key, `AtLeastOneGroupFilled` of the starred error side, and each star against another comparison;
   - the false direction of a starred `AtLeastOneGroupFilled` and `AtLeastOneFieldFilled`, read as spec/10 §5.4 and §5.6 state;
   - each shape the contract's first `refused` bullet names, with its `test-data-v72` refusal.

## Handback

One message naming:

- the landing revision and the one command that runs gates 1 to 4;
- each gate's outcome with counts, waived runs listed apart, the Q1 answers, and the mutation kill table with the tests gate 4 names;
- each input whose answer an interpreter correction changes, with its correction;
- any default taken where the contract left a choice open, and any answer that differs from gate 1's, with its witness or bounds.

At that revision every gate of Q2-P9, Q2-P10, Q2-P11, Q3 and each FC request the revision implements still passes, re-pinned only where this request's bytes reach it; a gate or test expecting a refusal for a newly admitted call moves to a shape `refused` keeps, and the handback lists each.

## Excluded

- The contract section's `refused` list: starred operands outside `star`, a star over two sides, starred lists beside other operands, and group operands naming a group other than a side, which the full call refuses; a star in a rule reading no field of the error side, which the model check refuses; a star in a rule reading none of the partner, no joining rule, keeping its `test-data-v72` outcome; every construct FC10b `join groups` keeps refused outside `admitted`.
- Computations and nested repetition under a partial call, FC10b's `computed` batch; multi-cell operands in repeatable-group rules other than the joining-rule leaves the join batches admit, its `rows` batch.
- Full calls of Q1 and Q2, and Q3, whose answers change only as `unchanged` allows; certified UNSAT.
