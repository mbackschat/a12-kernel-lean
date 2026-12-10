# FC10b partial joins over group lists, side lists, counts and stars in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the `join groups` batch of item FC10b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Its entry profile is `test-data-v71`, FC10b `join leaves`' exit, and its exit profile is `test-data-v72`. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, lets Q1's and Q2's operations answer a partial call over a model whose joining rule holds a group list over the sides, a field list or count over a side, `NumberOfFilledGroups` over both sides or a starred leaf, under the profile `test-data-v72` that [FC10b partial joins over group lists, side lists, counts and stars](../MODEL-ANALYSIS-CONTRACT.md#fc10b-join-groups) defines. FC10b `join leaves`' `test-data-v71` admits the leaves reading the joined row's cells and each side's group presence; this batch admits the rest of the full call's [FC3c `lists`](../MODEL-ANALYSIS-CONTRACT.md#fc3c-index-joins-lists), not another pair, placement or rule placement.

At `test-data-v69` each control's partial call refuses under `partialOutsideFragment` with the detail `rule /P/Demand/R`, while its full call answers ([join-group forcing](../sources/fc10b-partial-probes.md#src-fc10b-join-groups-forcing)'s `q2`); `test-data-v70` and `test-data-v71` leave that refusal in place for each control but `FCntGe`, whose `NumberOfFilledFields` over two fields `test-data-v71` admits; it re-measures the reading `join leaves`' contract assumed, and its answers fall under `unchanged`.

The work builds on the newest profile the requests before it land, at least `test-data-v71`. Everything those requests leave unchanged stays unchanged in meaning here: the relevant-set spelling, the encoder's rows and samples, the solver protocol, model check, value domains, acceptance relations, the world and the interpreter replay among them. The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| What is admitted, in which model, what stays refused and which refusal a newly unblocked call draws | the contract section's `profile`, `admitted` and `refused` | gate 1 and the handback's admission tests |
| A join and a leaf over the joined row under a partial call | [spec/10 §5.7](../../spec/10-validation-and-polarity.md#57-parallel-iteration-under-partial-validation), FC10b `join keys` and FC10b `join leaves` | [`PartialJoinGroupLocks`](../../A12Kernel/Reference/Dm/PartialJoinGroupLocks.lean) |
| A group list's, side list's, count's and star's reading | the section's `admitted`, with [spec/10 §5.4](../../spec/10-validation-and-polarity.md#54-the-extent-of-a-multi-cell-operand), [§5.6](../../spec/10-validation-and-polarity.md#56-group-presence-and-group-counts), [spec/14's partial extent column](../../spec/14-operator-reference.md#partial-extent) and [spec/07 §2.4](../../spec/07-repetition-and-iteration.md#24-reading-the-joined-row) | the same |
| The leaves admitted | the full call's [FC3c keyed joins over group presence, group and field lists and counts](../MODEL-ANALYSIS-CONTRACT.md#fc3c-index-joins-lists) | the same |
| Separating controls | the [join-group forcing](../sources/fc10b-partial-probes.md#src-fc10b-join-groups-forcing) checkpoint | the same |

In short, the pointers deciding where this is shorter:
- A group list reads each side as `join leaves` reads its group presence, a matched side's from its key column, and combines them by `group relevance`, so `AtLeastOneGroupFilled` of both sides is true once the error side's presence is decided filled (`GAny`).
- `NumberOfFilledGroups` over both sides takes the `group-count walk`: decided only where the call gives each side `FULL` relevance, UNKNOWN under `noST` even for a match and even against `>= 1` (`GCntGe`).
- A side operand of a field list stands for each field directly in the side, its key included, read per slot: under `noST` a match's filled key decides `AtLeastOneFieldFilled` of the partner (`FSideAnyS`) and an unmatched row's covered empty key decides `AllFieldsFilled` of it false (`FSideAll`).
- `NumberOfFilledFields`, over a side or over fields, stays UNKNOWN while any operand cell is (`FSideCnt`), even where the decided cells bound the comparison (`FCntGe`, the reading `join leaves`' contract assumed).
- A `star` leaf ranges over every row of its side as an ordinary starred operand: `NumberOfFilledGroups` of it is UNKNOWN unless every declared row is wholly relevant, by a wildcard or by concrete rows naming every declared row, and `NumberOfFilledFields` under any concrete row that survives wildcard dominance, so `rows1`, naming one of two declared rows, leaves them UNKNOWN (`SGrpCnt`, `SGrpOwn`, `SFldCnt`), while `AtLeastOneGroupFilled`, by `group relevance` over every declared position, and `AtLeastOneFieldFilled`, per slot, are decided true by a covered filled row (`SGrpAny`, `SFldAny`, `SFldOwn`).
- Measured: only the 17 controls' shapes, as the contract's `measured` states; every other admitted call is assumed alike, **unverified**.

## Responsibilities

- **a12-dmkits** admits and encodes each leaf the contract's `admitted` lists, in a joining rule `test-data-v71` would admit but for these leaves, under spec/10 §5.4, §5.6 and §5.7; how it represents them is its choice. Where its interpreter's account differs from the captures, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Admission.** A partial call is newly admitted exactly when its model's full call is admitted, its joining rules' leaves are those `admitted` lists or `test-data-v71`'s, and the rest is admitted by the profiles the contract's `profile` names. A partial call `test-data-v71` refuses only for such a leaf answers where no later check refuses it, and otherwise draws the first later refusal with its current detail; a refusal the admitting layer writes without a detail stays without one. Every other call keeps its `test-data-v71` refusal, feature, detail and place in the order; no token is added. Q1's partial calls, `model detect-dead-rules` with `--relevant`, share Q2's admission.
- **Profile and bytes.** `test-data-v72` replaces `test-data-v71`, which retires, and `test-data-v72-with-smt2` replaces `test-data-v71-with-smt2`. Should another request take either number first, this batch takes the next free numbers, as the section's `profile` states.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v72`;
    - every result's `contractRevision` and `computationContractRevision`, each reading the a12-kernel-lean revision the sending message pins, and the schema constants naming them; `reachabilityContractRevision` keeps its pin;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, the profile constant and descriptions in the result schemas, and the CLI's command descriptions, contracts and examples;
    - every Q1 or Q2 partial call newly admitted, now answered or drawing the first refusal later in the order.
  - `unchanged`: for every other input `test-data-v71` answers or refuses, Q3's included, every byte stays, apart from the `changed` places, run identity, and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
- **This repository** owns the semantics in `spec/` and the contract, and answers a semantic disagreement through the contract, never through a fixture. The captures change no spec clause, so no ledger entry rides with them.

## Acceptance gates

Models are named relative to `evidence/kernel-31.3.1/captures/` at the a12-kernel-lean revision the request is sent at. Each model of `fc10b-join-groups-forcing-2026-12-10/` is the `join leaves` forcing pair: a root `P` holding a String `V`, `ReqV` asking it filled, `OneD` firing while `V` is filled and no `Demand` row is, and repeatable `Demand` and `Supply` of capacity two keyed by a String `Dept`, each holding a Number `Head` and a String `W`. `Demand` declares `HeadReq`, firing at a keyed row without `Head`, and the joining rule `R`, `FieldFilled(Head) And (L)`, reporting on `../Head`, where `L` is a tautology built from the model's leaf class and its complement, a star's beside a tautology over the partner's `W`, so `R` fires wherever `L` is decided. A set deciding `L` therefore leaves no accepted document. No call takes `--callbacks`.

Relevant sets are written in `--relevant`'s spelling, `[0]` naming every repetition. Each holds `/P/V` beside:

| Name | Set beside `/P/V` |
|---|---|
| `all` | `/P/Demand[0]/Dept`, `/P/Demand[0]/Head`, `/P/Demand[0]/W`, `/P/Supply[0]/Dept`, `/P/Supply[0]/Head`, `/P/Supply[0]/W` |
| `groups` | `/P/Demand[0]`, `/P/Supply[0]` |
| `noSD`, `noST` | `/P/Demand[0]`, `/P/Supply[0]/Head`, `/P/Supply[0]/W`; `/P/Demand[0]`, `/P/Supply[0]/Dept` |
| `noDD`, `noDT` | `/P/Demand[0]/Head`, `/P/Demand[0]/W`, `/P/Supply[0]`; `/P/Demand[0]/Dept`, `/P/Supply[0]` |
| `rows1` | `/P/Demand[1]`, `/P/Supply[1]` |

The captures' requests write the same sets in the probe's spelling, `rows1` naming the root concretely there, which reads an entry without `reps` as every repetition, so gate 2 copies them verbatim.

1. **Controls.** For each of the 17 models, at the clock `2026-11-14T23:30:00.700Z`, `model generate-test-data` under both acceptance relations with each set its request names, with `--max-rows` at its default:
   - `all` and `groups` answer `solverReportedUnsatWithinBounds`, and in `GAny` and `FSideAny` also `noSD` and `noST`;
   - every other set answers `verifiedSat`.

   Each answer follows from the capture's rows: some listed document is accepted under each `verifiedSat` set and every listed document is rejected under each `solverReportedUnsatWithinBounds` set.

   Over the whole searched domain the second is derived by hand from measured behaviour: under `all` and `groups` each side is covered by a wildcard of each of its fields or named, so a `Demand` row with a clean key and `Head` decides `L`, matched or not, each star's extent and the partner's `W` among it, and `R` fires; in `GAny` and `FSideAny` under `noSD` and `noST` the error side is named and its row's presence (`GAny`) or filled `Head` (`FSideAny`) makes `AtLeastOneGroupFilled` or `AtLeastOneFieldFilled` of both sides true, so `R` fires whatever the partner.

   Otherwise a row with a key and no `Head` fires `HeadReq`, a covered key that is empty or duplicated draws `mandatoryField` or `uniqueIndex`, as the [join-key generated-check](../sources/fc10b-partial-probes.md#src-fc10b-join-keys-checks) captures measure, and with no filled `Demand` row `OneD` or `ReqV` fires. An answer other than `solverReportedUnsatWithinBounds` under those sets, or in the three Q1 calls expecting it, is reported with its witness or bounds, not failed; the answers the landed implementation returns are the baseline gate 4's mutants are judged against.

   Six Q1 calls, `model detect-dead-rules --rule /P/Demand/R --relevant`, each at the same clock and default bounds, a newly admitted Q1 partial call but for `FCntGe`'s, which `test-data-v71` already answers:
   - `GAll` with `noST` answers `verifiedSat`, its witness holding a `Demand` row with a clean key and `Head` matched by a `Supply` row, on which `R` fires;
   - `GCntGe` and `FCntGe` with `noST` answer `solverReportedUnsatWithinBounds`: the partner's `Head` and `W` are never covered, so `Supply` is never `FULL` and the partner's `Head` never decided;
   - `FSideAll` with `noST` answers `verifiedSat`, its witness holding a `Demand` row with a clean key and `Head` that no `Supply` row matches, on which `R` fires;
   - `SGrpAny` with `rows1` answers `verifiedSat`, its witness holding a first `Demand` row with a clean key and `Head` matched by a first `Supply` row, on which `R` fires;
   - `SGrpCnt` with `rows1` answers `solverReportedUnsatWithinBounds`: no set entry wildcards `Supply` or names its second declared row, so that row is never `FULL`.
2. **Witness agreement.** Every Q2 witness gate 1 returns, under either relation, is accepted by the model it answers under the interpreter's `validatePart` with its set and, through the existing `:adapter:kernelProbe` route observing `validatePart` with the capture request's `relevant` entries verbatim, under kernel 31.3.1 at the same clock, both engines agreeing (`enginesAgree`); each Q1 witness instead fires `R` under both.
3. **Interpreter agreement.** On the capture's 1,071 rows, the interpreter's full messages and its partial messages under the row's set equal the Kernel's in codes and multiplicity, generated findings included.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's admission or encoding and nowhere else, is killed by a gate-1 answer; a kill is any answer other than the expected one, a refusal, `replayRejected` and a failed run included:
   - Admission: a newly admitted call still refused: killed by each gate-1 call it refuses.
   - Encoding: a leaf class left undecided where the join and every operand are decided: killed by that model under `all`, then an answer other than `solverReportedUnsatWithinBounds`.
   - Encoding: a group list left UNKNOWN while one side is UNKNOWN though the other decides it: killed by `GAny` under `noSD`, then an answer other than `solverReportedUnsatWithinBounds`.
   - Encoding: a group list's partner presence decided only where the partner is `FULL`: killed by `GAll`'s Q1 call, then `solverReportedUnsatWithinBounds`.
   - Encoding: `NumberOfFilledGroups` over both sides decided from the two presences, without `FULL` sides: killed by `GCntGe`'s Q1 call, then `verifiedSat`.
   - Encoding: `NumberOfFilledFields` decided once its decided cells bound the comparison, a regression of `test-data-v71`'s count encoding: killed by `FCntGe`'s Q1 call, then `verifiedSat`.
   - Encoding: a side's field list decided only where every field of the side is covered: killed by `FSideAll`'s Q1 call, then `solverReportedUnsatWithinBounds`.
   - Encoding: a starred count decided under concrete rows covering every held row but not every declared row: killed by `SGrpCnt`'s Q1 call, then `verifiedSat`.
   - Encoding: a starred `AtLeastOneGroupFilled` decided only under a wildcard of its side: killed by `SGrpAny`'s Q1 call, then `solverReportedUnsatWithinBounds`.

   No gate-1 answer separates these, and gate 2 catches a mutant here only if it changes a witness; the handback names an encoding or admission test of each, with a refused and an admitted input where it is admission:
   - each admitted shape the controls do not measure: `MoreThanOneFieldFilled`, `NotExactlyOneFieldFilled` and `FieldsNotCollectivelyFilled` over a side, a field list over one side beside a field, `NoGroupFilled` or `AtLeastOneGroupFilled` of the error side alone, `AtLeastOneGroupFilled` of the starred error side, and a starred `NumberOfFilledGroups` of the partner under concrete rows naming every declared row, decided by the walk;
   - a side operand over an unmatched side under each list class, and a `star` leaf where the partner is unmatched;
   - each shape the contract's first `refused` bullet names, with its `test-data-v71` refusal.

## Handback

One message naming:

- the landing revision and the one command that runs gates 1 to 4;
- each gate's outcome with counts, waived runs listed apart, the Q1 answers, and the mutation kill table with the tests gate 4 names;
- each input whose answer an interpreter correction changes, with its correction;
- any default taken where the contract left a choice open, and any answer that differs from gate 1's, with its witness or bounds.

At that revision every gate of Q2-P9, Q2-P10, Q2-P11, Q3 and each FC request the revision implements still passes, re-pinned only where this request's bytes reach it; a gate or test expecting a refusal for a newly admitted call moves to a shape `refused` keeps, and the handback lists each.

## Excluded

- The contract section's `refused` list: starred operands outside `star`, a star over two sides, starred lists beside other operands and group operands naming a group other than a side, which the full call refuses; every construct FC10b `join leaves` keeps refused outside `admitted`, comparing, `Length` and value-list leaves reading a field outside both sides among them.
- Computations and nested repetition under a partial call, FC10b's `computed` batch; multi-cell operands in repeatable-group rules other than the joining-rule leaves `join leaves` and this batch admit, its `rows` batch.
- Full calls of Q1 and Q2, and Q3, whose answers change only as `unchanged` allows; certified UNSAT.
