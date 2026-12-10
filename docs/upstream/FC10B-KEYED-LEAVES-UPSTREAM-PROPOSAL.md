# FC10b partial keyed reads inside function, list and quantifier calls in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the `keyed leaves` batch of item FC10b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), the first of the `iterated` family, drafted for a12-dmkits under the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Its entry profile is `test-data-v73`, FC10b `join stars`' exit, and its exit profile is `test-data-v74`. Four implementer dry runs reviewed it. The first two added net-new blockers in turn, the second where the first's fix left the request's own boundary behind, so under the review-convergence rule the slice was narrowed to the nominations and keys `test-data-v39` admits, leaving later keyed widenings' nominations and keys to the `keyed widenings` batch; the third found a relatively spelled path's admission undecided, and the fourth found no blocker. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, lets Q1's and Q2's operations answer a partial call over a model whose root rule holds a keyed read inside a function, list or quantifier call, under the profile `test-data-v74` that [FC10b partial keyed reads inside function, list and quantifier calls](../MODEL-ANALYSIS-CONTRACT.md#fc10b-keyed-leaves) defines. The full call admits these calls since [FC3c keyed value reads](../MODEL-ANALYSIS-CONTRACT.md#fc3c-keyed-values) and [keyed quantifiers](../MODEL-ANALYSIS-CONTRACT.md#fc3c-keyed-quantifiers); this batch admits them under a partial call, not a keyed read in another rule placement or a filter, nor a call shape, nomination or key a later keyed widening adds.

At `test-data-v69` each control's partial call but `LMax`'s refuses under `indexRoles` with no detail, while its full call is admitted, and `LMax`'s partial call answers ([keyed-leaf forcing](../sources/fc10b-partial-probes.md#src-fc10b-keyed-leaves-forcing)'s `q2`); the join requests `test-data-v70` to `test-data-v73` leave that refusal in place.

The work builds on the newest profile the requests before it land, at least `test-data-v73`. Everything those requests leave unchanged stays unchanged in meaning here: the relevant-set spelling, the encoder's rows and samples, the solver protocol, model check, value domains, acceptance relations, the world and the interpreter replay among them. The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| What is admitted, in which model, what stays refused and which refusal a newly unblocked call draws | the contract section's `profile`, `admitted` and `refused` | gate 1 and the handback's admission tests |
| A keyed read under a partial call | [spec/10 §5.5](../../spec/10-validation-and-polarity.md#55-a-selection-that-resolves-to-no-row), FC10b `keyed` and `kinds` | [`PartialKeyedKindLocks`](../../A12Kernel/Reference/Dm/PartialKeyedKindLocks.lean) |
| How each call reads it | the section's `reading`, with [spec/10 §5.3](../../spec/10-validation-and-polarity.md#53-reading-a-cell-under-a-relevant-set), [§5.4](../../spec/10-validation-and-polarity.md#54-the-extent-of-a-multi-cell-operand), [§5.6](../../spec/10-validation-and-polarity.md#56-group-presence-and-group-counts) and [spec/14's partial extent column](../../spec/14-operator-reference.md#partial-extent) | [`PartialKeyedLeafLocks`](../../A12Kernel/Reference/Dm/PartialKeyedLeafLocks.lean) |
| The calls admitted | the `functions`, `lists` and `quantifiers` of the contract's `admitted`, drawn from the full call's FC3c keyed value reads and keyed quantifiers | the same |
| Separating controls | the [keyed-leaf forcing](../sources/fc10b-partial-probes.md#src-fc10b-keyed-leaves-forcing) checkpoint | the same |

In short, the pointers deciding where this is shorter:
- A keyed read is one slot, decided where spec/10 §5.5 decides it: a match once the selected row's key and target are covered, a miss only under wildcards of the key column and the target, or the group.
- A function call (`Length`, `AddDays`, `Invalid(Date(…))`) is decided exactly where its keyed read is (`LLen`, `LDate`, `LInv`).
- `Sum`, `MinValue`, `MaxValue` and `NumberOfFilledFields` take `all-rows`, and operand-list `Max` reads its operands as scalars: each stays UNKNOWN while its keyed operand is (`LSum`, `LMax`, `LCnt`), even where a covered other operand already bounds the result (`LMax`, `LCnt`).
- `FirstFilledValue` takes `ordered prefix`: a covered filled operand before the keyed one decides it under every set (`LFfvM`), and a keyed operand first must be decided (`LFfv`).
- Field quantifiers read each keyed field per slot (`LQAny`, `LQAll`); a group quantifier reads the keyed group as filled on a match from the key column alone and as unfilled on a miss only under wildcards of the key column and of every field of the group, or the group (`LQGAny`).
- Measured: only the eleven controls' shapes, as the contract's `measured` states; every other admitted call is assumed alike, **unverified**.

## Responsibilities

- **a12-dmkits** admits and encodes each call the contract's `admitted` lists, in a root rule `test-data-v73` would admit under a partial call but for these calls, under spec/10 §5.3 to §5.6; how it represents them is its choice. Where its interpreter's account differs from the captures, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Admission.** A partial call is newly admitted exactly when its model's full call is admitted, its keyed reads stand in the forms `admitted` lists or `test-data-v73` admits, and the rest is admitted by the profiles the contract's `profile` names. A partial call `test-data-v73` refuses only for such a call answers where no later check refuses it, and otherwise draws the first later refusal with its current detail; a refusal the admitting layer writes without a detail stays without one. Every other call keeps its `test-data-v73` refusal, feature, detail and place in the order; no token is added. Q1's partial calls, `model detect-dead-rules` with `--relevant`, share Q2's admission.
- **Profile and bytes.** `test-data-v74` replaces `test-data-v73`, which retires, and `test-data-v74-with-smt2` replaces `test-data-v73-with-smt2`. Should another request take either number first, this batch takes the next free numbers, as the section's `profile` states.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v74`;
    - every result's `contractRevision` and `computationContractRevision`, each reading the a12-kernel-lean revision the sending message pins, and the schema constants naming them; `reachabilityContractRevision` keeps its pin;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, the profile constant and descriptions in the result schemas, and the CLI's command descriptions, contracts and examples;
    - every Q1 or Q2 partial call newly admitted, now answered or drawing the first refusal later in the order.
  - `unchanged`: for every other input `test-data-v73` answers or refuses, Q3's included, every byte stays, apart from the `changed` places, run identity, and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
- **This repository** owns the semantics in `spec/` and the contract, and answers a semantic disagreement through the contract, never through a fixture. The capture changes no spec clause, so no ledger entry rides with it.

## Acceptance gates

Models are named relative to `evidence/kernel-31.3.1/captures/fc10b-keyed-leaves-forcing-2026-12-10/` at the a12-kernel-lean revision the request is sent at. Each has a root `P` holding a String `V`, a Number `M`, a Date `W`, a fixed `F` holding a String `X`, and `Rows` of capacity two keyed by a String `K`, holding a Number `N`, a String `S`, a Date `D` and a Number `Mo` from 0 to 12. `ReqV`, `ReqM` and `ReqW` ask `V`, `M` and `W` filled.

One rule `R`, `FieldFilled(V) And (L)`, reports on `V`, `L` a tautology over one call holding `/P/Rows/… For "a"`, as the [checkpoint](../sources/fc10b-partial-probes.md#src-fc10b-keyed-leaves-forcing)'s `models` lists, so `R` fires wherever the call is decided. No call takes `--callbacks`.

Relevant sets are written in `--relevant`'s spelling, `[0]` naming every repetition. Each holds `/P/V`, `/P/M` and `/P/W` beside:

| Name | Set beside the root fields |
|---|---|
| `v` | nothing |
| `k` | `/P/Rows[0]/K` |
| `kn`, `ks` | `/P/Rows[0]/K`, `/P/Rows[0]/N`; `/P/Rows[0]/K`, `/P/Rows[0]/S` |
| `kt` | `/P/Rows[0]/K`, `/P/Rows[0]/N`, `/P/Rows[0]/S`, `/P/Rows[0]/D`, `/P/Rows[0]/Mo` |
| `g` | `/P/Rows[0]` |
| `r1`, `r12` | `/P/Rows[1]`; `/P/Rows[1]`, `/P/Rows[2]` |
| `vf`, `kf`, `ktf`, `gf` | `v`, `k`, `kt` and `g`, each beside `/P/F` |

The capture's requests name them in the probe's spelling, which reads an entry without `reps` as every repetition and names the root `1` in `r1` and `r12`; gate 2 copies them verbatim. `LQGAny` takes all twelve sets and every other model the first eight.

1. **Controls.** For each of the eleven models, at the clock `2026-11-14T23:30:00.700Z`, `model generate-test-data` under both acceptance relations with each of its sets, with `--max-rows` at its default:
   - `kt` and `g` answer `solverReportedUnsatWithinBounds` in every model but `LQGAny`;
   - so do `kn` in `LSum`, `LMax`, `LFfv` and `LCnt`, `ks` in `LLen`, every set in `LFfvM`, and `ktf` and `gf` in `LQGAny`;
   - every other set answers `verifiedSat`.

   `LMax`'s calls already answer at `test-data-v73`; a different answer there is reported with its witness or bounds and the correction it calls for, not failed.

   Each answer follows from the capture's rows: some listed document is accepted under each `verifiedSat` set and every listed document is rejected under each `solverReportedUnsatWithinBounds` set.

   Over the whole searched domain the second is derived by hand from measured behaviour. `V`, `M` and `W` are required and covered by every set, so a document leaving one empty fires its requiredness rule, and `L` is a tautology wherever its call is decided. A covered key that is empty or duplicated draws `mandatoryField` or `uniqueIndex`, as the [index forcing](../sources/fc10b-partial-probes.md#src-fc10b-index-forcing) and [kinds generated-check](../sources/fc10b-partial-probes.md#src-fc10b-kinds-checks) captures measure, and a wholly empty row draws `mandatoryField` at its covered empty key, derived from the key's requiredness and unmeasured under a partial call. Otherwise:
   - under `kt`, `g` and, for a call reading only `N` or only `S`, `kn` or `ks`, the key column and the read target are wildcarded, so the keyed read is decided, matched or not;
   - in `LFfvM` the covered filled `M` comes first, so the call is decided under every set;
   - in `LQGAny` under `ktf` and `gf` the keyed group is decided, matched or not, and `F` is covered.

   Six Q1 calls, `model detect-dead-rules --rule /P/R --relevant`, each at the same clock and default bounds:
   - `LMax`, `LCnt` and `LFfv` with `v` answer `solverReportedUnsatWithinBounds`: no `Rows` cell is covered, so the keyed read is never decided, and each call stays UNKNOWN while it is, whatever `M` holds;
   - `LLen` with `k` answers `solverReportedUnsatWithinBounds`: `S` is never covered and no target wildcard decides a miss, so the keyed read is never decided;
   - `LQAny` with `kn` answers `verifiedSat`, its witness holding a row keyed `a` with `N` filled, on which `R` fires;
   - `LQGAny` with `k` answers `verifiedSat`, its witness holding a row keyed `a`, on which `R` fires.

   An answer other than `solverReportedUnsatWithinBounds` under the sets that expect it, or in the four Q1 calls expecting it, is reported with its witness or bounds, not failed; the answers the landed implementation returns are the baseline gate 4's mutants are judged against.
2. **Witness agreement.** Every Q2 witness gate 1 returns, under either relation, is accepted by the model it answers under the interpreter's `validatePart` with its set and, through the existing `:adapter:kernelProbe` route observing `validatePart` with the capture request's `relevant` entries verbatim, under kernel 31.3.1 at the same clock, both engines agreeing (`enginesAgree`); each Q1 witness instead fires `R` under both.
3. **Interpreter agreement.** On the capture's 588 rows, the interpreter's full messages and its partial messages under the row's set equal the Kernel's in codes and multiplicity; these rows hold no generated finding, which the kinds generated-check captures cover.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's admission or encoding and nowhere else, is killed by a gate-1 answer; a kill is any answer other than the expected one, a refusal, `replayRejected` and a failed run included:
   - Admission: a newly admitted call still refused: killed by each gate-1 call it refuses.
   - Encoding: a function call decided from the key column without its target covered, on a match alone or on a miss too: killed by `LLen`'s Q1 call under `k`, then `verifiedSat`.
   - Encoding: an `all-rows` call, `NumberOfFilledFields` among them, decided from a bound its covered other operands fix: killed by `LCnt`'s Q1 call, then `verifiedSat`.
   - Encoding: operand-list `Max` decided from a bound its covered other operands fix: killed by `LMax`'s Q1 call, then `verifiedSat`.
   - Encoding: `FirstFilledValue` decided by a filled operand after an undecided keyed one: killed by `LFfv`'s Q1 call, then `verifiedSat`.
   - Encoding: `FirstFilledValue` left undecided by an undecided keyed operand after a covered filled one: killed by `LFfvM` under `v`, then `verifiedSat`.
   - Encoding: a field quantifier decided only where every keyed slot is: killed by `LQAny`'s Q1 call, then `solverReportedUnsatWithinBounds`.
   - Encoding: a keyed group's presence on a match decided only with its fields covered: killed by `LQGAny`'s Q1 call under `k`, then `solverReportedUnsatWithinBounds`.
   - Encoding: a keyed group's miss decided from the key column alone: killed by `LQGAny` under `kf`, then `solverReportedUnsatWithinBounds`.

   No gate-1 answer separates these, and gate 2 catches a mutant here only if it changes a witness; the handback names an encoding or admission test of each, with a refused and an admitted input where it is admission:
   - each admitted call the controls do not measure, including the other functions, `MinValue` and `MaxValue`, `AllFieldsFilled` of a keyed group, the other group quantifiers and a field key;
   - an admitted call over a nomination of each key kind `test-data-v39` admits it over, and a relatively spelled keyed path, admitted as its absolute spelling;
   - a call over a nomination, placement or key `test-data-v39` does not admit it over, with its `test-data-v73` refusal, among them a second Date, Time or DateTime nomination and a temporal field key such as a DateTime key over a Date index;
   - each shape the contract's first two `refused` bullets name, with its `test-data-v73` refusal.

## Handback

One message naming:

- the landing revision and the one command that runs gates 1 to 4;
- each gate's outcome with counts, waived runs listed apart, the Q1 answers, and the mutation kill table with the tests gate 4 names;
- each input whose answer an interpreter correction changes, with its correction;
- any default taken where the contract left a choice open, and any answer that differs from gate 1's, with its witness or bounds.

At that revision every gate of Q2-P9, Q2-P10, Q2-P11, Q3 and each FC request the revision implements still passes, re-pinned only where this request's bytes reach it; a gate or test expecting a refusal for a newly admitted call moves to a shape `refused` keeps, and the handback lists each.

## Excluded

- The contract section's `refused` list: a keyed read in a rule declared in or reporting on a field of a repeatable group, in a filter or over a nested group, a keyed group counted or aggregated, a semantic-index read, `DateRangesOverlap` and `AtLeastOneDateRangeOverlaps`, and the call shapes, nominations and keys later keyed widenings add; every construct FC10b `join stars`' `refused` lists that `admitted` does not list.
- Keyed reads in rules of a repeatable group and in filters, FC10b's `keyed rows` batch; the later keyed widenings, its `keyed widenings` batch; multi-cell operands in repeatable-group rules, its `rows` batch; computations and nested repetition, its `computed` batch.
- Full calls of Q1 and Q2, and Q3, whose answers change only as `unchanged` allows; certified UNSAT.
