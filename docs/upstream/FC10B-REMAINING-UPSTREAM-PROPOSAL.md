# FC10b partial joins, computations, structure and custom conditions in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the `parallel`, `computations`, `structure` and `custom` requests of item FC10b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), merged into one, drafted for a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Undry-run: its dry run follows the [FC10b `keyed` request](../MODEL-ANALYSIS-CONTRACT.md#fc10b-keyed)'s, whose index admission it builds on. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, lets Q1's and Q2's operations answer a partial call over a model holding a keyed join between two repeatable siblings, a Number computation, a rule reporting on the root, a requiredness relative to a fixed parent, `CurrentRepetition` of the root or a declarative `CustomCondition`, in the shapes [FC10b partial joins, computations, structure and custom conditions](../MODEL-ANALYSIS-CONTRACT.md#fc10b-remaining) admits, under a new profile `test-data-v44`. Every other construct FC10 and FC10b refuse keeps `partialOutsideFragment`, as the contract's `refused` lists.

The work builds on the newest profile the requests before it land, at least [FC10b `keyed`](../MODEL-ANALYSIS-CONTRACT.md#fc10b-keyed)'s `test-data-v35`, whose index admission the joins use, and FC10b `extents`' group count, which two controls use; should another request take this number first, it takes the next free number, as the `Profile and bytes` paragraph states. Everything those requests leave unchanged stays unchanged in meaning here.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| What is admitted, what stays refused, wire and constraints | [FC10b partial joins, computations, structure and custom conditions](../MODEL-ANALYSIS-CONTRACT.md#fc10b-remaining) | gate 1 and the handback's admission tests |
| A keyed join under a partial call | [spec/10 §5.7](../../spec/10-validation-and-polarity.md#57-parallel-iteration-under-partial-validation) | [`PartialParallelControlLocks`](../../A12Kernel/Reference/Dm/PartialParallelControlLocks.lean) |
| A computation's generated rule under a partial call | [spec/09 §1](../../spec/09-computations.md#1-the-ground-rules) | [`PartialComputationControlLocks`](../../A12Kernel/Reference/Dm/PartialComputationControlLocks.lean) |
| A root target, a relative requiredness and the root's repetition | [spec/10 §5.2](../../spec/10-validation-and-polarity.md#52-which-rules-run-and-where) and §5.3, [spec/03 B.1](../../spec/03-empty-and-required.md#b1-the-generated-rule-precisely) | [`PartialStructureControlLocks`](../../A12Kernel/Reference/Dm/PartialStructureControlLocks.lean) |
| A custom condition | [spec/11 B.3](../../spec/11-messages-and-custom.md#b3-the-invocation) | [`PartialCustomControlLocks`](../../A12Kernel/Reference/Dm/PartialCustomControlLocks.lean) |
| Separating controls | the four [forcing checkpoints](../sources/fc10b-partial-probes.md#src-fc10b-parallel-forcing), beside the parallel, computation, structure and custom checkpoints | the same |

In short, the pointers deciding where this is shorter:
- A join takes the partner's keys from covered index cells only; an unmatched side is decided only under wildcards of its key column and target, or the group.
- A generated computation rule runs as an authored rule over its target and operands, so it is decided only where all of them are covered, a `Sum`'s star taking its all-rows extent.
- A partial call reports no rule on the root; a relative requirement fires only where its parent's content is covered beside the field; `CurrentRepetition(/P)` reads 1.
- A declarative callback reads cells covered or not, so its rule is decided wherever its error field is covered.
- Measured: only the nine captures' shapes, as the contract's `measured` states; every other admitted call is assumed alike, **unverified**.

## Responsibilities

- **a12-dmkits** encodes each admitted construct over the call's set under the cited sections; how it represents them is its choice. Where its interpreter's account differs from the captures, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Admission.** `partialOutsideFragment` stays for every model and rule the contract's `refused` keeps, its detail the one `test-data-v43`'s mechanism writes, in its order, for the first construct it still refuses; no token is added. A call is newly admitted exactly when its model's constructs are those the contract's `admitted` lists and the rest is in FC10's `fragment`, FC10b `extents`' `operands` and FC10b `keyed`'s `admitted`.
- **Profile and bytes.** `test-data-v44` replaces `test-data-v43`, which retires, and `test-data-v44-with-smt2` replaces `test-data-v43-with-smt2`. Should another request take this number first, this request takes the next free number as the contract's `numbering` states: every `test-data-v43` in this file, the comparison base in `unchanged` included, then reads the profile this one builds on, and every `test-data-v44` the next free number.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v44`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - every Q1 or Q2 partial call over a newly admitted model, which `test-data-v43` refuses under `partialOutsideFragment`, now answered;
    - a partial call over a model still refused whose `test-data-v43` detail names a newly admitted construct, which now names the first construct still refused; a model a refusal earlier in the order answers keeps it.

    Q3's results, and Q1's other than those the bullets above change, change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Q2-P11's own contract-revision field keeps its pin, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v43` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: [SPEC-2026-11-25-12](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-25-12) and [SPEC-2026-11-25-13](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-25-13), both pending: spec/10 §5.2's root target and the root's repetition under a partial call, spec/11 B.3's callback over uncovered cells and spec/09 §1's generated rule under a partial call. Gate 3 requires the interpreter's agreement on their captures' rows; the handback states whether it agreed or was corrected, and each entry's disposition follows it.
- **This repository** owns the semantics in `spec/` and the contract, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

Relevant sets are written in `--relevant`'s spelling, as [FC10](../MODEL-ANALYSIS-CONTRACT.md#fc10-partial-validation)'s gates write them; each capture's request names each set's paths, the row-name suffix naming the set, and the table abbreviates them so:

| Model | Sets |
|---|---|
| `PFJoinIn` | `all`: `/P/V` and every field of `Demand` and `Supply`; `groups`: `/P/V`, `/P/Demand`, `/P/Supply`; `noSD`, `noSH`: `/P/V`, `/P/Demand` and `/P/Supply/Head` or `/P/Supply/Dept`; `noDD`: `/P/V`, `/P/Demand/Head`, `/P/Supply` |
| `PCScalar` | `abt`: `/P/A`, `/P/B`, `/P/T`; `at`: `/P/A`, `/P/T`; `root`: `/P` |
| `PCSum` | `tw`: `/P/T`, `/P/R/X`; `group`: `/P/T`, `/P/R`; `tc`: `/P/T` and `/P/R/X` at each of the three rows concretely; `t`: `/P/T` |
| `PCRow` | `root`: `/P`; `w`: `/P/A`, `/P/R/X`, `/P/R/Y`, `/P/R/Z`; `noY`: `w` without `/P/R/Y` |
| `PRoot` | `p`: `/P`; `all`: `/P/Note`, `/P/Email`, `/P/Meta/Ref` |
| `PRel` | `fg`: `/P/A/F`, `/P/A/G`; `a`: `/P/A`; `f`: `/P/A/F` |
| `PCur` | `x`: `/P/X`; `p`: `/P`; `y`: `/P/Y` |
| `PUAlways`, `PUWhenW` | `v`: `/P/V`; `vw`: `/P/V`, `/P/W`; `p`: `/P`; `w`: `/P/W` |

1. **Controls.** For the models of the four forcing captures, the [parallel](../../evidence/kernel-31.3.1/captures/fc10b-parallel-forcing-sibling-2026-11-30) one's `PFJoinIn`, the [computation](../../evidence/kernel-31.3.1/captures/fc10b-computation-forcing-2026-11-30), [structure](../../evidence/kernel-31.3.1/captures/fc10b-structure-forcing-2026-11-30) and [custom](../../evidence/kernel-31.3.1/captures/fc10b-custom-forcing-2026-11-30) ones', at the clock `2026-11-14T23:30:00.700Z`, `model generate-test-data` under both acceptance relations with each listed set, with `--max-rows` at its default, the custom controls under their requests' declared callbacks.

   | Model | `verifiedSat` | `solverReportedUnsatWithinBounds` |
   |---|---|---|
   | `PFJoinIn` | `noSD`, `noSH`, `noDD` | `all`, `groups` |
   | `PCScalar` | `at` | `abt`, `root` |
   | `PCSum` | `tc`, `t` | `tw`, `group` |
   | `PCRow` | `noY`, `root`, `w` | none |
   | `PRoot` | `p`, `all` | none |
   | `PRel` | `f` | `fg`, `a` |
   | `PCur` | `y` | `x`, `p` |
   | `PUAlways` | `w` | `v`, `p` |
   | `PUWhenW` | `v`, `w` | `vw`, `p` |

   Full validation rejects every document of each model but `PCRow`, which an empty `R` row satisfies, as the [empty-row checkpoint](../sources/fc10b-partial-probes.md#src-fc10b-pcrow-empty-row) measures. `PFJoinIn` asks a root `V`, a `Demand` row and its `Head`, and its joining rule `R`, declared in `Demand`, fires at a `Demand` row with `Head` wherever the partner's side is decided. `PCScalar`, `PCSum` and `PCRow` ask the target filled and forbid it equal to its operation, so only the generated rule's silence leaves a document, `PCRow` asking `A` and a row, which an empty row supplies without reaching its row rules. `PRoot` forbids every field and holds `sa`, `GroupNotFilled(..)` reporting on `P`; `PRel` asks `A/G` and forbids `A/F`, which is required relative to `A`; `PCur` asks `X` beside `FieldFilled(X) And CurrentRepetition(/P) == 1`; `PUAlways` asks `V` beside `FieldFilled(V) And CustomCondition Always`, and `PUWhenW` asks `V` and `W` beside `CustomCondition WhenW`.

   Each answer follows from the capture's rows: some listed document is accepted under each `verifiedSat` set, and every listed one is rejected under each `solverReportedUnsatWithinBounds` set, which each model's rules force over every document.
2. **Witness agreement.** Every witness gate 1 returns, under either relation, is accepted by the model it answers under the interpreter's `validatePart` with its set and, through the existing `:adapter:kernelProbe` route observing `validatePart` with the set's request spelling, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Interpreter agreement.** Read the nine captures' 301 rows from this repository at the pinned revision: the [parallel](../../evidence/kernel-31.3.1/captures/fc10b-partial-parallel-2026-11-25) capture's 13, the parallel forcing captures' 30 and 42, the [computation](../../evidence/kernel-31.3.1/captures/fc10b-partial-computations-2026-11-25) capture's 28 and its forcing capture's 82, the [structure](../../evidence/kernel-31.3.1/captures/fc10b-partial-structure-2026-11-25) capture's 23 and its forcing capture's 40, and the [custom](../../evidence/kernel-31.3.1/captures/fc10b-partial-custom-2026-11-25) capture's 15 and its forcing capture's 28. On each row, under the request's declared callbacks, the interpreter's full messages and its partial messages under the row's set equal the Kernel's in codes and multiplicity.
4. **Seeded mutations** (this request's gate 4, distinct from Q2's fail-closed fixtures). One mutant at each named seam, planted in the generator's admission or encoding and nowhere else, is killed by a gate-1 answer. A kill is any answer other than the expected one, a refusal, `replayRejected` and a failed run included. The interpreter's own seams are gate 3's.
   - Admission: a newly admitted call still refused: killed by every row.
   - Encoding: a joining rule not run under a partial call: killed by `PFJoinIn` under `all` and `groups`.
   - Encoding: an unmatched side decided without its key column, or without its target, covered: killed by `PFJoinIn` under `noSD` or `noSH`.
   - Encoding: a generated computation rule not run under a partial call: killed by `PCScalar` under `abt` and `PCSum` under `tw`.
   - Encoding: a `Sum`'s extent decided by every row named concretely: killed by `PCSum` under `tc`.
   - Encoding: a rule on the root run under a partial call: killed by `PRoot` under `p`.
   - Encoding: a relative requirement read as absolute: killed by `PRel` under `f`; a relative requirement never firing under a partial call: killed by `PRel` under `fg`.
   - Encoding: `CurrentRepetition(/P)` read as UNKNOWN under a partial call: killed by `PCur` under `x`.
   - Encoding: a custom condition read as UNKNOWN under a partial call: killed by `PUAlways` under `v`.

   No gate-1 answer need separate these, and gate 2 catches a mutant here only if it changes a witness; the handback names an encoding or admission test of each, with a refused and an admitted input where it is admission:
   - the join run without the error side's key column, a generated rule decided with an operand uncovered or with the target alone, and a relative requirement fired without its parent's content covered, each judged by gate 3's control rows;
   - a callback reading an uncovered cell as empty, which `PUWhenW` under `v` separates only by its witness, judged by gate 3's custom rows;
   - another capacity, operation, tolerance or callback, and a second such construct in one rule;
   - every shape the contract's `refused` keeps, with its detail, and a later refusal now answering one.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs gates 1 to 4. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, FC10's and FC10b `extents`' and `keyed`'s among them, each re-pinned only where this request's `changed` reaches it, or as the checkpoint cadence the programme rules for this request's group allows. A gate or test expecting `partialOutsideFragment` for a newly admitted call moves to a shape the contract's `refused` keeps, and the handback lists each. It reports:
- per gate 1 row: its answer and its witness or explanation;
- the mutation kill table, and the tests gate 4 names;
- each input whose answer an interpreter correction changes, with its correction, as `unchanged` requires;
- a public API change as an observation;
- any semantic disagreement as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

Everything the contract's `refused` keeps: other pair shapes and leaves, other computations and a compute call over a partial set, group targets below the root, relative requiredness elsewhere, `CurrentRepetition` of a repeatable group, other callbacks, custom conditions in computations and custom field types under a partial call; nested repetition under a partial call; certified UNSAT.
