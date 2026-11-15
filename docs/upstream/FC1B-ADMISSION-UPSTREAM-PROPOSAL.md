# FC1b: authored rules, suppressed codes, Confirm targets and index models in a12-dmkits' computation-table analysis

> **Status:** temporary upstream proposal, the `admission` request of item FC1b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, widens Q3's `model analyze-computations` past the fragment FC1's `tables` request left, by four admissions that [FC1b `admission`](../PLAN.md#q2-full-coverage-programme) owns:
- **authored:** a model refused today only by Q3's model-level admission of its authored rules or of a temporal declaration, which Q3 judges more strictly than the generator's profile does;
- **suppressed:** a declaration with a suppression preamble, refused today as `suppressed error codes`;
- **confirm:** a Confirm target, computed by `True` or by a Confirm copy, refused today as `target kind`;
- **index:** a model whose index nominations `indexRoles` admits, refused today by Q3's model-level `indexRoles`.

Every other refusal stays as Q3 draws it at the starting revision, `nestedRepetition` included, which Q3 keeps although the generator's own admission of indexes and nested repetition is coupled at `68eef827ffea7894446538f0dfc6d078a6203835`.

The work builds on Q3 as the FC1 `tables` handback left it at `50746e62a7d7ee3c72b1b02b177559368278432c`, and on the generator as it stands at the revision the work starts from. Q3's five questions, the scan account, the derived-model replay and the result's layout stay unchanged in meaning except as below.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Which table, the questions, the searched documents, the result | [Q2-P12](../PLAN.md#q2-preparation-checklist) `table`, `question`, `operands`, `result`, and FC1 `tables` | [`ComputationTableControlLocks`](../../A12Kernel/Reference/Dm/ComputationTableControlLocks.lean), [`ComputationTableClassLocks`](../../A12Kernel/Reference/Dm/ComputationTableClassLocks.lean) |
| What is admitted, and why each admission is sound | [FC1b `admission`](../PLAN.md#q2-full-coverage-programme) | — |
| A suppressed calculation's outcome | [spec/09 §4.3](../../spec/09-computations.md#43-number-string-enumeration-and-custom-targets) | [`ComputationTableAdmissionLocks`](../../A12Kernel/Reference/Dm/ComputationTableAdmissionLocks.lean) |
| A Confirm target | [spec/09 §1.4](../../spec/09-computations.md#14-wrong-kind-constants-and-field-sources) | the same |
| An index's checks and a compute call's read of a key | [spec/03 §B.4](../../spec/03-empty-and-required.md#b4-the-index-fields-auto-generated-checks--mandatory-and-unique), [SPEC-2026-11-14-04](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-14-04) | the same |
| Controls | [table-admission checkpoint](../sources/kernel-31-calibration-probes.md#src-fc1b-table-admission) | the same |

In short:
- An authored rule constrains no table, and Q3's replay runs computations only, so Q3 stops judging authored rules by the profile's operator, shape and interpreter-support checks. It judges declarations as the generator's profile does, so a temporal declaration no table reads is admitted, while a table reading a temporal field keeps its `temporal field` refusal. The Kernel model check stays.
- A suppressed scale class reaches the no-fit branch where the result's scale exceeds the target's, a rejected attempt. A suppressed Enumeration class stores a produced text that spells a declared token, rejects any other text, and leaves no value on an empty one. A rejected attempt is poison to its readers. A declaration suppressing the scale class beside a tolerance band stays refused: whether the band reaches the no-fit branch is unmeasured.
- A Confirm target holds `true` where its table selects `True` or a `true` Confirm source, and no value otherwise. An unset Confirm is unfilled and compares as `False` ([spec/03 §A.1](../../spec/03-empty-and-required.md#a1-the-per-kind-default)), so `[C] != True` holds on it.
- Q3's searched documents hold every index's generated checks, as Q2-P11's do: an instantiated row's key is filled and unique, and a fixed nomination's key is filled wherever its group holds content.
- A compute call judges a fixed nomination's content only through fields its computations reference. That gate counts no more stored content than validation's, so within the searched documents a key read is filled wherever either check would fire; outside them the gate decides the interpreter's outcome. A computed field inside a nominating group, a replay probe included, is unmeasured, so a target whose table, or a table it reads transitively, has its target or a declaration inside a nominating group stays refused under `computationConstruct`.

The pointers decide where this summary is shorter.

## Responsibilities

- **Admission.**
  - A target outside the widened fragment keeps the `computationConstruct` refusal, its detail naming the target and the refused construct, as today.
  - A model Q3's model-level admission refuses for a reason other than these four keeps its refusal.
  - A construct the interpreter does not evaluate in a computation is refused as Q3 draws it today, and the handback lists each such construct.
  - A computed index key needs no refusal of its own: the Kernel model check refuses it (`MVK_ERROR_INDEX_AS_CALCULATED_FIELD`).
- **a12-dmkits** encodes the questions over the widened account and replays each witness, as for Q3. Where its interpreter's account differs from the capture below, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **This repository** owns the semantics in `spec/` and the contract in FC1b, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Versioned bytes of a result

Q3's `computationContractRevision`, and the schema constant naming it, read the a12-kernel-lean revision the sending message pins. A newly admitted target's result has Q3's per-target layout. Nothing else changes, the generator's own results and their `profile` included.

## Acceptance gates

1. **Controls.** For the retained models [`QAdmit.json`](../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/QAdmit.json) and [`QIndex.json`](../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15/QIndex.json), each target answers as the table states, "yes" being `verifiedSat` and "no" `solverReportedUnsatWithinBounds`. The lock judges the captured documents, which hold a witness for every "yes". For `QIndex` it judges those carrying no index finding. The documents cover each operand at every class the tables separate: `A` is bounded and captured at every value, `S` unfilled, at each declared token and at another text, `C0` unset and `true`, and each key unfilled, at each token and duplicated. Each target lies in the root `Probe` but `RTT`, at `/Probe/R/RTT`.

   | Target | `guarded` | `selected(1)`, `selected(2)` | `overlap(1, 2)` | `gap` | `aborts` |
   |---|---|---|---|---|---|
   | `AuthT` | yes | yes, yes | no | yes | no |
   | `SupReadT` | yes | yes, yes | no | no | yes |
   | `EnReadT` | yes | yes, yes | no | yes | yes |
   | `CfReadT` | yes | yes, yes | no | no | no |
   | `Cf` | yes | yes, yes | no | yes | no |
   | `CfNeT` | yes | yes, yes | no | no | no |
   | `CopyReadT` | yes | yes, yes | no | no | no |
   | `NTT` | yes | yes, yes | no | yes | no |
   | `RTT`, in `R` | yes | yes, yes | no | no | no |

   The models' probe targets (`XGuard`, `XAlt<i>`, their status probes `…S`, `SupN`, `En` and `CfCopy`) are admitted targets too; their answers are not gated.
2. **Witness agreement.** Every witness of gate 1 shows its claim under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `compute`, under kernel 31.3.1, both strategies agreeing.
3. **Interpreter agreement.** The interpreter's computed outcomes and formal-error channel equal the Kernel's on every row of the [capture](../../evidence/kernel-31.3.1/captures/fc1b-table-admission-2026-11-15)'s fifteen models, and its validation codes on `QIndex`'s, each read from this repository at the pinned revision. Equality is required; the ledger's per-row record of a differing account does not suffice here. For the table-admission rows, the `GateDefault` and `GateDefaultKey` rows' compute-call staging of a default included, this is the acceptance of [SPEC-2026-11-14-04](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-14-04); its index-default capture's rows stay FC3b's.
4. **Seeded mutations.** Each mutant below is planted in the generator's admission or encoding, with the replay unchanged, and is killed by a control answer. A kill is any answer other than the expected one, a refusal and `replayRejected` included.
   - A model still refused for an authored rule the profile refuses: killed by `AuthT`.
   - A suppressed scale class computing the rounded value: killed by `SupReadT`'s `aborts`.
   - A suppressed Enumeration class storing an undeclared text, or leaving no value for it: killed by `EnReadT`'s `aborts`.
   - An unset computed Confirm encoded as a filled `false`: killed by `CfReadT`'s `gap`.
   - An unset Confirm compared as UNKNOWN rather than `False`: killed by `CfNeT`'s `gap`.
   - A Confirm copy of an unset source encoded as `true` or as a filled `false`: killed by `CopyReadT`'s `gap` or `selected(2)`.
   - The index's generated checks left out of the searched documents: killed by `RTT`'s `gap`, a witness at an empty row key that the replay rejects, or by its `aborts`, depending on how the encoding reads an unchecked key.
   - A fixed nomination's key required whatever its group holds: killed by `NTT`'s `gap`.

   One seam changes no control's answer: a compute call judging a fixed nomination's content over every cell of its group, since within the searched documents the key is filled wherever the group holds content. Gate 3's `Gate` rows judge the interpreter on it. For the encoder it stays unguarded, and the handback states how the encoding reads a key.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs gates 1 to 4. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, Q3's re-pinned to this request's contract revision. It reports:
- per control target, each answer and its witness;
- the mutation kill table;
- the list of constructs refused for want of interpreter support;
- per SPEC entry of gate 3, the interpreter's agreement or correction;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

The rest of [FC1b](../PLAN.md#q2-full-coverage-programme): tables over dates and times, a table placed in a nominating group, suppression beside a tolerance band, declarations and reads across row scopes, joins and row-ranging aggregates, the group reads the replay disturbs, Custom targets, and constructs the profile refuses in a table's own preconditions and operations. Also excluded: a model declaring an index default, which `indexRoles` refuses until FC3b, keyed and semantic-index reads (FC3c), documents holding formally invalid values or leaving a required cell empty, a computed field's stored value, partial validation, and certified UNSAT.
