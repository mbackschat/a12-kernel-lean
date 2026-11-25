# FC9b: computations over Custom fields and `Valid` and `Invalid` in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, item FC9b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, retires the `customFieldInComputation` refusal of the test data generator's operations, `model generate-test-data`, `model detect-contradictions` and its `--field` option, and `model detect-dead-rules`, as [FC9b](../MODEL-ANALYSIS-CONTRACT.md#fc9b-callbacks-in-computations) bounds it: a model whose computation reads or writes a Custom field, its target included, or holds `Valid` or `Invalid` naming a type, is answered under the declared callback registry FC9's request introduced, `--callbacks`, instead of refused with the detail `computation <path>`. The profile is the next version after the one the starting revision answers, which this request names `test-data-vN` below.

The work starts from a revision that lands every request sent before this one. Everything those requests leave unchanged stays unchanged in meaning here, the registry and its reading, the encoder's rows and samples, the solver protocol, model check, value domains, acceptance relations and the interpreter replay among them.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| A computation in Q2 as its generated rule, one removable constraint named by its element path | [FC1 `computations`](../MODEL-ANALYSIS-CONTRACT.md#fc1-computations), [spec/09 §6](../../spec/09-computations.md#6-the-implicit-validation-rule-precisely) | [`ComputedSampleControlLocks`](../../A12Kernel/Reference/Dm/ComputedSampleControlLocks.lean) |
| A Custom field's formal check under its registered type, and `Valid` and `Invalid` over a named type, an undeclared one failing the call when reached | [FC9](../MODEL-ANALYSIS-CONTRACT.md#fc9-callbacks), [spec/06 A.3](../../spec/06-strings-and-enumerations.md#a3-custom-field-type-validation), [spec/05 §3.7](../../spec/05-dates-and-time.md#37-valid-and-invalid-over-a-named-type) | [`CallbackControlLocks`](../../A12Kernel/Reference/Dm/CallbackControlLocks.lean) |
| Their composition in a generated rule | [FC9b](../MODEL-ANALYSIS-CONTRACT.md#fc9b-callbacks-in-computations) | [`CustomComputationControlLocks`](../../A12Kernel/Reference/Dm/CustomComputationControlLocks.lean) |
| Controls | the [custom-computation capture](../sources/kernel-31-calibration-probes.md#src-fc9b-custom-computations) | the same |

In short:
- Full validation runs no computation; each computation acts as its generated rule, firing where its filled target disagrees with an operation whose precondition holds.
- A Custom target or operand outside its registered type draws the type's finding, so no accepted document holds one, and the generated rule adds no message beside it.
- `Valid` and `Invalid` in a computation's precondition read as in an authored rule; one naming a type the registry does not declare, reached with a filled operand, fails the call, which reports the computation's code.

The pointers decide where this summary is shorter.

## Responsibilities

- **a12-dmkits** encodes each generated rule over Custom fields and `Valid` and `Invalid` exactly as it encodes them in authored rules, so that the solver's model agrees with the interpreter's evaluation under the same registry; how it represents them is its choice. Where its account differs from the capture below, it is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Admission.** `customFieldInComputation` retires. Every other refusal stands as the starting revision draws it, a `CustomCondition` in a computation, which the model check refuses, among them. A construct the interpreter does not evaluate is refused under `interpreterSupport` with a detail naming it, and the handback lists every such construct.
- **Profile and bytes.** `test-data-vN` replaces its predecessor, which retires.
  - `changed`: results change only in these places: the `profile`, which reads `test-data-vN`; the generator result's and Q2-P9's explanation's `contractRevision`, which read the a12-kernel-lean revision the sending message pins; the schema constants naming them; the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals; and the token table of a12-dmkits' model-analysis specification, which drops `customFieldInComputation` for the generator. Q2-P10's and Q2-P11's own contract-revision fields keep their pins, as does Q3's `computationContractRevision`.
  - `unchanged`: for every input the predecessor answers or refuses other than under `customFieldInComputation`, every byte stays, apart from run identity (the a12-dmkits and interpreter revisions, source state and solver version) and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction. A model the predecessor refused under `customFieldInComputation` is answered, or refused under the first token it still draws in the predecessor's order.
  - `fail-closed fixture`: Q2's fail-closed gate-4 fixture for `customFieldInComputation` retires.
- **This repository** owns the semantics in `spec/` and the contract in FC9b, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code. The capture changes no `spec/` clause, so no synchronization ledger entry rides on this request.

## Acceptance gates

Each control's registry is its request's `customFieldTypes` key, `{"Code": {"maxLength": 3, "pattern": "[a-z]+"}}`, written as the `--callbacks` file.

1. **Controls.** Run the nine control models of the [custom-computation capture](../../evidence/kernel-31.3.1/captures/fc9b-custom-computations-2026-11-25), at the clock `2026-11-14T23:30:00.700Z`, through the table's two operations under both acceptance relations:

   | Model | `model generate-test-data` | `model detect-contradictions` |
   |---|---|---|
   | `CbCopy`, `CbRead`, `CbValid`, `CbInvalid` | `verifiedSat`, its witness judged by gate 2 | no contradiction |
   | `CbCopyU` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/ReqS`, `/P/ReqCT` and `/P/RU` and the computation `/P/CTc` |
   | `CbReadU` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/ReqC`, `/P/ReqST` and `/P/RU` and the computation `/P/STc` |
   | `CbValidU` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/ReqS`, `/P/ReqN`, `/P/R2` and `/P/RL` and the computation `/P/Nv` |
   | `CbInvalidU` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/ReqS`, `/P/ReqM`, `/P/R2` and `/P/RU` and the computation `/P/Mi` |
   | `CbUnreg` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/ReqS` and `/P/ReqK` and the computation `/P/Ku` |

   Each single-removal model of the capture answers `verifiedSat` under `model generate-test-data` under both relations, and each explanation's irreducibility is verified on the generator's own reduced models. `CbCopy`'s witness holds `S` and `CT` equal and matching `[a-z]{1,3}`; `CbRead`'s holds `C` and `ST` equal and matching it; `CbValid`'s holds `N` 2 and an `S` not matching it; `CbInvalid`'s holds `M` 2 and an `S` matching it. Each `callbacks` member's `registrySha256` is its registry file's; `CbUnreg`'s and its removal models' `unregistered` lists `fieldType Nope`, and every other model's list is empty.

   Each "no" holds over every document, not only the captured ones: `CbCopyU`'s `RU` keeps only an `S` of capitals, which as `CT` the lower-case type rejects; `CbReadU`'s keeps only an `ST` of capitals, whose operand `C` the type rejects; `CbValidU`'s `RL` keeps only one lower-case letter, so `Valid` holds and the generated rule wants `N` 1 where `R2` wants 2; `CbInvalidU`'s `RU` keeps only capitals, so `Invalid` holds with the same clash; `CbUnreg` reaches the undeclared type wherever `S` and `K` are filled.
2. **Witness agreement.** Every witness gate 1 returns is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route with the same registry as the request's `customFieldTypes`, under kernel 31.3.1 at the same clock, both strategies agreeing, by `validateFull` alone. This includes the single-removal models' witnesses.
3. **Evaluation.** Read the capture from this repository at the pinned revision. On every one of its 462 rows, under each request's registry, the interpreter's message codes and multiplicity equal the Kernel's.
4. **Seeded mutations** (distinct from Q2's fail-closed fixtures). One mutant at each named seam, planted in the generator's encoding, is killed by a control answer. A kill is any answer other than the expected one, a changed witness value and `replayRejected` included. The list is closed: it is this gate's whole denominator.
   - The request's admission still refused: killed by every control.
   - A computed Custom target left unchecked by its type: killed by `CbCopyU`.
   - A Custom operand of a computation left unchecked by its type: killed by `CbReadU`.
   - The generated rule of a computation over a Custom field dropped: killed by `CbCopyU` and `CbReadU`.
   - `Valid` in a computation's precondition read as false: killed by `CbValidU`; read as true: by `CbValid`.
   - `Invalid` read as `Valid`: killed by `CbInvalidU` and by `CbInvalid`'s witness.
   - `Valid` naming an undeclared type read as false: killed by `CbUnreg`.

   Beyond the list, each assumed alike, **unverified**, as the contract's `measured` states: a Custom target or operand inside a repeatable group, a Custom read beside other operands, `FirstFilledValue` into a Custom target, more than one alternative or a common precondition, and a type with other bounds.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs this request's acceptance gates 1 to 4. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements. It reports:
- per control, each answer, its witness or explanation and its `callbacks` member, with the registry files the runner wrote;
- the mutation kill table;
- the list of constructs refused under `interpreterSupport`;
- the inputs an interpreter correction changed from their predecessor answer;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

Callback behaviours outside the declarative vocabulary; a `CustomCondition` in a computation, which the model check refuses; Q3's analysis of callbacks; every other refusal the predecessor keeps; the retained corpus's closure (FC12) and diagnostic classes that decide no answer (FC13); certified UNSAT.
