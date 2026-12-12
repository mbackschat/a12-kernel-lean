# FC10b partial calls over custom-typed fields that are not keys in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the `custom types` batch of item FC10b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Its entry profile is `test-data-v82`, FC10b `computed aggregates`' exit, and its exit profile is `test-data-v83`. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, lets Q1's and Q2's operations answer a partial call over a model holding custom-typed fields that are not keys, under the profile `test-data-v83` that [FC10b partial calls over custom-typed fields that are not keys](../MODEL-ANALYSIS-CONTRACT.md#fc10b-custom-types) defines; the contract section's `admitted` decides the model. `test-data-v82`'s partial profile admits a custom-typed index key and refuses every other custom-typed field under `partialOutsideFragment` with `field` and its path. This batch admits a model whose every such field lies directly in a non-repeatable root or in a repeatable group of finite capacity directly below one, its type registered in the call's `--callbacks` registry or not.

A custom cell is judged as FC9 and FC9b judge it in a full call, at a covered cell only:
- A covered filled cell outside its registered type draws the type's finding.
- A covered filled cell of an unregistered type fails the call, which accepts no document.
- An uncovered cell is never looked up, and every read of one is already UNKNOWN.

So the encoding may keep the full call's domain on every cell, covered or not, as `test-data-v82` already keeps a built-in type's; that is the contract's default, and it changes no answer.

A model holding a custom field anywhere else stays refused, its refusal byte for byte, even when an admitted custom field precedes that field. Only a partial call `test-data-v82` refuses at a custom field over an admitted model changes. Every call `test-data-v82` answers, and every other model, keeps its `test-data-v82` answer or refusal, apart from `changed`'s places and listed interpreter corrections.

At `test-data-v82` the [FC10b corpus screen](../sources/inbound-test-data-generator.md#src-fc10b-corpus-screen) refuses these calls under `partialOutsideFragment` with `field` and the custom field's path, while each model's full call reaches search. That was measured at zero budget on 2026-12-12 at the `test-data-v82` landing `676651d6c01a45c6b76c4b72d254c5c28b5395fc`. The screen registers no callback, so every such type is unregistered there. The table gives six of them. Models are relative to `evidence/kernel-31.3.1/captures/` at the a12-kernel-lean revision the request is sent at, and each screen call names the field given:

| Capture | Model | Field | `test-data-v82` partial refusal | Predicted at `test-data-v83`, **unverified** |
|---|---|---|---|---|
| `fc10-partial-controls-2026-11-15` | `PUnreg` | `/P/V` | `field /P/S` | an uncovered unregistered `S`; answers |
| `fc10b-partial-custom-2026-11-25` | `UType` | `/P/S` | `field /P/S` | a covered `S` of a type the screen leaves unregistered; answers |
| `fc9-callback-controls-2026-11-15` | `CtUnreg` | `/P/S` | `field /P/S` | a covered unregistered `S`; answers |
| `fc9b-custom-computations-2026-11-25` | `CbCopyU` | `/P/S` | `field /P/CT` | an uncovered custom computation target; answers |
| `fc3c-keyed-kind-leaf-controls-2026-11-20` | `KLCustomA` | `/P/Z` | `field /P/Q` | a custom field in the root beside a custom key; answers |
| `fc3c-kind-controls-2026-11-20` | `CKCustom-without-Idx` | `/P/Z` | `field /P/R/K` | a custom field in a repeatable group below the root; answers |

The work builds on the newest profile the requests before it land, at least `test-data-v82`. Everything those requests leave unchanged stays unchanged in meaning here, among them:
- the relevant-set spelling, the encoder's rows and samples, and the solver protocol;
- model check, value domains and acceptance relations;
- the world, the callback registry and the interpreter replay.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Which model is admitted, what stays refused and which refusal a newly unblocked call draws | the contract section's `profile`, `admitted` and `refused` | gate 1 and the handback's admission tests |
| A custom cell under a partial call, an unregistered type's raise included | [spec/06 A.3](../../spec/06-strings-and-enumerations.md#a3-custom-field-type-validation), [spec/10 §2](../../spec/10-validation-and-polarity.md#2-severity-is-metadata) and the section's `reading`, [SPEC-2026-12-12-01](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-12-12-01) | [`PartialCustomTypeLocks`](../../A12Kernel/Reference/Dm/PartialCustomTypeLocks.lean) |
| Separating controls | the [custom types checkpoint](../sources/fc10b-partial-probes.md#src-fc10b-custom-types) | the lock |

In short, where the pointers decide:
- A registered type's pattern and the field's own declared `minLength` and `maxLength`, which the registry hands the validator, each reject only at a covered cell (`TLen` `short-s`, `lower-t`; silent under `short-v`); bounds declared in the registry entry itself are not measured. An empty cell rejects nothing (`empty-root`).
- A filled cell of an unregistered type fails the call exactly where it is covered, by name, wildcard, row or enclosing group (`TUnreg` `filled-s`, `filled-root`; `TRows` `fillU-u2`, `fillU-r2`). The call answers normally where the cell is not covered (`filled-v`, `fillU-u1`, `fillU-r1`).
- A computation's custom target or operand is judged where covered; the generated rule fires where both are covered (`TCopy` `badcopy-ct`, `diff-sct`; `TRead` `badread-c`, `diff-cst`).
- Measured: only the controls' shapes, as the contract's `measured` states; the rest of `admitted` is assumed alike, **unverified**.

## Responsibilities

- **a12-dmkits** admits and encodes the models the contract's `admitted` describes, under spec/06 A.3, spec/10 §2 and §5.3. How it represents them is its choice. Where its interpreter's account differs from the captures, the interpreter is corrected, every runner's interpreter pin moves to the corrected revision, and the handback names it.
- **Admission.** A partial call `test-data-v82` refuses at a custom-typed field, over a model `admitted` describes whose full call `test-data-v82` admits, is unblocked. It answers as `test-data-v82`'s admission check gives when run in its existing order with the model's custom fields no longer refused: an answer, or the first refusal later in that order, feature and detail included, as the contract's `unblocked` states. Every other call keeps its `test-data-v82` refusal, feature, detail and place in the order; no token is added. Q1's partial calls, `model detect-dead-rules` with `--relevant`, share Q2's admission.
- **Profile and bytes.** `test-data-v83` replaces `test-data-v82`, which retires, and `test-data-v83-with-smt2` replaces `test-data-v82-with-smt2`. Should another request take either number first, this batch takes the next free numbers and every `test-data-v82` here reads the profile it builds on, as the section's `profile` states.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v83`;
    - every result's `contractRevision` and `computationContractRevision`, each reading the a12-kernel-lean revision the sending message pins, and the schema constants naming them; `reachabilityContractRevision` keeps its pin;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, the profile constant and descriptions in the result schemas, and the CLI's command descriptions, contracts and examples;
    - every Q1 or Q2 partial call `test-data-v82` refuses at a custom-typed field, over a model `admitted` describes whose full call `test-data-v82` admits, now answered or drawing the first refusal later in the order.
  - `unchanged`: every other input `test-data-v82` answers or refuses, Q3's included, keeps every byte. The exceptions are the `changed` places, run identity, and an input whose answer changes because an interpreter or encoder correction this request requires reaches it; the handback lists each such input with its correction.
- **This repository** owns the semantics in `spec/` and the contract, rescreens the corpus at the landing, and answers a semantic disagreement through the contract, never through a fixture.

## Acceptance gates

Controls are named relative to `evidence/kernel-31.3.1/captures/fc10b-custom-types-2026-12-12/`; the checkpoint's `models` give each. Every message is of severity `ERROR`. Each forcing control is a non-repeatable root `P`:

| Model | Fields | Forbidding rules |
|---|---|---|
| `FUnreg` | required String `V`, required `S` of the unregistered `Nope` | none |
| `FPat` | String `V`, required `S` of `Code` | `FieldFilled(S) And [S] != "a"` on `S` |
| `FCopy` | required String `S` of at most five characters, required `CT` of `Code` written by the computation `cCT` as `[S]` | `FieldFilled(S) And [S] != "ab"` on `S` |

The registry file, given by `--callbacks <file>`, is `{"customFieldTypes": {"Code": {"pattern": "[A-Z]+"}}}`, declaring `Code` only; `callbacks.unregistered` in each result keeps listing every authored type the registry lacks, `Nope` included, whatever the set covers. Relevant sets, in `--relevant`'s spelling:

| Set | Fields |
|---|---|
| `v` | `/P/V` |
| `s` | `/P/S` |
| `ct` | `/P/CT` |
| `vs` | `/P/V` and `/P/S` |
| `sct` | `/P/S` and `/P/CT` |
| `root` | `/P` |

1. **Controls.** At the clock `2026-11-14T23:30:00.700Z`, default bounds and that registry, `model generate-test-data` under both acceptance relations with each set, 24 calls:

   | Model | `verifiedSat` | `solverReportedUnsatWithinBounds` |
   |---|---|---|
   | `FUnreg` | `v` | `s`, `vs`, `root` |
   | `FPat` | `v` | `s`, `vs`, `root` |
   | `FCopy` | `s`, `ct` | `sct`, `root` |

   Each `verifiedSat` answer follows from the capture's rows, some listed document inside the default domain accepted under that set: `FUnreg` `v-v`, `FPat` `sA-v`, `FCopy` `s-s` and `AB-ct`.

   Each `solverReportedUnsatWithinBounds` answer is derived by hand over the whole searched domain from measured behaviour. Under that set the custom cell is covered and required, so a document either leaves it empty, which the requirement rejects, or fills it:
   - `FUnreg`: a filled `S` fails the call.
   - `FPat`: an `S` other than `a` draws the rule, and `a` lies outside `Code`.
   - `FCopy` under `sct` and `root`: an `S` other than `ab` draws the rule. With `S` equal to `ab`, a `CT` other than `ab` draws `cCT`, and `CT` equal to `ab` lies outside `Code`.

   An answer other than gate 1's is reported with its witness or bounds, not failed. Gate 4 judges each mutant against the answers the landed implementation returns, not against this table.
2. **Witness agreement.** Every witness gate 1 returns, under either relation, is accepted by the model it answers. It is checked twice, both with the same registry, at the same clock, with the set spelled as the CLI parses it and a non-repeatable root's coordinate a wildcard:
   - under the interpreter's `validatePart` with its set;
   - through the existing `:adapter:kernelProbe` route observing `validatePart`, under kernel 31.3.1, both engines agreeing (`enginesAgree`).
3. **Interpreter agreement.** The interpreter's `validateFull` and `validatePart` agree with the checkpoint's 118 rows:
   - each row's messages by code, type, severity, field and pointer, the generated findings included, the captured message texts being redacted;
   - each raise, a covered filled cell of `Nope` failing the partial call and an uncovered one not; how the interpreter surfaces a failed call is a12-dmkits' choice, provided a caller can tell it from a message set.

   `test-data-v82`'s gate 3 still passes at the landing revision.
4. **Seeded mutations.** One mutant at each named seam, planted in the layer its bullet names and nowhere else, is killed by a gate-1 answer; a kill is any answer other than the landed baseline's, a refusal, `replayRejected` and a failed run included:
   - Admission: the newly admitted fields still refused: killed by every call.
   - Encoding: a covered cell of an unregistered type read as unconstrained text: killed by `FUnreg` under `s`.
   - Encoding: a registered type's acceptance dropped at a covered cell: killed by `FPat` under `s`.
   - Encoding: a custom computation target's generated rule dropped under a partial call: killed by `FCopy` under `sct`.

   No gate-1 answer separates the mutants below, and gate 2 catches one here only if it changes a witness; the handback names a test of each in the layer given:
   - Interpreter: `validatePart` failing on an uncovered filled cell of an unregistered type, judged by gate 3's `TUnreg` `filled-v` and `TRows` `fillU-r1`;
   - Interpreter: a registered rejection reported at an uncovered cell, judged by gate 3's `TLen` `short-v` and `TRows` `badS-s2`;
   - Encoding: the field's declared length bounds dropped at a covered cell, judged by a test asserting that the encoding admits no `S` shorter than three under `s` over `TLen`, the capture's `short-s` row being the oracle;
   - Admission: an admitted model the controls do not measure, the repeatable-group arm included, with the mutant refusing it: `CKCustom-without-Idx` over `/P/Z`, its custom `K` in a repeatable `R` below the root, and `KLCustomA` over `/P/Z`;
   - Admission: a model holding an admitted custom field in the root declared before a custom field in a fixed group below the root, keeping its `test-data-v82` refusal byte for byte, `field` with the root field's path, the handback naming the layer that writes it.

## Handback

One message naming:

- the landing revision and the one command that runs gates 1 to 4;
- each gate's outcome with counts, waived runs listed apart, the Q1 and Q2 answers, and the mutation kill table with the tests gate 4 names;
- each input whose answer an interpreter or encoder correction changes, with its correction;
- the six screen calls the request names, each with its `test-data-v83` answer or refusal;
- any default taken where the contract left a choice open, and any answer that differs from gate 1's, with its witness or bounds.

At that revision every gate of Q2-P9, Q2-P10, Q2-P11, Q3 and each FC request the revision implements still passes, re-pinned only where this request's bytes reach it. A gate or test expecting a refusal for a newly admitted call moves to a shape `refused` keeps, and the handback lists each.

## Prediction

This repository's acceptance rescreens the FC10b corpus screen at the landing. Its scratch rerun of the `test-data-v82` refusals with each custom type replaced by String predicts that 40 calls change, each refused at `test-data-v82` at a custom-typed field and reaching search at `test-data-v83`, and that no screen call draws a later refusal instead. A discrepancy is judged against the contract, not this prediction, which rests on a neutralized rerun this repository does not retain. The 40 calls, by capture relative to `evidence/kernel-31.3.1/captures/`:

- `fc10-partial-controls-2026-11-15`: `PUnreg`
- `fc10b-partial-custom-2026-11-25`: `UType`
- `fc3c-keyed-kind-leaf-controls-2026-11-20`: `KLCustomA`, `KLCustomA-without-A`, `KLCustomA-without-C`, `KLCustomA-without-PinN`, `KLCustomA-without-ZOff`, `KLCustomB`, `KLCustomB-without-B`, `KLCustomB-without-D`, `KLCustomB-without-PinQ`, `KLCustomB-without-ZOff`
- `fc3c-keyed-kind-leaves-2026-11-20`: `KLCustom`
- `fc3c-keyed-kinds-2026-11-20`: `KRCustom`
- `fc3c-kind-controls-2026-11-20`: `CKCustom-without-Idx`
- `fc9-callback-controls-2026-11-15`: `CtLenU`, `CtLenU-noFieldMax`, `CtLenU-noReqS`, `CtSat`, `CtUnreg`, `CtUnreg-noReqS`
- `fc9-callback-empty-2026-11-15`: `CtUnregEmpty`
- `fc9-callback-gates-2026-11-15`: `CtUnregGate`
- `fc9-callback-text-2026-11-15`: `CtCrlf`, `CtLf`, `CtWholeU`, `CtWholeU-noFieldMin`, `CtWholeU-noReqS`
- `fc9b-custom-computations-2026-11-25`: `CbCopy`, `CbCopyU`, `CbCopyU-noCTc`, `CbCopyU-noRU`, `CbCopyU-noReqCT`, `CbCopyU-noReqS`, `CbRead`, `CbReadU`, `CbReadU-noRU`, `CbReadU-noReqC`, `CbReadU-noReqST`, `CbReadU-noSTc`

## Excluded

- The contract section's `refused` list, `Valid` and `Invalid` under a partial call among them.
- FC10b's later batches: `fixed-group extents`, `keyed defaults` and the other `triage v82` candidates.
- Full calls of Q1 and Q2, and Q3, whose answers change only as `unchanged` allows; certified UNSAT.
