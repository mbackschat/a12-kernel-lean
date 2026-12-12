# FC10b partial extents through fixed groups in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the `fixed-group extents` batch of item FC10b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Its entry profile is `test-data-v83`, FC10b `custom types`' exit, and its exit profile is `test-data-v84`. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, lets Q1's and Q2's operations answer a partial call over a rule whose multi-cell operands read a repeatable group lying below fixed groups or holding fixed groups, under the profile `test-data-v84` that [FC10b partial extents through fixed groups](../MODEL-ANALYSIS-CONTRACT.md#fc10b-fixed-group-extents) defines; the contract section's `operands` decides the rule.

`test-data-v83`'s partial gate admits an extent group only directly below the rule's root and holding no group, and takes a starred field's extent group as the field's parent. This batch admits the same rules and operators, over one repeatable group `R` of finite capacity reached from the root through fixed groups and holding fixed groups but no repeatable group. The starred segment `R` stays the operand's repeatable level wherever the path continues below it.

Each operator keeps the extent predicate it already has over a group directly below the root, each fixed segment one more path segment covered by name, wildcard or an enclosing group:
- `NumberOfFilledGroups(R*)` decides only once every field below `R`, its fixed groups' included, is covered at every declared row, or `R` or an ancestor is named.
- An all-rows operand such as `NumberOfFilledFields(R*/N/W)` never decides under concretely named rows, though `N` is fixed.
- A fixed group above `R`, when named, covers `R` as an ancestor does.

Only a partial call `test-data-v83` refuses at a rule `operands` admits changes. Every call `test-data-v83` answers, and every other call, keeps its `test-data-v83` answer or refusal, apart from `changed`'s places and listed interpreter corrections.

At `test-data-v83` the [FC10b corpus screen](../sources/inbound-test-data-generator.md#src-fc10b-corpus-screen) refuses these calls under `partialOutsideFragment` with `rule` and the rule's path, while each model's full call reaches search. That was measured at zero budget on 2026-12-12 by this repository's rescreen at the `test-data-v83` landing `3d48e1af613146023a344f871d9190420ab65650`, [recorded with its acceptance](../sources/inbound-test-data-generator.md#src-inbound-2026-12-12c). The table gives six of them. Models are relative to `evidence/kernel-31.3.1/captures/` at the a12-kernel-lean revision the request is sent at, and each screen call names the field given:

| Capture | Model | Field | `test-data-v83` partial refusal | Shape |
|---|---|---|---|---|
| `fc3c-placement-controls-2026-11-19` | `CTwoNestM` | `/P/Z` | `rule /P/NeedW` | `NumberOfFilledFields(/P/R*/N/W)`, `R` holding a fixed `N` |
| `fc3c-second-2026-11-20` | `CTwoNestU` | `/P/Z` | `rule /P/Two` | `NumberOfFilledGroups(/P/R*)`, `R` holding a fixed `N` |
| `fc3c-placement-controls-2026-11-19` | `CDeepU` | `/P/Z` | `rule /P/Two` | `NumberOfFilledGroups(/P/F/R*)`, `R` below a fixed `F` |
| `fc3c-join-shapes-2026-12-02` | `JDeepU` | `/P/Z` | `rule /P/NeedV1` | `NumberOfFilledFields(/P/F/R1*/V)`, below a fixed `F` |
| `fc3c-depth-2026-11-20` | `CDUS` | `/P/Z` | `rule /P/NeedTwo` | `NumberOfFilledFields(/P/U*/F/N/K)`, two fixed levels inside `U` |
| `fc7-operator-shapes-2026-11-14` | `R_SOP` | `/P/T` | `rule /P/SopEq` | `SumOfProducts(Rows*/Amt, Rows*/Qty)`, `Rows` holding fixed groups |

The work builds on the newest profile the requests before it land, at least `test-data-v83`. Everything those requests leave unchanged stays unchanged in meaning here, among them:
- the relevant-set spelling, the encoder's rows and samples, and the solver protocol;
- model check, value domains and acceptance relations;
- the world, the callback registry and the interpreter replay.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Which rule is admitted, what stays refused and which refusal a newly unblocked call draws | the contract section's `profile`, `operands` and `refused` | gate 1 and the handback's admission tests |
| Each operator's extent through fixed segments | [spec/10 §5.4 and §5.6](../../spec/10-validation-and-polarity.md#54-the-extent-of-a-multi-cell-operand), [spec/14](../../spec/14-operator-reference.md#partial-extent), [SPEC-2026-12-12-02](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-12-12-02) | [`PartialFixedGroupExtentLocks`](../../A12Kernel/Reference/Dm/PartialFixedGroupExtentLocks.lean) |
| Separating controls | the [fixed-group extents checkpoint](../sources/fc10b-partial-probes.md#src-fc10b-fixed-group-extents) | the lock |

In short, where the pointers decide:
- All-rows `Sum` and `NumberOfFilledFields` decide under the field's or an enclosing group's wildcard, never under both rows named (`XSub` `full-rnw`, silent under `full-rnw12`; `XSub2` `full-uf`, silent under `full-k12`).
- Declared-slot `SumOfProducts` and numeric `NumberOfValueInFields` decide under both rows named (`XFix` `full-fr12`; `XOps` `full-rnw12`, `full-fqa12`).
- Per-slot `AtLeastOneFieldFilled` fires from one covered filled slot and `NoFieldFilled` needs every declared slot (`XOps` `full-rnw1`, `empty-rnw12`, silent under `empty-rnw1`).
- Ordered-prefix `FirstFilledValue` decides from a covered filled first row alone (`XFix` `full-fra1`, silent under `aE-fra1`; `XOps` `full-rnw1`).
- The group count needs every field below the counted group, its fixed groups' included (`XSub` `full-rabw`, silent under `full-rab`; `XSub2` `full-awk`, silent under `full-aw`; `XOps` `full-gscmw`, silent under `full-gsmw`).
- Measured: only the controls' shapes, as the contract's `measured` states; the rest of `operands` is assumed alike, **unverified**.

## Responsibilities

- **a12-dmkits** admits and encodes the rules the contract's `operands` describes, under spec/10 §5.4 and §5.6 and spec/14. How it represents them is its choice. Where its interpreter's account differs from the captures, the interpreter is corrected, every runner's interpreter pin moves to the corrected revision, and the handback names it.
- **Admission.** A partial call `test-data-v83` refuses at a rule `operands` admits is unblocked. It answers as `test-data-v83`'s admission check gives when run in its existing order with that rule no longer refused: an answer, or the first refusal later in that order, feature and detail included, as the contract's `unblocked` states. Every other call keeps its `test-data-v83` refusal, feature, detail and place in the order; no token is added. Q1's partial calls, `model detect-dead-rules` with `--relevant`, share Q2's admission.
- **Profile and bytes.** `test-data-v84` replaces `test-data-v83`, which retires, and `test-data-v84-with-smt2` replaces `test-data-v83-with-smt2`. Should another request take either number first, this batch takes the next free numbers and every `test-data-v83` here reads the profile it builds on, as the section's `profile` states.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v84`;
    - every result's `contractRevision` and `computationContractRevision`, each reading the a12-kernel-lean revision the sending message pins, and the schema constants naming them; `reachabilityContractRevision` keeps its pin;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, the profile constant and descriptions in the result schemas, and the CLI's command descriptions, contracts and examples;
    - every Q1 or Q2 partial call `test-data-v83` refuses at a rule `operands` admits, now answered or drawing the first refusal later in the order.
  - `unchanged`: every other input `test-data-v83` answers or refuses, Q3's included, keeps every byte. The exceptions are the `changed` places, run identity, and an input whose answer changes because an interpreter or encoder correction this request requires reaches it; the handback lists each such input with its correction.
- **This repository** owns the semantics in `spec/` and the contract, rescreens the corpus at the landing, and answers a semantic disagreement through the contract, never through a fixture.

## Acceptance gates

Controls are named relative to `evidence/kernel-31.3.1/captures/fc10b-fixed-group-extents-2026-12-12/`; the checkpoint's `models` give each. Every message is of severity `ERROR`. Each forcing control is a non-repeatable root `P` holding a required String `Z` and one rule on `Z`, `FieldFilled(Z) And <operand> >= 0`, true wherever the operand is decided; its repeatable `R` has capacity two and holds Numbers of scale 0:

| Model | Groups below `P` | Operand |
|---|---|---|
| `FSubFF` | `R` of `A`, `B` and a fixed `N` of `W` | `NumberOfFilledFields(R*/N/W)` |
| `FSubNG` | as `FSubFF` | `NumberOfFilledGroups(R*)` |
| `FFixFF` | a fixed `F` holding `R` of `A` and `B` | `NumberOfFilledFields(F/R*/A)` |
| `FFixNG` | as `FFixFF` | `NumberOfFilledGroups(F/R*)` |

Relevant sets, in `--relevant`'s spelling, each with `/P/Z`:

| Set | Beside `/P/Z` |
|---|---|
| `z` | nothing |
| `r` | `/P/R[*]` |
| `rn` | `/P/R[*]/N` |
| `rnw` | `/P/R[*]/N/W` |
| `ra` | `/P/R[*]/A` |
| `rab` | `/P/R[*]/A` and `/P/R[*]/B` |
| `rabw` | `/P/R[*]/A`, `/P/R[*]/B` and `/P/R[*]/N/W` |
| `r12` | `/P/R[1]` and `/P/R[2]` |
| `rnw12` | `/P/R[1]/N/W` and `/P/R[2]/N/W` |
| `f` | `/P/F` |
| `fra` | `/P/F/R[*]/A` |
| `frab` | `/P/F/R[*]/A` and `/P/F/R[*]/B` |
| `fr12` | `/P/F/R[1]` and `/P/F/R[2]` |

The capture's requests name each set in the probe's spelling, an omitted `reps` wildcarding every part and a named row carrying the root's coordinate `1`; gate 2 replays each witness with the set as the CLI parses it.

1. **Controls.** At the clock `2026-11-14T23:30:00.700Z` and default bounds, `model generate-test-data` under both acceptance relations with each set, 42 calls:

   | Model | `verifiedSat` | `solverReportedUnsatWithinBounds` |
   |---|---|---|
   | `FSubFF` | `z`, `ra`, `rnw12` | `rnw`, `rn`, `r` |
   | `FSubNG` | `z`, `rn`, `rab` | `rabw`, `r12`, `r` |
   | `FFixFF` | `z`, `fr12` | `fra`, `f` |
   | `FFixNG` | `z`, `fra` | `frab`, `fr12`, `f` |

   Each `verifiedSat` answer follows from the capture's rows: under that set the documents `full` and `none`, inside the default domain, are accepted.

   Each `solverReportedUnsatWithinBounds` answer is derived by hand over the whole searched domain from measured behaviour. Under that set `Z` is covered and required, so a document either leaves it empty, which the requirement rejects, or fills it. A filled `Z` then fires the rule, since the set decides the operand whatever well-formed values the document holds and a count is never negative; the capture's `full` and `none` rows show it. That the searched domain holds no malformed Number, which would leave a group count UNKNOWN under spec/10 §5.6, is assumed from the existing value domains, **unverified** here.

   An answer other than gate 1's is reported with its witness or bounds, not failed. Gate 4 judges each mutant against the answers the landed implementation returns, not against this table.
2. **Witness agreement.** Every witness gate 1 returns, under either relation, is accepted by the model it answers. It is checked twice, both at the same clock, with the set spelled as the CLI parses it and a non-repeatable root's coordinate a wildcard:
   - under the interpreter's `validatePart` with its set;
   - through the existing `:adapter:kernelProbe` route observing `validatePart`, under kernel 31.3.1, both engines agreeing (`enginesAgree`).
3. **Interpreter agreement.** The interpreter's `validateFull` and `validatePart` agree with the checkpoint's 236 rows, each row's messages by code, type, severity, field and pointer, the generated findings included, the captured message texts being redacted. `test-data-v83`'s gate 3 still passes at the landing revision.
4. **Seeded mutations.** Each of the first four mutants, planted in the layer its bullet names and nowhere else, is killed by a gate-1 answer; a kill is any answer other than the landed baseline's, a refusal, `replayRejected` and a failed run included:
   - Admission: the newly admitted rules still refused: killed by every call.
   - Encoding: the group count's coverage taken over `R`'s direct fields only, its fixed groups' fields left out: killed by `FSubNG` under `rab`.
   - Encoding: a named fixed group above `R` not covering it: killed by `FFixFF` under `f`.
   - Encoding: the all-rows extent of `R*/N/W` judged at `N`, the field's parent, rather than at `R`, so each named row's `N/W` counts as a whole extent and naming both rows decides it: killed by `FSubFF` under `rnw12`.

   No gate-1 answer separates the mutants below, and gate 2 catches one here only if it changes a witness; the handback names a test of each in the layer given:
   - Encoding: a per-slot, value-count or ordered-prefix operand through a fixed segment judged with another operator's predicate, judged by a test over `XOps` under `rnw1` and `rnw12`, the capture's rows being the oracle; `XOps`' rows over `Q` show deciding only and separate no predicate;
   - Admission: an admitted shape the forcing controls do not measure, with the mutant refusing it: `CDUS`, two fixed levels inside `U`, and `R_SOP`, `SumOfProducts` over a group holding fixed groups, over `/P/Z` and `/P/T`;
   - Admission: `SumOfProducts` over fields inside a fixed group of `R` keeping its `test-data-v83` refusal byte for byte, the handback naming the layer that writes it.

## Handback

One message naming:

- the landing revision and the one command that runs gates 1 to 4;
- each gate's outcome with counts, waived runs listed apart, the Q1 and Q2 answers, and the mutation kill table with the tests gate 4 names;
- each input whose answer an interpreter or encoder correction changes, with its correction;
- the six screen calls the request names, each with its `test-data-v84` answer or refusal;
- any default taken where the contract left a choice open, and any answer that differs from gate 1's, with its witness or bounds.

At that revision every gate of Q2-P9, Q2-P10, Q2-P11, Q3 and each FC request the revision implements still passes, re-pinned only where this request's bytes reach it. A gate or test expecting a refusal for a newly admitted call moves to a shape `refused` keeps, and the handback lists each.

## Prediction

This repository's acceptance rescreens the FC10b corpus screen at the landing. Its scratch rerun of the `test-data-v83` refusals with each admitted rule dropped, a second admitted rule dropped too where one followed, predicts, **unverified**, that 45 calls change, each refused at `test-data-v83` at such a rule and reaching search at `test-data-v84`, and that no screen call draws a later refusal instead. A discrepancy is judged against the contract, not this prediction, which rests on a neutralized rerun this repository does not retain. The 45 calls, by capture relative to `evidence/kernel-31.3.1/captures/`:

- `fc3-index-controls-2026-11-14`: `INonRep`
- `fc3-index-rows-2026-11-14`: `INonRepV`
- `fc3c-beside-computation-controls-2026-12-04`: `BInnerRepU-without-cR`
- `fc3c-depth-2026-11-20`: `CDRU`, `CDRU-without-Idx`, `CDUS`
- `fc3c-fixed-siblings-2026-12-04`: `KFsValU`, `KFsValU-without-J`, `KFsValU-without-PinN`, `KFsValU-without-ZOff`
- `fc3c-join-shapes-2026-12-02`: `JDeepBothU`, `JDeepBothU-without-J`, `JDeepBothU-without-NeedV1`, `JDeepBothU-without-NeedV2`, `JDeepBothU-without-PinK1`, `JDeepBothU-without-PinK2`, `JDeepU`, `JDeepU-without-J`, `JDeepU-without-NeedV2`, `JDeepU-without-PinK1`, `JDeepU-without-PinK2`
- `fc3c-placement-controls-2026-11-19`: `CDeepU`, `CDeepU-without-Idx`, `CTwoNestM`, `CTwoNestM-without-Idx`, `CTwoNestM-without-KFill`, `CTwoSibM`, `CTwoSibM-without-Idx`, `CTwoSibM-without-KFill`
- `fc3c-second-2026-11-20`: `CTwoNestM-without-RIdx`, `CTwoNestS`, `CTwoNestU`, `CTwoNestU-without-NIdx`, `CTwoNestU-without-RIdx`, `CTwoSibM-without-N1Idx`, `CTwoSibM1`, `CTwoSibM1-without-KFill`, `CTwoSibM1-without-N1Idx`, `CTwoSibM1-without-N2Idx`, `CTwoSibS`
- `fc5-relative-requiredness-2026-11-14`: `RRowAbs`, `RRowAbs-noForbid`, `RRowAbs-noNeedZ`, `RRowAbs-noReq`
- `fc7-operator-shapes-2026-11-14`: `R_SOP`

## Excluded

- The contract section's `refused` list, `NoGroupFilled`, `SumOfTerms` and the value-list quantifiers over a starred group among them.
- FC10b's later batches: `keyed defaults` and the other `triage v82` candidates.
- Full calls of Q1 and Q2, and Q3, whose answers change only as `unchanged` allows; certified UNSAT.
