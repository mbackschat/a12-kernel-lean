# FC9: custom conditions and custom field types in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the request of item FC9 of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, retires the `customConditions` refusal and narrows the `customValidators` refusal of the test data generator's operations, `model generate-test-data`, `model detect-contradictions` and its `--field` option, and `model detect-dead-rules`, under a new profile `test-data-v9`: `test-data-v8`, FC8's profile, answering under a declared callback registry. A callback is a `CustomCondition` leaf, a field declared `CustomFieldType`, or the type named by `Valid` or `Invalid`.

The work builds on FC8's request, sent as `a12-kernel-lean-agent-20261115T015228Z-fc8-patterns`; it starts from the revision that lands it, or rebases on it if it starts earlier. Everything that request leaves unchanged stays unchanged in meaning here, the encoder's rows and samples, the solver protocol, model check, value domains, acceptance relations, the world, the index checks, the pattern fragment and the interpreter replay among them.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The registry

The three operations take one new option, `--callbacks <file>`, naming a JSON object with up to two keys in the kernel probe's declarative vocabulary, a12-dmkits `docs/KERNEL-PROBE-SPEC.md` at the measurement pin `505683610a0c57711fe59fb6ca70d315e6a2f2a1`:
- `customConditions`: each entry `{"returns": <Boolean>}`, a constant, or `{"whenFilled": "<pointer>"}`, true exactly when the named cell holds a stored value, a placed empty or blank text included, read from the whole document whatever row calls it; the pointer is A12's `DocumentPointer` spelling, an omitted repetition reading `[1]`.
- `customFieldTypes`: each entry `{"minLength"?: n, "maxLength"?: n, "pattern"?: "<source>"}`. A call accepts the text it receives unless, in this order, the pattern does not match the whole text, the text is shorter or longer than the entry's bounds, or it is shorter or longer than the field's effective bounds the call hands over, its declared `minLength` or 1 and its declared `maxLength` or 999 ([spec/06 A.3](../../spec/06-strings-and-enumerations.md#a3-custom-field-type-validation)), which `Valid` and `Invalid` leave absent. Lengths count UTF-16 code units. A rejection's code names its gate: `customFieldType.pattern`, `customFieldType.minLength`, `customFieldType.maxLength`, `field.minLength` or `field.maxLength`.

The option refuses, before any solve and as a usage error naming the entry:
- `shape`: an unknown key at either level, an empty file object or an empty `customConditions` or `customFieldTypes` map, an entry with neither or both of `returns` and `whenFilled`, a non-Boolean `returns`, a bound that is no natural number, a minimum above the maximum, and a pattern outside [FC8's fragment](../../A12Kernel/Elaboration/JavaPatternParse.lean); a type entry `{}` declares an unconstrained type.
- `pointer`: a pointer A12 cannot parse or missing a closing bracket, one holding a wildcard `[0]` or an index on a non-repeatable level or on the field, and one naming no cell of the model. An index beyond the group's capacity names its cell, which the callback's view reads ([spec/11 B.3](../../spec/11-messages-and-custom.md#b3-the-invocation)).

These include the refusals the probe specification states; a pointer naming no cell, which the probe reads as never filled, is refused here so that a misspelt pointer cannot read as a constant false.

Without the option the registry is empty. The registry's entries are the only custom field types: no built-in or predefined type, such as the interpreter's default `EMail`, resolves a name, in the generator or in its replay. A name the registry does not declare is unregistered, and the answer follows the Kernel's account of an unregistered callback in the contract; it is not refused.

[`DeclaredCallbacks`](../../A12Kernel/Reference/Dm/DeclaredCallbacks.lean) gives the same reading in Lean, for the replay and for sample acceptance.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| A reached `CustomCondition`: `true` a VALUE firing leaf, `false` not fired, reach by the two passes of rule evaluation, a leaf left of `Or` reached on an empty row | [spec/11 B.3 and B.4](../../spec/11-messages-and-custom.md#b3-the-invocation) | [`CallbackControlLocks`](../../A12Kernel/Reference/Dm/CallbackControlLocks.lean) |
| A reached unregistered `CustomCondition` failing its rule as one VALUE message, and every reached one failing a group-target rule unlooked-up | [spec/11 B.4 and B.5](../../spec/11-messages-and-custom.md#b4-registration-and-reach) | `CcMissing`; [`GroupTargetCustomAbortLocks`](../../A12Kernel/Reference/Dm/GroupTargetCustomAbortLocks.lean) |
| A Custom field's formal check: the input gates, then the validator on the stored text, no line-break clause and no String length check; a rejection a formal ERROR finding with the validator's code, the cell unavailable to dependent reads; an empty cell never calling it | [spec/06 §7's step table](../../spec/06-strings-and-enumerations.md#stored-value-checking-and-normalization) and [A.3](../../spec/06-strings-and-enumerations.md#a3-custom-field-type-validation) | `CtSat`, `CtLenU`, `CtWholeU`, `CtCrlf`, `CtLf` |
| A filled cell of an unregistered type past the charset and blank gates failing the whole full validation, which then accepts the document under neither relation | [spec/06 A.3](../../spec/06-strings-and-enumerations.md#a3-custom-field-type-validation), [spec/10 §2](../../spec/10-validation-and-polarity.md#2-severity-is-metadata) | `CtUnreg`, `CtUnregGate` |
| `Valid` and `Invalid` calling the validator on a reached, filled operand, a String's CR LF-normalized read handed over, an unregistered name aborting the rule | [spec/05 §3.7](../../spec/05-dates-and-time.md#37-valid-and-invalid-over-a-named-type) | `CtInvalid`, `CtValidMissing`, `CtValidBr`, `CtValidLf` |
| Separating controls | [callback control](../sources/kernel-31-calibration-probes.md#src-fc9-callback-controls), [callback text](../sources/kernel-31-calibration-probes.md#src-fc9-callback-text) and [callback gate](../sources/kernel-31-calibration-probes.md#src-fc9-callback-gates) checkpoints, the gate checkpoint holding the placed empty text | `CallbackControlLocks` |

In short:
- A `CustomCondition` answers its declared behaviour wherever rule evaluation reaches it; on a group-target rule, or when the name is unregistered, a reached leaf fails its rule, which reports its own code once at its error address as VALUE. An unreached leaf decides nothing.
- A filled Custom cell first meets the charset and blank gates, then the validator, which receives the stored text unnormalized, a CR LF pair included. A rejection is the cell's one formal finding. A Custom value read by a rule is its CR LF-normalized text.
- A filled Custom cell whose type is unregistered makes full validation raise: the document has no message set and is accepted under neither relation, whatever its other cells hold. A cell failing the charset or a blank gate first reports that finding and raises nothing.
- `Valid(f, "T")` and `Invalid(f, "T")` call T's validator on `f`'s stored value, a String's after its one CR LF normalization pass, with no field bounds and are complementary for a filled value; an empty operand fires neither. With T unregistered, a reached filled operand fails the rule.

The pointers decide where this summary is shorter.

## Responsibilities

- **a12-dmkits** encodes each declared behaviour exactly, so that the solver's model agrees with the interpreter's evaluation under the same registry; how it represents them is its choice. Its interpreter evaluates the registry's declarations as the host's callbacks, an unregistered condition, type or `Valid`/`Invalid` name by the Kernel's account in the contract rather than as unsupported, and the generator's interpreter-support audit runs under the same registry. A full validation that fails is a result the interpreter's API reports; the handback names it as a public API change. Where its account differs from the captures below, it is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Admission.**
  - `customConditions` retires.
  - `customValidators` narrows to `customFieldInComputation`: a computation whose precondition holds `Valid` or `Invalid`, or which reads or writes a Custom field, is refused under it with a detail naming the computation as `computation <path>`, both arms drawn in the operator pass on the computation's generated rule in walk order, where v8 drew `customValidators` for `Valid` and `Invalid` (FC9b); it covers any reference to a Custom field in the precondition, an operation or the target. Q3's `model analyze-computations` keeps both old tokens. Every other use of `Valid`, `Invalid` and Custom fields is admitted, `Having` filters of authored rules included.
  - `interpreterSupport`: a construct the interpreter does not evaluate is refused under `interpreterSupport` with a detail naming it, and the handback lists every such construct.
- **Contradiction member.** A Custom field's declared `minLength` or `maxLength` becomes a removable `bound`, with the Custom field's path and member, under the same 1–99999 activity rule as a String field's. Removing it leaves the effective default, 1 or 999, in force for the call. The registry is fixed: no entry of it is a member. A removal the admission refuses joins `fixedByAdmission`.
- **Reach.** The captures measure one root, one repeatable group of capacity two, the default charset and the zone `Europe/Berlin`. Other compositions the admission reaches rest on the pointers' general clauses.
- **Profile and bytes.** `test-data-v9` replaces `test-data-v8`, which retires.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v9`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, which read the a12-kernel-lean revision the sending message pins;
    - a new member `"callbacks": {"registrySha256": <64 lowercase hex digits of the SHA-256 of the `--callbacks` file's bytes, or null without the option>, "unregistered": [<string>, …]}` of the generator result, of Q2-P9's explanation and of Q2-P11's reachability result, the list holding each callback name the model names that the registry leaves unregistered as `condition <name>` or `fieldType <name>`, once, sorted by UTF-16 code units; the member stands on every such result, a refusal included, its list holding every callback name of the model once the model is read, before admission, and `[]` when no model is read; Q2-P10's result carries it only inside the generator and Q2-P9 results it nests;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals;
    - the token table of a12-dmkits' model-analysis specification, which drops `customConditions` and replaces `customValidators` by `customFieldInComputation` for the generator, and its member table, which gains the Custom `bound` row;
    - the CLI specification's option list and the three operations' help, which gain `--callbacks`.

    Q2-P10's and Q2-P11's own contract-revision fields keep their pins, Q2-P11's result gaining only `callbacks`, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every input `test-data-v8` answers or refuses other than under `customConditions` or `customValidators`, every byte stays, apart from run identity (the a12-dmkits and interpreter revisions, source state and solver version), the `callbacks` member, and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction. A model `test-data-v8` refused under either token is answered, or refused under `customFieldInComputation` or the first token it still draws in v8's order.
  - `spec-delta`: [SPEC-2026-11-15-01](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-15-01) is this request's semantic basis. Gate 3 requires the interpreter's agreement on its rows; the handback states whether the interpreter agreed or was corrected.
  - `fail-closed fixture`: Q2's fail-closed gate-4 fixtures for `customConditions` and `customValidators` retire; one for `customFieldInComputation` takes the latter's place, a model the 31.3.1 model check admits with a computation reading a Custom field, or, if the handback finds none admitted, a model under Q2 gate 4's provision for a token no admitted model is known to reach; the handback names it and its admission.
- **This repository** owns the semantics in `spec/` and the contract in FC9, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

Each control's registry is its request's `customConditions` and `customFieldTypes` keys, written as the `--callbacks` file.

1. **Controls.** Run the models of the [callback-control capture](../../evidence/kernel-31.3.1/captures/fc9-callback-controls-2026-11-15) and of the [text capture](../../evidence/kernel-31.3.1/captures/fc9-callback-text-2026-11-15) and of the [gate capture](../../evidence/kernel-31.3.1/captures/fc9-callback-gates-2026-11-15) the table names, at the clock `2026-11-14T23:30:00.700Z`, through the table's two operations under both acceptance relations:

   | Model | `model generate-test-data` | `model detect-contradictions` |
   |---|---|---|
   | `CcNever`, `CcWhen`, `CcEmptyF`, `CcRows`, `CtSat`, `CtInvalid`, `CtCrlf`, `CtLf`, `CtValidBr`, `CtValidLf`, `CtUnregGate` | `verifiedSat`, its witness judged by gate 2 | no contradiction |
   | `CcAlways` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/ReqV` and `/P/R` |
   | `CcMissing` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/ReqV` and `/P/R` |
   | `CcEmpty` | `solverReportedUnsatWithinBounds` | a verified explanation whose member is the rule `/P/R` |
   | `CtLenU` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rule `/P/ReqS` and the `maxLength` bound of `/P/S` |
   | `CtWholeU` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rule `/P/ReqS` and the `minLength` bound of `/P/S` |
   | `CtUnreg` | `solverReportedUnsatWithinBounds` | a verified explanation whose member is the rule `/P/ReqS` |
   | `CtValidMissing` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/ReqT` and `/P/R` |

   Each single-removal model of the captures answers `verifiedSat` under `model generate-test-data` under both relations, and each explanation's irreducibility is verified on the generator's own reduced models. `CcWhen`'s witness leaves `Memo` absent; `CcEmptyF`'s leaves `V` absent or empty; `CtSat`'s `S` matches `[A-Z]{2}[0-9]`; `CtInvalid`'s `T` matches `[A-Z]+`; `CtCrlf`'s `S` is exactly `a` CR LF `b` and `CtLf`'s exactly `a` LF `b`; `CtValidBr`'s `T` is exactly `a` CR CR LF `b` and `CtValidLf`'s `a` CR LF `b` or `a` LF `b`; `CtUnregGate`'s leaves `S` absent or empty and fills `V`. Each `callbacks` member's `registrySha256` is its registry file's; `CcMissing`'s and `CcMissing-noReqV`'s list `condition Unreg`; `CtUnreg`'s, `CtUnreg-noReqS`'s, `CtUnregGate`'s, `CtValidMissing`'s and `CtValidMissing-noReqT`'s list `fieldType Nope`; every other model's list is empty.

2. **Witness agreement.** Every witness gate 1 returns is accepted under the interpreter's replay and, through the existing `:adapter:kernelProbe` route with the same registry as the request's `customConditions` and `customFieldTypes`, under kernel 31.3.1 at the same clock, both strategies agreeing, by `validateFull` alone. This includes the single-removal models' witnesses.
3. **Evaluation.** Read the captures from this repository at the pinned revision. On every row of the callback-control capture (59), the text capture (20), the gate capture (13) and the [empty capture](../../evidence/kernel-31.3.1/captures/fc9-callback-empty-2026-11-15) (3), under each request's registry, the interpreter's message codes and multiplicity equal the Kernel's, and on the six filled rows of `CtUnreg` and `CtUnreg-noReqS` and the `plain` rows of `CtUnregGate` and `CtUnregEmpty` the interpreter reports the failed full validation in place of a message set.
4. **Registry reader.** Every control's registry is accepted as a `--callbacks` file, and each of these is refused before any solve: an unknown top-level key, an empty `customConditions`, an entry declaring both `returns` and `whenFilled`, a `returns` of `"true"`, a `whenFilled` of `P/Rows[0]/Label`, `P[2]/Rows/Label`, `P/Rows[2/Label` and `P/Missing` against `CcRows`, while `P/Rows[3]/Label` is accepted, a `minLength` of `-1`, a `minLength` of 5 beside a `maxLength` of 4, and a `pattern` of `a(?=b)`.
5. **Seeded mutations** (this request's gate 5, distinct from Q2's fail-closed fixtures). One mutant at each named seam, planted in the generator's encoding, is killed by a control answer. A kill is any answer other than the expected one, a changed witness value and `replayRejected` included.
   - A reached unregistered `CustomCondition` read as false: killed by `CcMissing`.
   - A declared `returns: true` read as false: killed by `CcAlways`.
   - A `CustomCondition` left of `Or` read as unreached on an empty row: killed by `CcEmpty`.
   - A filled cell of an unregistered type read as valid: killed by `CtUnreg`.
   - The field's declared bounds withheld from the validator: killed by `CtLenU`.
   - A registry pattern matching any substring: killed by `CtWholeU`.
   - The validator receiving the CR LF-normalized text: killed by `CtCrlf`, whose one witness becomes `a` CR CR LF `b`.
   - The line-break clause applied to a Custom field: killed by `CtCrlf`.
   - `Valid` naming an unregistered type read as false: killed by `CtValidMissing`.
   - `Invalid` read as `Valid`: killed by `CtInvalid`.
   - `Valid` and `Invalid` handing over the unnormalized text: killed by `CtValidBr`, whose one witness becomes `a` CR LF `b`.

   Two seams change no control's answer: a `whenFilled` pointer read at the calling row instead of the named one, and an unregistered type's lookup ahead of the charset and blank gates. Gate 3 judges the interpreter on both; for the encoder they stay unguarded by these controls, and the handback states how the encoding resolves each.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs this request's acceptance gates 1 to 5. At that revision the test data generator's gates 1 to 4 still pass, as do the gates of Q2-P9, Q2-P10, Q2-P11, FC1 to FC8 and Q3. It reports:
- per control, each answer, its witness or explanation and its `callbacks` member, with the registry files the runner wrote;
- the mutation kill table;
- the list of constructs refused under `interpreterSupport`;
- the inputs an interpreter correction changed from their `test-data-v8` answer;
- per SPEC entry of `spec-delta`, the interpreter's agreement or correction;
- a public API change, as an observation;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

Callback behaviours outside the declarative vocabulary, a host callback that throws among them; dmtool's `--predefined-types` registry and its built-in types; computations reading or writing a Custom field or holding `Valid` or `Invalid` (FC9b); the custom codec and display-value path; partial validation (FC10); Q3's analysis of callbacks; every other refusal `test-data-v8` keeps; the retained corpus's closure (FC12) and diagnostic classes that decide no answer (FC13); certified UNSAT.
