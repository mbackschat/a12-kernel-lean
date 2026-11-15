# FC10: partial validation in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the request of item FC10 of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), sent to a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, lets the test data generator's operations, `model generate-test-data`, `model detect-contradictions` and its `--field` option, and `model detect-dead-rules`, ask their questions of one partial validation call, under a new profile `test-data-v10`: `test-data-v9`, FC9's profile, with an optional relevant set. Without the set every answer stays full validation's.

The work builds on FC9's request, sent as `a12-kernel-lean-agent-20261115T040340Z-fc9-callbacks`; it starts from the revision that lands it, or rebases on it if it starts earlier. Everything that request leaves unchanged stays unchanged in meaning here, the encoder's rows and samples, the solver protocol, model check, value domains, the world, the callback registry and the interpreter replay among them.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The relevant set

The three operations take one new option, `--relevant <json>`, in `model eval --relevant`'s spelling and meaning: a JSON array of field or group instance paths, `[0]` the wildcard and `[n]` one 1-based row, an omitted index refused on a repeatable segment. The empty array is the empty set. The option's refusals are `model eval`'s.

- `question`: with the option, the generator's question becomes whether some document, within the row bounds, is message-free or error-free under the one `validatePart` call over that set, and each witness replays through `validatePart` with the same set.
- `rows`: a covered row the document lacks is evaluated up to the group's declared capacity whatever the row bound, so a bound below capacity cannot hide it.
- `dead rules`: `model detect-dead-rules` asks whether the rule fires among the call's messages, so a filtered or group-target rule is dead under every set.
- `requiredness`: under the option a requiredness constrains the search, in every operation and in `model detect-dead-rules`' required-filled cells, only where the partial call reports its requirement ([spec/03 B.1](../../spec/03-empty-and-required.md#b1-the-generated-rule-precisely)): at a covered cell of an instantiated row.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| The relevant set as patterns, group expansion and cell cover, the Global fields joining it first | [spec/10 §5.1](../../spec/10-validation-and-polarity.md#51-the-relevant-set) | [`PartialSampleControlLocks`](../../A12Kernel/Reference/Dm/PartialSampleControlLocks.lean) |
| Which rules run and where: the empty set, skipped filtered and group-target rules, error-field gating at the bound levels, the iterator's start, rows the document lacks firing with the content gate overridden | [spec/10 §5.2](../../spec/10-validation-and-polarity.md#52-which-rules-run-and-where) | the same |
| An uncovered read as UNKNOWN under Kleene logic; the formal and generated-requirement channels gated by coverage | [spec/10 §5.3](../../spec/10-validation-and-polarity.md#53-reading-a-cell-under-a-relevant-set), [spec/03 B.1](../../spec/03-empty-and-required.md#b1-the-generated-rule-precisely), [spec/01 §4.2](../../spec/01-data-model.md#42-validatepart)'s formal-findings bullet | the same |
| The acceptance relations over one partial call's message set | [`sampleAcceptancePartial`](../../A12Kernel/Reference/Dm/SampleAcceptance.lean) | the same |
| Separating controls | [partial-control checkpoint](../sources/kernel-31-calibration-probes.md#src-fc10-partial-controls) | the same |

In short:
- A nonempty set, the Global fields joined, decides each rule: a rule holding a `Having` filter or reporting on a group reports nothing; any other rule runs only where its error field is covered at the levels its iteration binds, and at such a row a cell the set does not cover reads UNKNOWN, so `true Or UNKNOWN` fires and `true And UNKNOWN` does not.
- A covered row the document lacks is still evaluated, every field of it reading empty, so a rule firing on empty input fires there.
- A cell's formal finding and its generated requirement are reported only where the cell is covered, each requirement reading its own cell.
- The empty set reports nothing; a Global field makes no call empty.

The pointers decide where this summary is shorter.

## Responsibilities

- **a12-dmkits** encodes the partial call exactly within the admitted fragment, so that the solver's model agrees with the interpreter's `validatePart` under the same set; how it represents it is its choice. Where its interpreter's partial account differs from the capture below, it is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Admission.** Without `--relevant` nothing changes. With it, whatever the set, a model `test-data-v9` admits is admitted unless it holds a construct whose partial account FC10 does not settle; such a model is refused under a new token, `partialOutsideFragment`, with a detail naming the first such construct in the admission's iteration order as `field <path>`, `rule <path>` or `computation <path>`, declarations before rules (FC10b). The constructs are:
  - `rules`: in any authored rule other than one holding a `Having` filter or reporting on a group other than the root, both of which a partial call skips whatever they hold, generated requirements following spec/03 B.1 instead: an operator whose [spec/14](../../spec/14-operator-reference.md) X cell is not `n/a`; an operand that names a group, is starred, is keyed or reads a semantic index; `RepetitionNotUnique`, `CurrentRepetition`, `CustomCondition`, `Valid` and `Invalid`;
  - `targets`: a rule reporting on the root, filtered or not, whose partial handling spec/10 §5.2 leaves unmeasured;
  - `declarations`: a computation, a parallel rule, a semantic-index nomination, a Custom field and a requiredness relative to its parent, whose partial group gate is measured only on kernel 30.8.1; a nomination's detail names its index field as `field <path>`, and declarations follow `test-data-v9`'s walk order.

  Every other refusal and `interpreterSupport` stay as `test-data-v9` draws them. The option's refusals are usage errors: its JSON-shape refusals come first, and its path and index refusals, which need the model, come after the 31.3.1 model check and before any admission token.
- **Contradiction members** stay `test-data-v9`'s; an explanation is irreducible under the same partial call.
- **Reach.** The capture measures one root, one repeatable group of capacity two or three, a nonrepeatable group, the default charset and the zone `Europe/Berlin`. Other compositions the admission reaches, temporal, pattern and nested reads among them, rest on the pointers' general clauses.
- **Profile and bytes.** `test-data-v10` replaces `test-data-v9`, which retires.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v10`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, which read the a12-kernel-lean revision the sending message pins;
    - a new member `"relevant"` of the generator result, of Q2-P9's explanation and of Q2-P11's reachability result: the option's raw array re-serialized compactly, its order, duplicates and `[*]` spellings kept, or `null` without the option, on every result, a refusal included; Q2-P10's result carries it only inside the results it nests;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals;
    - the token table of a12-dmkits' model-analysis specification, which gains `partialOutsideFragment`, and the CLI specification's option list and the three operations' help, which gain `--relevant`.

    Q2-P10's and Q2-P11's own contract-revision fields keep their pins, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every input without `--relevant`, every byte `test-data-v9` gives stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), the `relevant` member, which reads `null`, and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: [SPEC-2026-11-15-02](../A12-DMKITS-SPEC-SYNC-LEDGER.md#spec-2026-11-15-02) is this request's semantic basis. Gate 3 requires the interpreter's agreement on its rows; the handback states whether the interpreter agreed or was corrected.
  - `fail-closed fixture`: Q2's fail-closed gate-4 fixtures gain one for `partialOutsideFragment`, a kernel-admitted model whose unfiltered rule holds a `Sum` over a starred field, asked with the set naming that rule's error field; the handback names it.
- **This repository** owns the semantics in `spec/` and the contract in FC10, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

Each control's relevant sets are its capture rows' `relevant` coverages, written in the `--relevant` spelling: a request entry `{"path": p}` without `reps` is `p` with `[0]` at each repeatable segment, and one with `reps` names those rows. The two spellings differ at non-repeatable segments, the request's `1` against the option's `0`, and are cover-equivalent on every listed set under spec/10 §5.1 and §5.2; gate 2 replays with the request's spelling. The table lists the sets in the option's spelling, `[]` the empty set.

1. **Controls.** Run the models of the [partial-control capture](../../evidence/kernel-31.3.1/captures/fc10-partial-controls-2026-11-15) the table names, at the clock `2026-11-14T23:30:00.700Z`, through the table's two operations under both acceptance relations, once per listed set:

   | Model | Set | `model generate-test-data` | `model detect-contradictions` |
   |---|---|---|---|
   | `PEmpty` | `[]` | `verifiedSat` | no contradiction |
   | `PEmpty` | `["/P/V"]` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/ReqV` and `/P/R` |
   | `PUnk` | `["/P/V"]`, `["/P/V","/P/W"]` | `verifiedSat` | no contradiction |
   | `PFormal` | `["/P/V"]`, `["/P/V","/P/N"]`, `["/P/N"]` | `verifiedSat` | no contradiction |
   | `PFilter`, `PFilterU` | `["/P/V","/P/Rows[0]/Qty"]` | `verifiedSat` | no contradiction |
   | `PPhantom` | `["/P/Rows[0]/Qty"]`, `[]` | `verifiedSat` | no contradiction |
   | `PGlobal`, `PGlobalReq` | `["/P/V"]`, `[]` | `verifiedSat` | no contradiction |
   | `PReq` | `["/P/W"]`, `["/P/V"]`, `[]` | `verifiedSat` | no contradiction |
   | `PReqRow` | `["/P/Rows[1]/Label","/P/Rows[3]/Label"]`, `["/P/Rows[2]/Label"]`, `["/P/Rows[0]/Label"]` | `verifiedSat` | no contradiction |
   | `PRow` | `["/P/Rows[2]/Qty"]`, `["/P/Rows[1]/Qty"]`, `["/P/Rows[0]/Qty"]` | `verifiedSat` | no contradiction |
   | `PGroupT` | `["/P/Box/X"]`, `["/P/Box"]` | `verifiedSat` | no contradiction |
   | `PGroupTU` | `["/P/Box/X"]` | `verifiedSat` | no contradiction |
   | `PUnkU` | `["/P/V"]` | `verifiedSat` | no contradiction |
   | `PUnkU` | `["/P/V","/P/W"]` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/ReqV`, `/P/R` and `/P/R2` |
   | `PPhantomU` | `["/P/Rows[0]/Qty"]` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/Rows/R1` and `/P/Rows/R2` |
   | `PGlobalU` | `[]`, `["/P/V"]` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/ReqG` and `/P/RG` |

   Each single-removal model of `PUnkU`, `PPhantomU` and `PGlobalU` answers `verifiedSat` under `model generate-test-data` under both relations with each of its control's contradictory sets, and each explanation's irreducibility is verified on the generator's own reduced models. Witness constraints: `PPhantom`'s under `["/P/Rows[0]/Qty"]` holds two rows whose `Qty` is at least 100; `PGlobal`'s and `PGlobalReq`'s hold `G` under both sets; `PReq`'s under `["/P/V"]` holds `V`; `PFilterU`'s holds `V` and no row whose `Qty` exceeds 5; `PGroupTU`'s holds `X`; `PUnkU`'s under `["/P/V"]` holds `V`. Without `--relevant`, `PFilterU` and `PGroupTU` answer `solverReportedUnsatWithinBounds` and `PPhantomU` answers `verifiedSat`.

2. **Witness agreement.** Every witness gate 1 returns is accepted under the interpreter's `validatePart` with its set and, through the existing `:adapter:kernelProbe` route observing `validatePart` with the set's request spelling, under kernel 31.3.1 at the same clock, both strategies agreeing. This includes the single-removal models' witnesses.
3. **Evaluation.** Read the capture from this repository at the pinned revision. On every row (94), under each request's declared registry, the interpreter's full messages and its partial messages under the row's set equal the Kernel's in codes and multiplicity, except on `PUnreg`'s three rows, where the interpreter reports the failed full validation and makes no partial call, as the probe does.
4. **Seeded mutations** (this request's gate 4, distinct from Q2's fail-closed fixtures). One mutant at each named seam, planted in the generator's encoding, is killed by a control answer. A kill is any answer other than the expected one, a changed witness value and `replayRejected` included.
   - A covered row the document lacks left unevaluated: killed by `PPhantomU`.
   - The Global fields left out of the set: killed by `PGlobalU` under `["/P/V"]`.
   - The empty set answered before the Global fields join: killed by `PGlobalU` under `[]`.
   - An uncovered read taken as empty instead of UNKNOWN: killed by `PUnkU` under `["/P/V"]`.
   - A filtered rule evaluated: killed by `PFilterU`.
   - A group-target rule evaluated: killed by `PGroupTU`.

   Three seams change no control's answer: a formal finding or a generated requirement reported for an uncovered cell, and a rule run at a row its error field's coverage does not name. Gate 3 judges the interpreter on each; for the encoder they stay unguarded by these controls, and the handback states how the encoding treats each. The formal-finding seam is vacuous where the encoder emits only formally valid filled cells, and over-repetition cannot arise within capacity; the handback says whether both hold.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs this request's acceptance gates 1 to 4. At that revision the test data generator's gates 1 to 4 still pass, as do the gates of Q2-P9, Q2-P10, Q2-P11, FC1 to FC9 and Q3. It reports:
- per control and set, each answer and its witness or explanation;
- the mutation kill table;
- the list of constructs refused under `interpreterSupport`;
- the inputs an interpreter correction changed from their `test-data-v9` answer;
- per SPEC entry of `spec-delta`, the interpreter's agreement or correction;
- a public API change, as an observation;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

Everything `partialOutsideFragment` refuses (FC10b); several relevant sets in one question; every other refusal `test-data-v9` keeps; Q3's analysis; the retained corpus's closure (FC12) and diagnostic classes that decide no answer (FC13); certified UNSAT.
