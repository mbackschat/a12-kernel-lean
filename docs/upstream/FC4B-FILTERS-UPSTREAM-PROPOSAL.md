# FC4b nested filters and relative requiredness in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the `filters` request of item FC4b of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, narrows the `nestedRepetition` refusal, and the `relativeRequiredness` refusal of a nested model, of Q1's and Q2's operations, `model generate-test-data`, `model detect-contradictions`, whose `--field` and `--group` options keep the refusal `test-data-v31` writes over a new model, and `model detect-dead-rules`, under a new profile `test-data-v32`, defined by [FC4b nested filters and relative requiredness](../MODEL-ANALYSIS-CONTRACT.md#fc4b-filters): `test-data-v31` admitting a nested model holding `Having` filters, `$` correlation, `CurrentRepetition`, `@From` or parent-relative requiredness, when nothing but those constructs makes `test-data-v31` refuse it, as the contract's `new` defines. Q3 keeps refusing every nested model.

The work builds on [FC4b `computations`](FC4B-COMPUTATIONS-UPSTREAM-PROPOSAL.md)' `test-data-v31` and the FC4b requests before it, whose nested arrangements it reuses: it starts from the revision that lands the newest profile, and at least `computations`' `test-data-v31`; should another request take either number first, it takes the next free number, as the `Profile and bytes` paragraph states. Everything those requests leave unchanged stays unchanged in meaning here, the encoder's rows and samples, the solver protocol, model check, value domains, acceptance relations, the world and the interpreter replay among them.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| Each construct's binding in a nested model | [FC4b filters `semantics`](../MODEL-ANALYSIS-CONTRACT.md#fc4b-filters), [FC4b nested topology `binding`](../MODEL-ANALYSIS-CONTRACT.md#fc4b-topology), [spec/07 §3](../../spec/07-repetition-and-iteration.md#3-the-filter-having-the--correlation-and-aggregation), [§6.2](../../spec/07-repetition-and-iteration.md#62-the-duplicate-relation), [FC5](../MODEL-ANALYSIS-CONTRACT.md#fc5-relative-requiredness) | [`NestedFilterSampleControlLocks`](../../A12Kernel/Reference/Dm/NestedFilterSampleControlLocks.lean) |
| What is new, what stays refused, wire and constraints | [FC4b filters `new`, `refused`, `wire` and `constraints`](../MODEL-ANALYSIS-CONTRACT.md#fc4b-filters) | gate 1 and the handback's admission tests |
| Separating controls | the [filter checkpoint](../sources/fc4b-nested-probes.md#src-fc4b-filter-controls), the [forcing checkpoint](../sources/fc4b-nested-probes.md#src-fc4b-filter-forcing) and their captures | [`NestedFilterSampleControlLocks`](../../A12Kernel/Reference/Dm/NestedFilterSampleControlLocks.lean) |

In short, the pointers deciding where this is shorter:
- A filter over a starred inner level reads the candidates below the firing outer row, and its references to an unstarred level, `$` ones included, read the firing row.
- `CurrentRepetition(G)` numbers a row of `G` within its parent row; `@From G` compares across the rows below one row of the repeatable group above `G`.
- A parent-relative requiredness follows its direct parent, never an absent one.
- These constructs beside an index nomination or inside a computation keep their refusal, as do fillability and partial calls over a new model; a parent-relative requiredness beside a computation, a computed field's included, is new.
- Measured: only the two captures' shape, String fields, one filter per rule, as the contract's `measured` states; every other new model is assumed alike, **unverified**.

## Responsibilities

- **a12-dmkits** encodes these constructs so that the solver's model of a rule agrees with the interpreter's evaluation; how it represents them is its choice. Where its interpreter's account differs from the captures, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Admission.**
  - `token`: The `nestedRepetition` token stays and narrows as the contract's `new` and `refused` state, every other `nestedRepetition` refusal staying; `relativeRequiredness` stays for the models `refused` keeps under it; no token is added. A model is new exactly as the contract's `new` defines it, decided from its declarations by the declaration stage `topology`'s admission uses.
  - `order`: A refusal earlier in the order answers a model first, and a new model draws the first refusal later in the order than `nestedRepetition` that it still draws, the `root-iteration` refusal among them for a rule that refusal names.
  - `goals`: a fillability call, one with any `--field` or `--group` goal, over a new model keeps the refusal `test-data-v31` writes for it, `nestedRepetition`, or `relativeRequiredness` as the contract's `refused` states, for the whole call, its original answer and every goal answer; every usage error `test-data-v31` raises stays where and when it raises it, as the contract's `goals` states, a usage error raised while a goal is built before that refusal.
- **Rows and samples** follow [FC4b nested topology](../MODEL-ANALYSIS-CONTRACT.md#fc4b-topology)' `rows`; a sample's spelling is otherwise `test-data-v31`'s.
- **Constraints.** Each rule is one removable constraint, and each parent-relative requiredness the removable `Required` member [FC5](../MODEL-ANALYSIS-CONTRACT.md#fc5-relative-requiredness) states, removed by writing the field optional; no other member kind changes, and repeatabilities stay fixed.
- **Profile and bytes.** `test-data-v32` replaces `test-data-v31`, which retires, and `test-data-v32-with-smt2` replaces `test-data-v31-with-smt2`. Should another request take either number first, this request takes the next free number as the contract's `numbering` states: every `test-data-v31` in this file, the comparison base in `unchanged` included, then reads the profile this one builds on, and every `test-data-v32` the next free number.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v32`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, and Q2-P10's result's own `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - every Q1 and Q2 result that `test-data-v31` answers with `nestedRepetition` or `relativeRequiredness` for a new model, in a call the contract's `refused` does not keep, now an answer, the first refusal later in the order, or a usage error `admission` raises after that refusal's place, such as a `--callbacks` pointer naming no field of the model.

    Q3's results change only in their `profile`, their run-identity `contractRevision` and the profile name inside the `modelCheckUnavailable` and `kernelVersion` refusal details. Q2-P11's own contract-revision field keeps its pin, as does Q3's `computationContractRevision`. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v31` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: none; the semantics are spec/07's and FC5's as the contract cites them, and the captures add no ledger entry.
  - `fail-closed fixture`: should Q2's fail-closed gate-4 fixture for `nestedRepetition`, as the earlier FC4b handbacks leave it, be new as the contract's `new` defines it, it no longer draws `nestedRepetition`; it then moves to a nested model holding a filter beside an index nomination, and the handback names the replacement.
- **This repository** owns the semantics in `spec/` and the contract, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** For the models of the [forcing capture](../../evidence/kernel-31.3.1/captures/fc4b-filter-forcing-2026-11-30) the table names, at the clock `2026-11-14T23:30:00.700Z`, the two operations of the table under both acceptance relations, with `--max-rows` at its default. A witness is any accepted document; the table names what a witness must hold where it is forced. No explanation lists a constraint fixed by admission.

   | Model | `model generate-test-data` | `model detect-contradictions` |
   |---|---|---|
   | `NFHOwn` | `verifiedSat`, its witness `Z` empty and two `O` rows with distinct `T`, each holding an `I` row with `V` filled and `F` equal to its own `T`, and no `I` row whose filled `F` differs from its own `T` | no contradiction |
   | `NFHAll` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/O/Match`, `/P/O/NoRows`, `/P/Two` and `/P/OneM` |
   | `NFCorrF` | `verifiedSat`, its witness `Z` empty and two `O` rows with `T` filled, the first holding exactly one filled `F`, `a`, in its first `I` row and the second exactly one, `a`, in its second `I` row | no contradiction |
   | `NFRepF` | `verifiedSat`, its witness `Z` empty and two `O` rows with `T` filled, each holding `V` filled in its first `I` row and in no other | no contradiction |
   | `NFFromOF` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/O/I/Uniq`, `/P/O/I/OnlyA`, `/P/O/HaveF` and `/P/Two` |
   | `NFFromIF` | `verifiedSat`, its witness `Z` empty and two `O` rows with `T` filled, each holding exactly one filled `F`, `a` | no contradiction |
   | `NFReqR` | `verifiedSat`, its witness `Z` empty and two `O` rows with `T` filled, each holding an `I` row with `V` filled, no `N` holding content | no contradiction |
   | `NFReqS` | `solverReportedUnsatWithinBounds` | a verified explanation whose members are the rules `/P/O/HaveS`, `/P/Two` and `/P/O/I/N/NoR` and the requiredness of `/P/O/I/N/R` |

   What each model asks:
   - each: `Two` asks two `O` rows with `T` filled and an empty `Z`;
   - `NFHOwn`: `Match` asks, at each `O` row holding `T`, a filled `V` in an inner row whose `F` equals that row's `T`, `Own` a filled `F` equal to its own `O` row's `T`, and `Uniq` distinct `T`s;
   - `NFHAll`: `OneM` asks an `O` row holding `M` and an empty `W`, and `NoRows` no filled inner row below it; `O` has two rows, so that row holds `T` too;
   - `NFCorrF`: `OnlyA` allows `F` only `a`, `Diag` only in the inner row numbered as its `O` row, `HaveF` asks a filled `F` below each `O` row holding `T`, and `Dup` forbids an equal `F` in another inner row of the same `O` row;
   - `NFRepF`: `FirstV` allows `V` only in an inner row numbered 1, and `HaveV` asks one below each `O` row holding `T`;
   - `NFFromOF` and `NFFromIF`: `HaveF` and `OnlyA` ask an `a` below each `O` row, which `Uniq` forbids twice across `O` rows `@From /P/O` and within one `O` row `@From /P/O/I`;
   - `NFReqR` and `NFReqS`: `R` is required where `N` holds content and `NoR` forbids it; `NFReqR`'s `HaveV` asks a filled `V` below each `O` row holding `T`, and `NFReqS`'s `HaveS` a filled `S` in `N`.

   Each single removal of a member accepts a document, as the capture's single-removal models measure: `NFHAll-noMatch` accepts `mRow`, `NFHAll-noTwo` `oneM`, `NFHAll-noOneM` `bothOwn` and `NFHAll-noNoRows` `mWithRow`; `NFFromOF-noUniq` accepts `eachA`, `NFFromOF-noOnlyA` `ab`, `NFFromOF-noHaveF` `noF` and `NFFromOF-noTwo` `oneO`; `NFReqS-noHaveS` accepts `noS`, `NFReqS-noTwo` `emptyO`, `NFReqS-noNoR` `sR` and `NFReqS-optR`, `R` written optional, `sOnly`; so each member is necessary, and each of these models answers `verifiedSat` under `model generate-test-data` under both relations. Each explanation's irreducibility is verified on the generator's own reduced models. Every removal passes the model check, as the capture's `model-check.json` records.
2. **Witness agreement.** Every witness gate 1 returns, the single-removal models' included, under either relation, is accepted by the model it answers, a single-removal model's by that capture model and an explanation removal's by the generator's reduced model it was found for, under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `validateFull`, under kernel 31.3.1 at the same clock, both strategies agreeing.
3. **Interpreter agreement.** Read the 24 rows of the [filter capture](../../evidence/kernel-31.3.1/captures/fc4b-filter-controls-2026-11-20) the 76 of the forcing capture and the 6 of the [empty capture](../../evidence/kernel-31.3.1/captures/fc4b-filter-empty-2026-11-30) from this repository at the pinned revision. On each row the interpreter's messages equal the Kernel's in code, the generated requiredness findings included, multiplicity, the message's `field` address and its referenced fields as a multiset of addresses, compared in the capture's notation; fill-to-fix lists are not compared.
4. **Seeded mutations** (this request's gate 4, distinct from Q2's fail-closed fixtures). One mutant at each named seam, planted in the generator's admission, encoding or explanation and nowhere else, is killed by a gate-1 answer. A kill is any answer other than the expected one, a witness violating what the table forces, a refusal, `replayRejected` and a failed run included. The interpreter's own seams are gate 3's.
   - Admission: every new model still refused: killed by each control.
   - Encoding: a filter's unstarred reference read at the first `O` row rather than the firing one: killed by `NFHOwn`, which then answers `solverReportedUnsatWithinBounds`.
   - Encoding: a filter over a starred inner level reading every `O` row's inner rows: killed by `NFHAll`, which then answers `replayRejected`, its witness a document the mutant accepts such as `mRow`, firing `Match` under the replay.
   - Encoding: a correlated filter searching every `O` row's inner rows: killed by `NFCorrF`, which then answers `solverReportedUnsatWithinBounds`.
   - Encoding: `CurrentRepetition` of an inner group numbering its rows across the document: killed by `NFRepF`, which then answers `solverReportedUnsatWithinBounds`.
   - Encoding: `@From` an outer group comparing within one outer row: killed by `NFFromOF`, which then answers `replayRejected`, its witness a document the mutant accepts such as `eachA`, firing `Uniq` under the replay.
   - Encoding: `@From` an inner group comparing across outer rows: killed by `NFFromIF`, which then answers `solverReportedUnsatWithinBounds`.
   - Encoding: a parent-relative requiredness below a fixed group required at every inner row: killed by `NFReqR`, which then answers `solverReportedUnsatWithinBounds`.
   - Encoding: a parent-relative requiredness in a nested model left unarmed: killed by `NFReqS`, which then answers `replayRejected`, its witness a document the mutant accepts such as `sOnly`, drawing `mandatoryField` at `R` under the replay.
   - Explanation's constraint classification: a parent-relative requiredness classified as fixed: killed by `NFReqS`'s explanation, which then lists `/P/O/I/N/R`'s requiredness under `fixedByAdmission` and not among its members.

   No gate-1 answer need separate these generator seams, and gate 2 catches a generator mutant here only if it changes a witness; the handback names an encoding or admission test of each, with a refused and an admitted input where it is admission:
   - an outer `Q` required relative to its `O` row, a filter over the outer level from an inner rule, several filters, another field type, a construct of three levels or in a sibling or fixed group, another arrangement FC4's `fragment` refuses than a fixed `N` inside `I`, a sibling or a third level among them, and a parent-relative requiredness beside a computation, a computed field's included;
   - every shape the contract's `refused` keeps, the fillability and partial calls over a new model, a later refusal now answering one, the `root-iteration` refusal among them, and Q3 over one.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs gates 1 to 4. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements, each re-pinned only where this request's `changed` reaches it, or as the checkpoint cadence the programme rules for this request's group allows. It reports:
- per control: each answer and its witness or explanation;
- the mutation kill table, and the encoding and admission tests gate 4 names;
- the replacement fail-closed fixture, if it moved;
- each input whose answer an interpreter correction changes, with its correction, as `unchanged` requires;
- the admission tests, each with its test name:
  - for each shape the contract's `refused` keeps, one nested model holding that shape, drawing its kept refusal, a filter beside an index nomination and a filtered computation among them, each where the 31.3.1 model check admits such a model, the handback saying for each whether it found one;
  - one new model of an arrangement FC4's `fragment` refuses, a filter in a sibling repeatable group beside `I` or at a third level, answered;
  - one new model of FC4's arrangement holding a parent-relative requiredness, answered where `test-data-v31` drew `relativeRequiredness`;
  - a `--field` call and a `--group` call over a new filter model, each drawing `nestedRepetition` for its original answer and every goal answer, and one over a new model in FC4's arrangement holding only a parent-relative requiredness, drawing `relativeRequiredness`;
  - a partial call over a new filter model, drawing `nestedRepetition` for the whole call;
  - Q3 over a new model, still refused;
- a public API change as an observation;
- any semantic disagreement as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

Everything the contract's `refused` keeps: these constructs beside an index nomination, and a filter, `$`, `CurrentRepetition` or `@From` inside a computation; fillability calls over a new model, which FC4b's `goals` owns; partial calls over a new model, which FC10b owns; Q3 over a nested model; certified UNSAT.
