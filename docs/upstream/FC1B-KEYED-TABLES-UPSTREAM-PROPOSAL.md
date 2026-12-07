# FC1b keyed, nominated and nested tables in a12-dmkits' test data generator

> **Status:** temporary upstream proposal, the last undrafted request of item FC1b `remaining computation tables` of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Undry-run: its dry run follows the [compositions request](FC4B-COMPOSITIONS-UPSTREAM-PROPOSAL.md)'s, whose profile it builds on. Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, admits a computation's keyed read in Q1's and Q2's operations, and admits into Q3 the keyed reads, index nominations and nested models the earlier profiles admit into Q1 and Q2. It does so under a new profile `test-data-v49`, defined by [FC1b keyed, nominated and nested tables](../MODEL-ANALYSIS-CONTRACT.md#fc1b-keyed-tables): `test-data-v48` with those refusals lifted for exactly what its `new` and `tables` admit. Q3 over a `second` pair stays [FC1b `joins`](../MODEL-ANALYSIS-CONTRACT.md#fc1b-joins)'s, and a non-empty `sValue` stays FC3d's.

The work builds on the newest profile the requests before it land, at least the compositions request's `test-data-v48`; should another request take this number first, it takes the next free number, as the `Profile and bytes` paragraph states.

The code and the roadmap are a12-dmkits'; this repository supplies the contract and checks the handback.

## The contract, by pointer

| Item | Owner of the statement | Executable check |
|---|---|---|
| How a key selects a row in a compute call, per column, and in validation, per lookup | [spec/08 §4.1](../../spec/08-paths-and-references.md#41-what-a-semantic-index-read-yields), [§4.2](../../spec/08-paths-and-references.md#42-per-lookup-validation-vs-per-column-compute) | [`ComputationTableKeyedLocks`](../../A12Kernel/Reference/Dm/ComputationTableKeyedLocks.lean) |
| How a nested table binds its enclosing rows | [spec/07 §4.1](../../spec/07-repetition-and-iteration.md#41-binding), [FC4b nested compositions](../MODEL-ANALYSIS-CONTRACT.md#fc4b-compositions)' `frame` | as above |
| What is admitted and what stays refused | [FC1b keyed, nominated and nested tables](../MODEL-ANALYSIS-CONTRACT.md#fc1b-keyed-tables) | gate 1 |
| Controls | `QKeyU`, its single removals, and the tables of the [keyed-tables checkpoint](../sources/fc1b-computation-table-probes.md#src-fc1b-keyed-tables) | `ComputationTableKeyedLocks` |
| Evaluation rows | the capture gate 3 names | as above |

In short, the contract deciding where this is shorter:
- Q1 and Q2 admit a model whose only refusal is a keyed read in a computation, when `test-data-v48` admits it with each computation replaced by the rule it generates.
- Q3 admits a model whose nominations, keyed reads and nesting `test-data-v49` admits in Q1 and Q2, a keyed read in a table where Q1 and Q2 admit it, and a nested table that its frame's reduced model admits.
- A key selects the row holding it among the rows below the target row, whatever the row's slot. A key no row carries reads the matched row of empty cells, and a reached poisoned keyed cell aborts the scan. A nested table reads its own enclosing rows.
- Measured: the constructs the contract's `measured` lists; every other new model and table is assumed alike, **unverified**.

## Responsibilities

- **a12-dmkits** reads these models as the pointers state, in the generator's encoding, its replay and its interpreter. Where its interpreter's account differs from the spec clauses above or the rows gate 3 names, the interpreter is corrected, and every runner's interpreter pin moves to the corrected revision, which the handback names.
- **Profile and bytes.** `test-data-v49` replaces `test-data-v48`, which retires, and `test-data-v49-with-smt2` replaces `test-data-v48-with-smt2`. Should another request take this number first, this request takes the next free number as the contract's `numbering` states: every `test-data-v48` in this file, the comparison base in `unchanged` included, then reads the profile this one builds on, and every `test-data-v49` the next free number.
  - `changed`: results change only in these places:
    - the `profile`, which reads `test-data-v49`;
    - the generator result's and Q2-P9's explanation's `contractRevision`, Q2-P10's result's own `contractRevision`, and Q3's run-identity `contractRevision`, each of which reads the a12-kernel-lean revision the sending message pins;
    - the schema constants naming them;
    - the profile name in the details of the `modelCheckUnavailable` and `kernelVersion` refusals, and in the CLI's command descriptions, contracts and examples;
    - every Q1 and Q2 result, a partial call's included, that `test-data-v48` answers for a model holding a construct `test-data-v49`'s `profile` admits, now as `test-data-v49`'s `profile` states: the answer `test-data-v48`'s admission check gives when run in its existing order with this request's admissions applied, an answer, the first refusal later in that order, or the same refusal written as that check already writes it for the first construct it still refuses, its detail included; a model a refusal earlier in the order answers keeps it;
    - every Q3 result that `test-data-v48` answers with `indexRoles` or `nestedRepetition` for a model `tables` admits, now its answers per target, a target neither arm admits drawing `computationConstruct` with its detail, or the first refusal later in the order.

    Q2-P11's own contract-revision field keeps its pin. Q3's `computationContractRevision`, and the schema constant naming it, read the a12-kernel-lean revision the sending message pins. Schema descriptions follow.
  - `unchanged`: for every other input `test-data-v48` answers at the revision this work starts from, every byte stays, apart from the `changed` places, run identity (the a12-dmkits and interpreter revisions, source state and solver version), and an input whose answer changes because an interpreter correction this request requires reaches it; the handback lists each such input with its correction.
  - `spec-delta`: none. The clauses above already state every reading the capture measures, and Lean agrees with every row without change.
- **This repository** owns the semantics in `spec/` and the contract in FC1b, and answers a semantic disagreement through its normal route. It writes no a12-dmkits code.

## Acceptance gates

1. **Controls.** Every model of the [keyed-tables capture](../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/) is read at the clock `2026-12-04T12:00:00Z`.
   - `QKeyU`, through `model generate-test-data` and `model detect-contradictions` under both acceptance relations, answers `solverReportedUnsatWithinBounds` under both operations. It is explained by exactly `TComp`, `T5` and `NoY5`, and lists `/Probe/R`'s index declaration as fixed by admission. Each single removal accepts a document, as the capture's `-without-` models measure. `QKeyU` is new under `new` because its generated rule compares `T` with a keyed Number read, which `test-data-v48` admits as [FC3c keyed value reads](../MODEL-ANALYSIS-CONTRACT.md#fc3c-keyed-values)' `value` position; that admission is read from the contract, **unverified** against a12-dmkits' code, and the dry run checks it.
   - `Probe` is a non-repeatable root holding a Number `T` and a two-slot `R` nominating a String `K` beside a Number `Y` bounded 0 to 9. `TComp` computes `T` as `[/Probe/R/Y For "a"]`, `T5` is `FieldNotFilled(T) Or [T] != 5`, and `NoY5`, declared in `R`, is `[Y] == 5`. It is contradictory only because a key no row carries reads 0.
   - Each table target answers Q3 as this table states over every searched document, "yes" being `verifiedSat` and "no" `solverReportedUnsatWithinBounds`. A target in `R`, `I` or `O` answers over every row it computes at.

   | Target | `guarded` | `selected(1)`, `selected(2)` | `overlap(1, 2)` | `gap` | `aborts` |
   |---|---|---|---|---|---|
   | `KGapT`, `KStrT`, `NOutT`, `NMixT`, `NKGapT`, `FGapT`, `NGapT`, `EGapT`, `RGapT` | yes | yes, yes | no | yes | no |
   | `KEmptyT`, `KFillT`, `KOpT`, `NSumT`, `NKEmptyT`, `FEmptyT`, `GCntT`, `GSumT`, `GPresT` | yes | yes, yes | no | no | no |
   | `KPoisonT`, `NPoisonT` | yes | no, yes | no | yes | yes |
   | `KSelfT`, `NKPosT`, `NKWideT` | yes | no, yes | no | yes | no |

   Each answer follows from the table's preconditions under the contract's `reading`. A key no row carries reads `Y` as 0, so the `…Gap` guards `> 0` fail there and their alternatives leave 3 to 5 uncovered. The `…Empty` tables, presence pairs, counts and sums cover every value. `Src` is 0, empty or poisoned, never above 100, and aborts at a `Y` or `X` of 3. A String or an unfilled key compares neither way. `KSelf`'s and `NKPos`'s first alternative, `[K For "a"] == "b"`, never holds under selection by value, nor does `NKWide`'s, the key's `Y` filled with no `Y` among the firing row's `I` rows. `ComputationTableKeyedLocks` judges these tables over the captured documents only, which hold a witness for every "yes".

   The models' other computed targets are admitted targets too: the probes, `Src`, and each layout's `C`. A refusal of one fails this gate; their answers are not gated, and gate 3 covers their rows.
2. **Witness agreement.** Every witness a gate-1 result carries, the explanations' included, under either relation and either question, shows its claim under the interpreter's replay and, through the existing `:adapter:kernelProbe` route observing `validateFull` and `compute` at the same clock, under kernel 31.3.1, both strategies agreeing.
3. **Evaluation.** Read the 160 rows of the [keyed-tables capture](../../evidence/kernel-31.3.1/captures/fc1b-keyed-tables-2026-12-04/) from this repository at the pinned revision. On each row, the interpreter's validation messages equal the Kernel's in code, multiplicity, referenced fields and the message's `field` address. Its computed outcomes and compute-call formal-error channel equal the Kernel's, compared in the capture's notation. The rows include each key read in another slot, each key no row carries, `two.x1x5`'s per-row binding, `two.x3x1`'s abort below one `O` row, and every layout's index findings.
4. **Seeded mutations.** One mutant at each named seam, planted in the generator's admission, encoding or explanation and nowhere else, is killed by a gate-1 answer. A kill is any answer other than the expected one, a refusal, `replayRejected` and a failed run included. The interpreter's own seams are gate 3's.
   - Admission: a keyed read in a computation still refused in Q1 and Q2, killed by `QKeyU`; in Q3, killed by every keyed table; a nested model still refused in Q3, killed by `NOutT`.
   - Encoding: a key no row carries read as unknown rather than the empty row, killed by `QKeyU`, which that encoding satisfies with `T` 5 and no keyed row, and by `KEmptyT`'s `gap`.
   - Encoding: a key read as its group's first row, killed by `KSelfT`'s `selected(1)`.
   - Encoding: a nested key selecting among every `I` row in the document rather than below the firing `O` row, killed by `NKWideT`'s `selected(1)`; one selecting `I`'s first row, by `NKPosT`'s.
   - Encoding: a reached poisoned keyed cell read as empty, killed by `KPoisonT`'s `aborts`.
   - Explanation's constraint classification: `R`'s index declaration classified as removable, killed by the explanation, which lists it as fixed by admission.

   No gate-1 answer separates these seams, and gate 2 catches a generator mutant here only if it changes a witness:
   - a nested table bound to another `O` row's cell, which every answer also allows; gate 3's `two.x1x5` rows separate it in the interpreter;
   - a poisoned enclosing cell aborting every row's scan in the document, separated by gate 3's `two.x3x1`;
   - every model and table the contract's `measured` leaves assumed;
   - the refusals `refused` keeps: the handback names each admission test with a refused and an admitted input.

## Handback

The handback names the committed a12-dmkits revision and the one command that runs this request's gates 1 to 4 end to end, publishing from the pinned contract archive. The earlier requests' gates may be shown by receipts at the same revision. At that revision the test data generator's gates 1 to 4 still pass, as do Q2-P9's, Q2-P10's, Q2-P11's, Q3's and every FC request's gates the revision implements. Each is re-pinned only where this request's `changed` reaches it, or as the checkpoint cadence the programme rules for this request's group allows.

From those gates, every gate row, mutant and admission test whose model or refused input `test-data-v49` admits, or answers with a refusal later in the order than the one it drew, is excepted and answers as this request states, an excepted admission test taking a refused input outside the profile; the handback lists each.

The handback reports:
- the controls' answers and explanations;
- the mutation kill table;
- per admission test of `new`, `tables` and `refused`, an input it admits and one it refuses;
- each Q3 target the capture's models hold that neither arm admits, with the detail it draws;
- the inputs an interpreter correction changed from their `test-data-v48` answer;
- the interpreter's agreement or correction on gate 3's rows;
- a public API change, as an observation;
- any semantic disagreement, as an a12-dmkits finding with its kernel measurement, which this repository records as inbound provenance rather than as another outbound entry.

## Excluded

Q3 over a `second` pair (FC1b `joins`); a non-empty `sValue` (FC3d); a partial call and a `--field` call with a relevant selection over a nested model (FC10b); a target neither `tables` arm admits; the retained corpus's closure (FC12) and certified UNSAT.
