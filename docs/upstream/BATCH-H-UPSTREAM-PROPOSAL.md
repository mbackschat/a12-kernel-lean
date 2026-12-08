# Batch H: fillability calls over nominated nested computations in a12-dmkits' analysis

> **Status:** temporary upstream proposal for batch H of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` and `batches` rules and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Its entry profile is `test-data-v62`, batch G's exit, and its exit profile is `test-data-v63`. Once a12-dmkits accepts its handback, the durable facts move into their owners, and this file is deleted.

## Request

The owner, as a12-dmkits' owner, asks for one widening, [`test-data-v63`, FC4b fillability calls over nominated nested computations](../MODEL-ANALYSIS-CONTRACT.md#fc4b-fillability-computations), implemented as one batch with one suite and one handback.

It admits the last open refusal the [FC12 screen](../PLAN.md#q2-full-coverage-programme) found at `test-data-v62` on 2026-12-08, when both forms of `model detect-contradictions` ran over every retained capture model that builds. Eight models, each admitted by `model generate-test-data` and plain `model detect-contradictions`, answer a `--field` call `nestedRepetition`, its original answer and its goal:

| Model, in `evidence/kernel-31.3.1/captures/` | `--field` goal screened |
|---|---|
| `fc3c-beside-computations-2026-12-04/BNested.json` | `/P/A` |
| `fc3c-beside-computation-controls-2026-12-04/BNestedU.json` and its removals `-without-NeedV`, `-without-NoEq` and `-without-ReqE` | `/P/Z` |
| `fc1b-keyed-tables-2026-12-04/LNest.json` | `/Q/O/W` |
| `fc4b-compositions-2026-12-04/NCxSum.json` | `/P/Y` |
| `over-limit-computation-target/model.dm.json` | `/Project/ProjectName` |

## The contract, by pointer

| What | Where | Checked by |
|---|---|---|
| Which calls are new, how they answer, what is measured and refused | the contract section the request links | gate 1 |
| The expected answers of the `BNestedU` family | that section's `controls` | gate 1's witness replay |

## Responsibilities

- **a12-dmkits** answers a fillability call without a relevant selection over a model its generator admits, beside a nominated computation in a nested model, as it answers one over any other admitted nested model.
- **Profile and bytes.** `test-data-v63` replaces `test-data-v62`, which retires, and `test-data-v63-with-smt2` replaces `test-data-v62-with-smt2`. Should another request take either number first, this batch takes the next free numbers, as the section's `profile` states. In Q1, Q2, Q3, the contradiction explanation and field fillability, top level and nested, every result's `profile` and `contractRevision`, and the schema constants naming them, change, the latter to the a12-kernel-lean revision the request is sent at, as batch G's did; `reachabilityContractRevision` and `computationContractRevision` keep their pins, and no other field changes besides run identity.
- **This repository** owns the contract and answers a semantic disagreement through the contract, never through a fixture.

## Acceptance gates

1. **Admission and answers.** At zero budget the `--field` call over each of the eight models above answers neither its original question nor its goal `unsupported`, while `model generate-test-data` and plain `model detect-contradictions` keep their `test-data-v62` answers. At default budgets the `--field=/P/Z` calls over `BNestedU` and its five single removals answer as the section's `controls` expects, every witness replayed on both Kernel strategies. Those expectations are derived, so a different answer is reported, not failed.
2. **Suite.** One full suite at `test-data-v63`, under the same-revision recovery rule.

Waived, and reported as waived, never as passed:

- default-budget runs over `BNested`, `LNest`, `NCxSum` and `over-limit-computation-target`'s model, which no gate requires: run and reported if convenient, never failed;
- physical mutation, native qualification and cumulative solver campaigns.

## Handback

One message naming:

- the landing revision;
- both gates' outcomes with counts, waived runs listed apart;
- any default taken where the contract left a choice open.

## Excluded

- The section's `refused` list: a call with a relevant selection, every usage error, and a call whose model the generator refuses.
- Q3.
