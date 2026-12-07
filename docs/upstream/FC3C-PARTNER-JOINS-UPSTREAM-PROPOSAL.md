# FC3c joins of three or four keyed groups in a12-dmkits' analysis

> **Status:** temporary upstream proposal, the `partner joins` request of item FC3c of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Once a12-dmkits accepts its handback, its durable facts move into their owners and this file and its control model are deleted.

## Request

The owner, as a12-dmkits' owner, lets Q1 and Q2 admit a joining rule that also reads one or two further keyed sibling groups of the pair, joined outer by key over all of them, under a new profile `test-data-v54` defined by [FC3c joins of three or four keyed groups](../MODEL-ANALYSIS-CONTRACT.md#fc3c-partner-joins). It admits 4 of the [FC12 screen](../PLAN.md#q2-full-coverage-programme)'s remaining refusals.

## The contract, by pointer

| What | Where | Checked by |
|---|---|---|
| Which partners and leaves are admitted, their reading and what is measured | [FC3c joins of three or four keyed groups](../MODEL-ANALYSIS-CONTRACT.md#fc3c-partner-joins) | gates 1 and 2 |
| The four captured controls and the authored contradiction control `J3PinU` | that section's `controls`; `J3PinU` is [`FC3C-PARTNER-JOINS-J3PinU.json`](FC3C-PARTNER-JOINS-J3PinU.json) | gates 1 and 2 |

## Responsibilities

- **a12-dmkits** joins every group a rule reads by key, outer over the union of their keys, in its encoder as its interpreter already does.
- **Profile and bytes.** `test-data-v54` replaces `test-data-v53`, which retires, and `test-data-v54-with-smt2` replaces `test-data-v53-with-smt2`; should another request take this number first, this request takes the next free number as the contract's `profile` states. A model `test-data-v53` admits keeps its bytes apart from the profile name.
- **This repository** owns the contract and answers a semantic disagreement through the contract, never through a fixture.

## Acceptance gates

1. **Controls.** Through `model generate-test-data` and `model detect-contradictions` at their default budgets, `J3O_DM`, `J3R_DM`, `J3P_DM` and `J4K_DM` answer `verifiedSat`.
2. **Contradiction.** `J3PinU` answers `solverReportedUnsatWithinBounds`, its explanation naming exactly its eleven rules, each removal witness replayed.
3. **Suite.** One full suite at `test-data-v54`, under the same-revision recovery rule.

Physical mutation, native qualification and cumulative solver campaigns are waived.

## Handback

One message naming the landing revision, the three gates' outcomes with counts, and any default taken where the contract left a choice open.

## Excluded

- Five or more joined groups, a framed partner, a partner below a fixed group, partial calls over such a model, joins by computations, and Q3.
