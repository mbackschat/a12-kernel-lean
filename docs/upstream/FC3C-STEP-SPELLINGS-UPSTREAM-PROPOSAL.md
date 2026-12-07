# FC3c nominations spelled with empty or upward steps in a12-dmkits' analysis

> **Status:** temporary upstream proposal, the `step spellings` request of item FC3c of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, lets Q1 and Q2 admit an index nomination spelled with an empty segment, a trailing slash, or a last `.` or `..`, wherever they admit the nomination written as the short name spec/01 §1.3 keeps, under a new profile `test-data-v53` defined by [FC3c nominations spelled with empty or upward last steps](../MODEL-ANALYSIS-CONTRACT.md#fc3c-index-steps). It admits 5 of the [FC12 screen](../PLAN.md#q2-full-coverage-programme)'s remaining refusals.

## The contract, by pointer

| What | Where | Checked by |
|---|---|---|
| Which spellings are admitted, the short name each keeps, and what is measured | [FC3c nominations spelled with empty or upward last steps](../MODEL-ANALYSIS-CONTRACT.md#fc3c-index-steps) | gate 1 |
| The 5 controls and their expected answers | that section's `controls` | gate 1 |

## Responsibilities

- **a12-dmkits** reads such a spelling as the short name it keeps before its admission check and encoder read it, so the nomination answers once for both spellings.
- **Profile and bytes.** `test-data-v53` replaces `test-data-v52`, which retires, and `test-data-v53-with-smt2` replaces `test-data-v52-with-smt2`; should another request take this number first, this request takes the next free number as the contract's `profile` states. A model `test-data-v52` admits keeps its bytes apart from the profile name.
- **This repository** owns the contract and answers a semantic disagreement through the contract, never through a fixture.

## Acceptance gates

1. **Controls.** Through `model generate-test-data`, `model detect-contradictions` and `model detect-contradictions --field` on the field not kept, at their default budgets, each of the 5 controls answers as that section's `controls` states.
2. **Suite.** One full suite at `test-data-v53`, under the same-revision recovery rule.

Physical mutation, native qualification and cumulative solver campaigns are waived.

## Handback

One message naming the landing revision, the two gates' outcomes with counts, and any default taken where the contract left a choice open.

## Excluded

- Sort nominations, a spelling that climbs above the root, and Q3.
