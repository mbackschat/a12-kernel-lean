# FC3c possibly-causing keys in a12-dmkits' analysis results

> **Status:** temporary upstream proposal, the `pointers` request of item FC3c of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` rule and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Once a12-dmkits accepts its handback, its durable facts move into their owners and this file is deleted.

## Request

The owner, as a12-dmkits' owner, lets every analysis result write the key a semantic index found no row for on the possibly-causing members that carry one, under a new profile `test-data-v50` defined by [FC3c possibly-causing keys](../MODEL-ANALYSIS-CONTRACT.md#fc3c-pointers). Nothing is newly admitted or refused.

## The contract, by pointer

| What | Where | Checked by |
|---|---|---|
| Which members carry the key, its encoding, the schema change and what is measured | [FC3c possibly-causing keys](../MODEL-ANALYSIS-CONTRACT.md#fc3c-pointers) | gates 1 and 2 |
| The measured kernel answer | [possibly-causing key capture](../sources/fc3c-index-key-probes.md#src-fc3c-pointers-ikey) | gate 1 |

## Responsibilities

- **a12-dmkits** writes the key from the interpreter's pointer, whose carrier it already holds, into each result's `groupsOfPossiblyCausingEntities` members, and adds the optional member to the shared `pointer` schema definition.
- **Profile and bytes.** `test-data-v50` replaces `test-data-v49`, which retires, and `test-data-v50-with-smt2` replaces `test-data-v49-with-smt2`; should another request take this number first, this request takes the next free number as the contract's `profile` states. A result whose messages carry no key keeps its bytes apart from the profile name.
- **This repository** owns the contract and answers a semantic disagreement through the contract, never through a fixture.

## Acceptance gates

1. **Control.** Through `model generate-test-data`, over the `IKey` model of the [IKey checkpoint](../sources/fc3c-index-key-probes.md#src-fc3-index-controls) and a document that leaves `Q` keyed `c` with one row of `R` keyed `b`: each message at the no-match carries `c` on both `/P/R/K` and `/P/R/V` members at the `-5` level, and `P/Q`'s member carries none. A Number-keyed twin keeps `7` and `7.0` as two keys.
2. **Schema.** Every result the suite writes validates against the changed schemas.
3. **Suite.** One full suite at `test-data-v50`, under the same-revision recovery rule.

Physical mutation, native qualification and cumulative solver campaigns are waived.

## Handback

One message naming the landing revision, the three gates' outcomes with counts, and any default taken where the contract left a choice open.

## Excluded

- Any change to admission, refusals, explanations or witness search.
- Writing the key on `errorPointer`, `referencedPointers` or `fillToFixPointers`.
