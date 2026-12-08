# Batch G: the FC12 screen's last admission widenings in a12-dmkits' analysis

> **Status:** temporary upstream proposal for batch G of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` and `batches` rules and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Its entry profile is `test-data-v60`, batch F's exit, and its exit profile is `test-data-v62`. Once a12-dmkits accepts its handback, the durable facts move into their owners, and this file is deleted.

## Request

The owner, as a12-dmkits' owner, asks for two widenings, implemented as one batch with one entry and exit profile, one suite and one handback:

- [`test-data-v61`, FC3d String copies of a line-break index default](../MODEL-ANALYSIS-CONTRACT.md#fc3d-line-break-copies);
- [`test-data-v62`, FC3c keyed reads as Time components](../MODEL-ANALYSIS-CONTRACT.md#fc3c-keyed-arguments).

Together they admit the 4 open refusals the [FC12 screen](../PLAN.md#q2-full-coverage-programme) of the whole capture corpus found at `test-data-v60` on 2026-12-08. Single-construct twins at `test-data-v60` name each model's open constructs:

| Profile and member | Model | Constructs, each refused alone at `test-data-v60` |
|---|---|---|
| v61 | `RBreakCR`, `RBreakLF`, `RBreakT`, in `evidence/kernel-31.3.1/captures/fc3d-line-break-default-2026-12-07/` | `NEchoComp`, `REchoComp` |
| v62 `time`, `values` and `placement` | `IndexedTime_DM`, in `evidence/kernel-31.3.1/captures/indexed-time-components-2026-10-06/` | the computations `NumberOneComp`, `NumberTwoComp`, `NumberThreeComp`, `StringThreeComp`, `MixedComp`, `ExtractorsComp`, `NestedComp`, `FallbackComp`, `StampComp`, `ExtractComp`, and the rules `RULE_NumberTwo`, `RULE_NumberThree`, `RULE_StringThree`, `RULE_Mixed`, `RULE_Extractors`, `RULE_Nested`, `RULE_Fallback`, `RULE_Stamp` and `RULE_Extract` |

## The contract, by pointer

| What | Where | Checked by |
|---|---|---|
| Each member, its reading, what is measured and refused | the two contract sections the request links | gates 1 and 2 |
| The measured rows each reading rests on | each section's `measured`, over this repository's 31.3.1 captures | gate 1's witness replay |

No authored contradiction control: v61's expected contradiction is the one `RPadL` already answers at `test-data-v60`, and v62's expected answer is derived as `verifiedSat`, whose witness both Kernel strategies would replay.

## Responsibilities

- **a12-dmkits**:
  - lets a String copy of a line-break default carry the raw text, judged by the target's own line-break check;
  - encodes keyed reads as components of `Time`, under its three extractors, `Min` and `DateTime`, at a root placement.
- **Profile and bytes.** `test-data-v62` replaces `test-data-v60`, which retires, and `test-data-v62-with-smt2` replaces `test-data-v60-with-smt2`. Should another request take any of these numbers first, this batch takes the next free numbers, as each `profile` states. A model `test-data-v60` admits keeps its answer, and its results change only as [FC1](../MODEL-ANALYSIS-CONTRACT.md#fc1-computations)'s `profile` lets a profile change them: their `profile`, the generator result's and the explanation's `contractRevision`, naming the a12-kernel-lean revision the request is sent at, and the schema constants naming them, besides run identity, while field fillability's and Q1's own contract-revision fields keep their pins.
- **This repository** owns the contract and answers a semantic disagreement through the contract, never through a fixture.

## Acceptance gates

1. **Admission and answers.** At zero budget Q1, `model generate-test-data` and `model detect-contradictions` answer none of the four models `unsupported`; Q3 keeps its refusal. At default budgets `model generate-test-data` and `model detect-contradictions` answer as each section's `controls` expects, every witness replayed on both Kernel strategies. Those expectations are derived, so a different answer is reported, not failed.
2. **Suite.** One full suite at `test-data-v62`, under the same-revision recovery rule.

Waived, and reported as waived, never as passed:

- a default-budget `timeout` over any of the four, if its zero-budget admission holds;
- physical mutation, native qualification and cumulative solver campaigns.

## Handback

One message naming:

- the landing revision;
- both gates' outcomes with counts, waived runs listed apart;
- any default taken where the contract left a choice open.

## Excluded

- Each section's `refused` list, including a read of the copy's target, `+` over two or more keyed reads in a rule, and keyed operands of other functions.
- Generally: partial calls over a new model, and Q3.
