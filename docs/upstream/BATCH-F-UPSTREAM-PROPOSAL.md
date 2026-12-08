# Batch F: the last FC12 admission widenings in a12-dmkits' analysis

> **Status:** temporary upstream proposal for batch F of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` and `batches` rules and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Its entry profile is `test-data-v57`, batch E's exit, and its exit profile is `test-data-v60`. Once a12-dmkits accepts its handback, the durable facts move into their owners, and this file is deleted.

## Request

The owner, as a12-dmkits' owner, asks for three widenings, implemented as one batch with one entry and exit profile, one suite and one handback:

- [`test-data-v58`, FC3c further operands of joined arithmetic](../MODEL-ANALYSIS-CONTRACT.md#fc3c-joined-operands);
- [`test-data-v59`, FC3c joined and keyed text into an Enumeration target](../MODEL-ANALYSIS-CONTRACT.md#fc3c-enumeration-copies);
- [`test-data-v60`, FC4b keys over a root or fixed index, and one-sided frame joins](../MODEL-ANALYSIS-CONTRACT.md#fc4b-single-instance-keys).

Together they admit the last 3 of the 63 open refusals the [FC12 screen](../PLAN.md#q2-full-coverage-programme) found, remeasured at `test-data-v57` on 2026-12-08. Single-construct twins at `test-data-v57` name each model's open constructs:

| Profile and member | Model | Constructs, each refused alone at `test-data-v57` |
|---|---|---|
| v58 `operands` and `guard` | `K22j_DM` | `Ca1`, `Ca2`, `Ca3`, `Ca4`, `Cg1` |
| v59 `joined` and `keyed` | `SC8R_DM` | `j01`, `j02`, `c05` |
| v60 `single` and `frames` | `R28_DM` | `IxRoot`'s `K1`–`K4`, `IxFix`'s `K3` and `K4`, `Join`'s `CTotal`, `CTName`, `CTOn`, `CTKind` |

## The contract, by pointer

| What | Where | Checked by |
|---|---|---|
| Each member, its reading, what is measured and refused | the three contract sections the request links | gates 1 and 2 |
| The measured rows each reading rests on | each section's `measured`, over this repository's 31.3.1 captures | gate 1's witness replay |

No authored contradiction control: each expected answer is `verifiedSat`, whose witness both Kernel strategies replay, so a constraint the encoding drops shows as a rejected witness.

## Responsibilities

- **a12-dmkits**:
  - encodes `+` across a pair over a keyed third nomination, a filtered starred `Sum`, `DayFromDate(Today)` and `NumberOfFilledFields`, and a precondition keyed by a partner field;
  - judges joined and keyed text into a suppressed Enumeration target as it judges an unjoined copy;
  - selects a root or fixed index's one instance for keyed lists and below-key reads, and joins a one-sided frame's inner rows per frame row.
- **Profile and bytes.** `test-data-v60` replaces `test-data-v57`, which retires, and `test-data-v60-with-smt2` replaces `test-data-v57-with-smt2`. Should another request take any of these numbers first, this batch takes the next free numbers, as each `profile` states. A model `test-data-v57` admits keeps its bytes apart from the profile name.
- **This repository** owns the contract and answers a semantic disagreement through the contract, never through a fixture.

## Acceptance gates

1. **Admission and answers.** At zero budget none of `K22j_DM`, `SC8R_DM` and `R28_DM` answers `unsupported`. At default budgets `model generate-test-data` and `model detect-contradictions` answer `verifiedSat` over each, every witness replayed on both Kernel strategies. That expectation is derived, so a different answer is reported, not failed.
2. **Suite.** One full suite at `test-data-v60`, under the same-revision recovery rule.

Waived, and reported as waived, never as passed:

- a default-budget `timeout` over any of the three, if its zero-budget admission holds;
- physical mutation, native qualification and cumulative solver campaigns.

## Handback

One message naming:

- the landing revision;
- both gates' outcomes with counts, waived runs listed apart;
- any default taken where the contract left a choice open.

## Excluded

- Each section's `refused` list, including two or more new operands in one operation, joined or keyed text under `FirstFilledValue`, a concatenation or `FieldValueAsString`, and multi-level frames.
- Generally: partial calls over a new model, and Q3.
