# Batch E: FC3c, FC4b and FC3d admission widenings in a12-dmkits' analysis

> **Status:** temporary upstream proposal for batch E of the [Q2 full-coverage programme](../PLAN.md#q2-full-coverage-programme), drafted for a12-dmkits under the programme's `send` and `batches` rules and the [upstream engagement rule](../SEMANTIC-CAPSULE-PIPELINE-PROPOSAL.md#upstream-engagement-rule). Its entry profile is `test-data-v54`, batch D's exit, and its exit profile is `test-data-v57`. Once a12-dmkits accepts its handback, the durable facts move into their owners, and this file and its two control models are deleted.

## Request

The owner, as a12-dmkits' owner, asks for three widenings, implemented as one batch with one entry and exit profile, one suite and one handback:

- [`test-data-v55`, FC3c computation joins, joined arithmetic and keyed reads at further placements, kinds and computations](../MODEL-ANALYSIS-CONTRACT.md#fc3c-remaining-keyed);
- [`test-data-v56`, FC4b keyed lists below an outer key, selection below a key, and joins beside nesting](../MODEL-ANALYSIS-CONTRACT.md#fc4b-keyed-lists);
- [`test-data-v57`, FC3d line-break index defaults](../MODEL-ANALYSIS-CONTRACT.md#fc3d-line-break-defaults).

Together they admit 28 of the 31 refusals the [FC12 screen](../PLAN.md#q2-full-coverage-programme) leaves after batch D:

| Profile and member | Models it closes |
|---|---|
| v55 `computations` | `CjD`, `CpD`, `CpS` |
| v55 `arithmetic` | `QJoin`, `QJoinE`, `staffing_DM` |
| v55 `leaves` | `SRoot`, `SRootMiss`, `KDDNotF`, `KDFNotF`, `KDRNotF` |
| v55 `extractors` | `KR` |
| v55 `kinds` | `KLCoKind`, `TK` |
| v55 `generated` | `QKey`, `QKeyRoot` |
| v55 `group targets` | `KR1`, `KR3` |
| v56 `lists` | `GAtl`, `GNo`, `GNoMiss`, `SNone`, `SSum`, and `QKeyGroup`, whose `GCnt` counts take `lists`' `NumberOfFilledFields` |
| v56 `below` | `BKPlain` |
| v56 `joins` | `rule-d2td` |
| v57 | `UBreakOnly`, `UBreakT` |

## The contract, by pointer

| What | Where | Checked by |
|---|---|---|
| Each member, its reading, what is measured and refused | the three contract sections the request links | gates 1 to 3 |
| The authored contradiction controls `JArU` and `NKListU` | the v55 and v56 `controls`; [`BATCH-E-JArU.json`](BATCH-E-JArU.json) and [`BATCH-E-NKListU.json`](BATCH-E-NKListU.json) | gate 2 |
| The captured contradiction control `FBreakU` | the v57 `controls` and its capture | gate 2 |

## Responsibilities

- **a12-dmkits**:
  - resolves a parent-declared computation's generated rule as a join;
  - encodes `+` over joined rows and over keyed Number operands;
  - admits a keyed read in a generated rule wherever it admits one in an authored rule, plus the `generated` positions;
  - extends its keyed positions, placements, key kinds and nested keyed lists to the members, and admits a keyed group presence's group target at its row-1 address;
  - reads a star inside a joined side at the joined row;
  - stages a line-break default as it stages a padded one.
- **Profile and bytes.** `test-data-v57` replaces `test-data-v54`, which retires, and `test-data-v57-with-smt2` replaces `test-data-v54-with-smt2`. Should another request take any of these numbers first, this batch takes the next free numbers, as each `profile` states. A model `test-data-v54` admits keeps its bytes apart from the profile name.
- **This repository** owns the contract and answers a semantic disagreement through the contract, never through a fixture.

## Acceptance gates

1. **Admission and answers.** At zero budget none of the 28 models answers `unsupported`. At default budgets:
   - `model generate-test-data` and `model detect-contradictions` answer `verifiedSat` over `CjD`, `SRoot`, `SRootMiss`, `KDDNotF`, `KDFNotF`, `KDRNotF`, `KR`, `GAtl`, `GNo`, `GNoMiss`, `SNone`, `SSum`, `UBreakOnly` and `UBreakT`;
   - `model detect-contradictions` answers `verifiedSat` over `CpD` and `CpS`;
   - `KLCoKind`, `TK`, `KR1`, `KR3`, `BKPlain` and `rule-d2td` answer as their sections expect. A different answer is reported, not failed, since those expectations are derived.
2. **Contradiction.**
   - `JArU` answers `solverReportedUnsatWithinBounds`, its explanation naming exactly its nine rules.
   - `NKListU` answers `solverReportedUnsatWithinBounds`, its explanation naming exactly `VReq`, `Atl`, `SumZ` and `Pos`.
   - `FBreakU` answers `solverReportedUnsatWithinBounds`, its explanation naming exactly `NotA`, `NotB`, `NotOther`, `VFill` and its index declaration.
   - Each removal witness is replayed.
3. **Suite.** One full suite at `test-data-v57`, under the same-revision recovery rule.

Waived, and reported as waived, never as passed:

- default-budget answers over `QJoin`, `QJoinE`, `staffing_DM`, `QKey`, `QKeyRoot` and `QKeyGroup`;
- `model generate-test-data` over `CpD` and `CpS`;
- physical mutation, native qualification and cumulative solver campaigns.

## Handback

One message naming:

- the landing revision;
- the three gates' outcomes with counts, waived runs listed apart;
- any default taken where the contract left a choice open.

## Excluded

- From FC3c: a joined computation reading a third repeatable group, a keyed read beside the pair, or two kinds across the pair (`K22j_DM`, `SC8R_DM`); arithmetic by operators other than `+`.
- From FC4b: keyed lists or selection over a fixed or root key group, and one-sided frame joins (`R28_DM`).
- Generally: partial calls over a new model, a computation reading a line-break key, and Q3.
