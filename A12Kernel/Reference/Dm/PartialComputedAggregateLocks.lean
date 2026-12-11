module

public import A12Kernel.Reference.Dm.PartialMessageCapture
public meta import A12Kernel.Reference.Dm.PartialMessageCapture

@[expose] public section

/-! # Computations reading a row extent under a partial call against kernel 31.3.1

Each [control](../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/MANIFEST.sha256) holds one computation in a fixed root `P` reading a repeatable `R` of capacity two holding `A` and `B`, its generated rule reporting on its target `T` ([checkpoint](../../../docs/sources/fc10b-partial-probes.md#src-fc10b-computed-aggregates)).
The generated rule is gated by its target and reads the extent as an authored rule reads it: each operator under its own partial-extent predicate, and a filtered operand skipping the rule under every partial call.

| Control | Computation | What the rows show |
|---|---|---|
| AProd, AGroups, ATerms | `SumOfProducts(R*/A, R*/B)`, `NumberOfFilledGroups(R*)`, `SumOfTerms(R*, [R/A] + 1)` | decided once every declared slot of the group's fields is covered, concrete rows included; `A` alone or one row decides nothing |
| ACount | `NumberOfFilledFields(R*/A)` | decided only where `A` or its group is wildcarded; both rows named concretely decide nothing |
| AFirst | `FirstFilledValue(R*/A)` | decided by a covered filled prefix: row 1 alone decides a filled first row, not an empty one |
| AHave, ATermsH | `Sum` and `SumOfTerms` filtered by `Having` | never decided under a partial call, the root included; full validation fires |
| APre | `1` when a `SumOfProducts` exceeds 5, `2` when `[Z] >= 0` | each holding alternative decided over its own reads, the aggregate's over the extent and the fallback's over `Z` |
| FProd, FFirst, FCount | `AProd`'s, `AFirst`'s and `ACount`'s computations with their cells required and the target forbidden its computed value | every document rejected exactly under the sets deciding the generated rule |
| FHave | `AHave`'s computation with its cells required, the target forbidden to be non-negative and every `A` to be negative, no forbidding rule filtered | a document is accepted under every partial set, the root included, and rejected by full validation |
-/

namespace A12Kernel.Dm.PartialComputedAggregateLocks

open CaptureCodes PartialMessageCapture

private def controls : List (String × Capture) := [
  ("AProd",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/AProd.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/request-AProd.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/artifact-AProd.json" }),
  ("AGroups",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/AGroups.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/request-AGroups.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/artifact-AGroups.json" }),
  ("ATerms",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/ATerms.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/request-ATerms.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/artifact-ATerms.json" }),
  ("ACount",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/ACount.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/request-ACount.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/artifact-ACount.json" }),
  ("AFirst",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/AFirst.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/request-AFirst.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/artifact-AFirst.json" }),
  ("AHave",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/AHave.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/request-AHave.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/artifact-AHave.json" }),
  ("ATermsH",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/ATermsH.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/request-ATermsH.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/artifact-ATermsH.json" }),
  ("APre",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/APre.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/request-APre.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/artifact-APre.json" }),
  ("FProd",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/FProd.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/request-FProd.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/artifact-FProd.json" }),
  ("FFirst",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/FFirst.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/request-FFirst.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/artifact-FFirst.json" }),
  ("FCount",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/FCount.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/request-FCount.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/artifact-FCount.json" }),
  ("FHave",
    { model := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/FHave.json"
      request := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/request-FHave.json"
      artifact := include_str "../../../evidence/kernel-31.3.1/captures/fc10b-computed-aggregates-2026-12-11/artifact-FHave.json" })]

/-- Lean's partial acceptance agrees with the Kernel's on every row, and exactly these rows pass. -/
example : controls.map (fun (name, c) => (name, acceptedPartial c.model c.request c.artifact)) = [
    ("AProd", ["ok-t", "ok-tr", "ok-ta", "ok-tab", "ok-t1", "ok-t12", "ok-ta12", "ok-r", "ok-root", "bad-t",
      "bad-ta", "bad-t1", "bad-r", "one-t", "one-ta", "one-t1", "one-r", "aE-t", "aE-ta", "aE-t1", "aE-r", "tE-t",
      "tE-tr", "tE-ta", "tE-tab", "tE-t1", "tE-t12", "tE-ta12", "tE-r", "tE-root"]),
    ("AGroups", ["ok-t", "ok-tr", "ok-ta", "ok-tab", "ok-t1", "ok-t12", "ok-ta12", "ok-r", "ok-root", "bad-t",
      "bad-ta", "bad-t1", "bad-r", "one-t", "one-ta", "one-t1", "one-r", "aE-t", "aE-ta", "aE-t1", "aE-r", "tE-t",
      "tE-tr", "tE-ta", "tE-tab", "tE-t1", "tE-t12", "tE-ta12", "tE-r", "tE-root"]),
    ("ATerms", ["ok-t", "ok-tr", "ok-ta", "ok-tab", "ok-t1", "ok-t12", "ok-ta12", "ok-r", "ok-root", "bad-t",
      "bad-ta", "bad-t1", "bad-r", "one-t", "one-ta", "one-t1", "one-r", "aE-t", "aE-ta", "aE-t1", "aE-r", "tE-t",
      "tE-tr", "tE-ta", "tE-tab", "tE-t1", "tE-t12", "tE-ta12", "tE-r", "tE-root"]),
    ("ACount", ["ok-t", "ok-tr", "ok-ta", "ok-tab", "ok-t1", "ok-t12", "ok-ta12", "ok-r", "ok-root", "bad-t",
      "bad-t1", "bad-t12", "bad-ta12", "bad-r", "one-t", "one-t1", "one-t12", "one-ta12", "one-r", "aE-t", "aE-t1",
      "aE-t12", "aE-ta12", "aE-r", "tE-t", "tE-tr", "tE-ta", "tE-tab", "tE-t1", "tE-t12", "tE-ta12", "tE-r",
      "tE-root"]),
    ("AFirst", ["ok-t", "ok-tr", "ok-ta", "ok-tab", "ok-t1", "ok-t12", "ok-ta12", "ok-r", "ok-root", "bad-t",
      "bad-r", "one-t", "one-r", "aE-t", "aE-t1", "aE-r", "tE-t", "tE-tr", "tE-ta", "tE-tab", "tE-t1", "tE-t12",
      "tE-ta12", "tE-r", "tE-root"]),
    ("AHave", ["ok-t", "ok-tr", "ok-ta", "ok-tab", "ok-t1", "ok-t12", "ok-ta12", "ok-r", "ok-root", "bad-t",
      "bad-tr", "bad-ta", "bad-tab", "bad-t1", "bad-t12", "bad-ta12", "bad-r", "bad-root", "one-t", "one-tr",
      "one-ta", "one-tab", "one-t1", "one-t12", "one-ta12", "one-r", "one-root", "aE-t", "aE-tr", "aE-ta",
      "aE-tab", "aE-t1", "aE-t12", "aE-ta12", "aE-r", "aE-root", "tE-t", "tE-tr", "tE-ta", "tE-tab", "tE-t1",
      "tE-t12", "tE-ta12", "tE-r", "tE-root"]),
    ("ATermsH", ["ok-t", "ok-tr", "ok-ta", "ok-tab", "ok-t1", "ok-t12", "ok-ta12", "ok-r", "ok-root", "bad-t",
      "bad-tr", "bad-ta", "bad-tab", "bad-t1", "bad-t12", "bad-ta12", "bad-r", "bad-root", "one-t", "one-tr",
      "one-ta", "one-tab", "one-t1", "one-t12", "one-ta12", "one-r", "one-root", "aE-t", "aE-tr", "aE-ta",
      "aE-tab", "aE-t1", "aE-t12", "aE-ta12", "aE-r", "aE-root", "tE-t", "tE-tr", "tE-ta", "tE-tab", "tE-t1",
      "tE-t12", "tE-ta12", "tE-r", "tE-root"]),
    ("APre", ["first-t", "first-tr", "first-ta", "first-tab", "first-t1", "first-t12", "first-ta12", "first-r",
      "firstBad-t", "firstBad-ta", "firstBad-t1", "firstBad-r", "second-t", "second-tr", "second-ta", "second-tab",
      "second-t1", "second-t12", "second-ta12", "second-r", "second-root", "second-tz", "second-tzr",
      "secondBad-t", "secondBad-tr", "secondBad-ta", "secondBad-tab", "secondBad-t1", "secondBad-t12",
      "secondBad-ta12", "secondBad-r"]),
    ("FProd", ["match-t", "match-ta", "match-t1", "match-r", "miss-t", "miss-ta", "miss-t1", "miss-r", "one-t",
      "one-ta", "one-t1", "one-r", "tE-r", "none0-t", "none0-ta", "none0-t1", "none0-r", "none5-t", "none5-ta",
      "none5-t1", "none5-r"]),
    ("FFirst", ["match-t", "match-r", "miss-t", "miss-r", "one-t", "one-r", "tE-r", "none0-t", "none0-t1",
      "none0-r", "none5-t", "none5-t1", "none5-r"]),
    ("FCount", ["match-t", "match-t1", "match-t12", "match-ta12", "match-r", "miss-t", "miss-t1", "miss-t12",
      "miss-ta12", "miss-r", "one-t", "one-t1", "one-t12", "one-ta12", "one-r", "tE-r", "none0-t", "none0-t1",
      "none0-t12", "none0-ta12", "none0-r", "none5-t", "none5-t1", "none5-t12", "none5-ta12", "none5-r"]),
    ("FHave", ["neg-t", "neg-tr", "neg-ta", "neg-tab", "neg-t1", "neg-t12", "neg-ta12", "neg-r", "neg-root",
      "pos-r", "one-t", "one-tr", "one-ta", "one-tab", "one-t1", "one-t12", "one-ta12", "one-r", "one-root",
      "tE-r", "none0-t", "none0-tr", "none0-ta", "none0-tab", "none0-t1", "none0-t12", "none0-ta12", "none0-r",
      "none0-root", "aNeg-t"])].map (fun (name, rows) => (name, some rows)) := by
  native_decide

/-- Full validation agrees with `sampleAcceptance` on every row. -/
example : controls.all fun (_, c) =>
    (SampleAcceptanceCapture.agreed c.model c.request c.artifact).any (·.all fun (lean, kernel) => lean == kernel) := by
  native_decide

/-- Every row's partial rule messages, pointers included, and generated findings agree with the Kernel's. -/
example : controls.all fun (_, c) =>
    (partialMessages c.model c.request c.artifact).any (·.all fun (_, lean, kernel) => lean == kernel) &&
    (partialGeneratedFindings c.model c.request c.artifact).any (·.all fun (_, lean, kernel) => lean == kernel) := by
  native_decide

end A12Kernel.Dm.PartialComputedAggregateLocks
