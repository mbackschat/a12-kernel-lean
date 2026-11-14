module

public import A12Kernel.Reference.Dm.ComputeCapture
public meta import A12Kernel.Reference.Dm.ComputeCapture

@[expose] public section

/-! # A power's scale-range raise ends a computation wherever the computation reaches it

[spec/04 §3](../../../spec/04-numbers-and-decimals.md#3-arithmetic-domain-failures-are-consumer-sensitive)
states that a raise ends a computation's evaluation and leaves its Number target invalid with
`berechnungsWertFehler`. The [raise-placement capture](../../../evidence/kernel-31.3.1/captures/raise-placement-2026-11-13/MANIFEST.sha256)
measures that outside the operation's own arithmetic, in the model `SumRaise`: `999999999999999` raised
through three nested powers whose last two exponents are 1000 and 144 overflows, as in the
[power-range capture](../../../docs/sources/kernel-31-calibration-probes.md#src-power-scale-range).

| Target | Where the raise is reached | Raising rows | Outcome there |
|---|---|---|---|
| `SumT` | a `SumOfTerms` term over the repeatable `Rows`, first exponent `[Rows/X]` | `sum-raise`, `sum-mixed` | no value, `berechnungsWertFehler`; a division by zero there is instead skipped |
| `HavT` | the `Having` filter of a `Sum` over `Rows` | `sum-raise`, `sum-mixed` | no value, `berechnungsWertFehler` |
| `GuardT` | its first alternative's precondition, first exponent `[F1]` | `guard-raise` | no value, `berechnungsWertFehler`; the second alternative, which holds, is not reached |
| `ShortT` | the right side of an `And` whose left side is false | none | the raise is never reached, and the second alternative selects |

Each target's status probe `[T] + 1` has no value on the raising rows, so the raise poisons its readers.
The controls `sum-control` and `guard-control` set every first exponent to 0. -/

namespace A12Kernel.Dm.RaisePlacementLocks

open ComputeCapture

/-- `SumRaise.json` agrees with the Kernel's computed outcomes and formal-error channel on every row. -/
example : agreed
    (include_str "../../../evidence/kernel-31.3.1/captures/raise-placement-2026-11-13/SumRaise.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/raise-placement-2026-11-13/request-SumRaise.json")
    (include_str "../../../evidence/kernel-31.3.1/captures/raise-placement-2026-11-13/artifact-SumRaise.json") = true := by
  native_decide

end A12Kernel.Dm.RaisePlacementLocks
