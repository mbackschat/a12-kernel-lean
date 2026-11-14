module

public import A12Kernel.Semantics.DateTimeDifference
public meta import A12Kernel.Semantics.DateTimeDifference
public import A12Kernel.Semantics.BerlinTimeZone
public meta import A12Kernel.Semantics.BerlinTimeZone

@[expose] public section

/-! # Resolved DateTime-difference executable locks

These cases start after both DateTime operands have been resolved to exact instants. They lock authored argument order, truncation toward zero, physical elapsed time across the Berlin overlap, and the non-additivity introduced by per-operation truncation.
-/

namespace A12Kernel.Conformance.DateTimeDifference

open A12Kernel

private def instant (epochSecond : Int) : Instant :=
  Instant.ofEpochSecond epochSecond

private def instantMillis (epochMillis : Int) : Instant := { epochMillis }

private def dateTime (year : Int) (month day hour minute second : Nat)
    (admissible :
      (LocalDateTime.ofYmdHms? year month day hour minute second).isSome) :
    LocalDateTime :=
  (LocalDateTime.ofYmdHms? year month day hour minute second).get admissible

/- The positive 5 h 30 m 15 s span truncates independently in each unit. -/
example :
    (instant 0).difference .hours (instant 19815) = 5 := by
  native_decide

example :
    (instant 0).difference .minutes (instant 19815) = 330 := by
  native_decide

example :
    (instant 0).difference .seconds (instant 19815) = 19815 := by
  native_decide

/- Argument order is second minus first; negative fractions truncate toward zero, not toward minus infinity. -/
example :
    (instant 19815).difference .hours (instant 0) = -5 := by
  native_decide

example :
    (instant 19815).difference .minutes (instant 0) = -330 := by
  native_decide

example :
    (instant 19815).difference .seconds (instant 0) = -19815 := by
  native_decide

/- The kernel divides the exact epoch-millisecond delta, so sub-second `Now` residuals truncate only at the selected operation. -/
example :
    (instantMillis 0).difference .seconds (instantMillis 999) = 0 ∧
      (instantMillis 0).difference .seconds (instantMillis 1000) = 1 ∧
      (instantMillis 1001).difference .seconds (instantMillis 0) = -1 := by
  native_decide

/- The selected Berlin autumn endpoints are three physical hours apart despite two wall-clock hours. -/
example :
    (do
      let first ← EuropeBerlinProfile.resolveLocal?
        (dateTime 2024 10 27 1 30 0 (by native_decide))
      let second ← EuropeBerlinProfile.resolveLocal?
        (dateTime 2024 10 27 3 30 0 (by native_decide))
      pure (first.difference .hours second)) =
        some 3 := by
  native_decide

/- A fresh ambiguous 02:30 takes the earlier, daylight-side offset, 60 minutes after fresh 01:30 (spec/05 §5; a12-dmkits `DstTimeZoneDiffTest`). -/
example :
    (do
      let first ← EuropeBerlinProfile.resolveLocal?
        (dateTime 2024 10 27 1 30 0 (by native_decide))
      let second ← EuropeBerlinProfile.resolveLocal?
        (dateTime 2024 10 27 2 30 0 (by native_decide))
      pure (first.difference .minutes second)) =
        some 60 := by
  native_decide

/- Chained instant arithmetic reaches daylight-side 02:30, the instant a fresh 02:30 now resolves to as well, so the difference is zero (spec/05 §5). -/
example :
    (do
      let first ← EuropeBerlinProfile.resolveLocal?
        (dateTime 2024 10 27 1 30 0 (by native_decide))
      let second ← EuropeBerlinProfile.resolveLocal?
        (dateTime 2024 10 27 2 30 0 (by native_decide))
      pure ((first.shiftHours 1).difference .minutes second)) =
        some 0 := by
  native_decide

/- Per-operation truncation means differences cannot be added after independently rounding each segment. -/
example :
    (instant 0).difference .hours (instant 3599) +
        (instant 3599).difference .hours (instant 7198) ≠
      (instant 0).difference .hours (instant 7198) := by
  native_decide

end A12Kernel.Conformance.DateTimeDifference
