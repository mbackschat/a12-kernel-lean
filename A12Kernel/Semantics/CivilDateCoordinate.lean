module

public import A12Kernel.Semantics.FullDate

@[expose] public section

/-! # Civil Date coordinate

This module owns the proleptic-Gregorian whole-day coordinate shared by Date and DateTime semantics. The coordinate origin affects representation only; elapsed-day and ordering consumers depend on its differences. Parsing, zones, value provenance, and arithmetic result admission remain separate.
-/

namespace A12Kernel

namespace CivilDate

/-- Complete proleptic-Gregorian days preceding the supplied positive-era year. -/
def daysBeforeYear (year : Int) : Int :=
  let previous := year - 1
  previous * 365 + previous.tdiv 4 - previous.tdiv 100 + previous.tdiv 400

/-- Complete days before a month boundary. Semantic uses are `1..12`; proofs also use `13` as the exclusive end-of-year boundary. -/
def daysBeforeMonth (year : Int) (month : Nat) : Nat :=
  (List.range (month - 1)).foldl (fun total offset =>
    total + (DateParts.daysInMonth? year (offset + 1)).getD 0) 0

/-- Zero-based position within the civil year. -/
def dayOffset (date : CivilDate) : Int :=
  (daysBeforeMonth date.parts.year date.parts.month : Int) +
    (date.parts.day : Int) - 1

/-- Proleptic-Gregorian day coordinate relative to 1970-01-01. -/
def unixEpochDay (date : CivilDate) : Int :=
  daysBeforeYear date.parts.year + date.dayOffset - 719162

namespace EpochInverse

/-- Locate a zero-based day inside one Gregorian year, scanning at most one complete 400-year era. -/
private def locateYear : Nat → Int → Nat → Option (Int × Nat)
  | 0, _, _ => none
  | fuel + 1, year, remaining =>
      let yearLength := if DateParts.isLeapYear year then 366 else 365
      if remaining < yearLength then some (year, remaining)
      else locateYear fuel (year + 1) (remaining - yearLength)

/-- Locate a one-based month/day inside one already selected Gregorian year. -/
private def locateMonth : Nat → Int → Nat → Nat → Option (Nat × Nat)
  | 0, _, _, _ => none
  | fuel + 1, year, month, remaining =>
      match DateParts.daysInMonth? year month with
      | none => none
      | some monthLength =>
          if remaining < monthLength then some (month, remaining + 1)
          else locateMonth fuel year (month + 1) (remaining - monthLength)

end EpochInverse

/-- Invert the Gregorian day coordinate with at most 400 year steps and 12 month steps. Coordinates before the positive era fail closed. -/
@[no_expose] def ofUnixEpochDay? (epochDay : Int) : Option CivilDate :=
  let absoluteDay := epochDay + 719162
  if absoluteDay < 0 then
    none
  else
    let era := absoluteDay / 146097
    let dayInEra := Int.toNat (absoluteDay % 146097)
    match EpochInverse.locateYear 400 (era * 400 + 1) dayInEra with
    | none => none
    | some (year, dayInYear) =>
        match EpochInverse.locateMonth 12 year 1 dayInYear with
        | none => none
        | some (month, day) => CivilDate.ofYmd? year month day

/-- The next real civil day. Returning `Option` keeps the executable constructor on the same checked boundary as `ofYmd?`; every `CivilDate` is proved to have a successor. -/
def next? (date : CivilDate) : Option CivilDate :=
  let parts := date.parts
  match DateParts.daysInMonth? parts.year parts.month with
  | none => none
  | some lastDay =>
      if parts.day < lastDay then
        CivilDate.ofYmd? parts.year parts.month (parts.day + 1)
      else if parts.month < 12 then
        CivilDate.ofYmd? parts.year (parts.month + 1) 1
      else
        CivilDate.ofYmd? (parts.year + 1) 1 1

end CivilDate

namespace FullDate

/-- Gregorian day coordinate of an admitted full Date value. -/
def unixEpochDay (date : FullDate) : Int :=
  date.civil.unixEpochDay

end FullDate

namespace DateParts

/-- Whole 400-year cycles that lift `year` onto the positive era, where `CivilDate` lives.

    The proleptic calendar repeats every 400 years, 146097 days, so a translation by whole cycles keeps
    every month length, leap year and day difference. That lets the runtime calendar reach year zero and
    below, which `java.time` reads as ordinary proleptic years, without widening `CivilDate`, whose
    positive-era reality the stored-value route relies on to refuse a year `0000`. -/
def eraLift (year : Int) : Int :=
  if 0 < year then 0 else (-year) / 400 + 1

/-- The day coordinate relative to 1970-01-01 of a real proleptic date in any year, `none` for an unreal
month or day. -/
def prolepticEpochDay? (parts : DateParts) : Option Int := do
  let lift := eraLift parts.year
  let date ← CivilDate.ofYmd? (parts.year + 400 * lift) parts.month parts.day
  pure (date.unixEpochDay - lift * 146097)

/-- The proleptic date at a day coordinate relative to 1970-01-01, in any year. -/
def ofProlepticEpochDay? (epochDay : Int) : Option DateParts := do
  let absoluteDay := epochDay + 719162
  let lift := if 0 ≤ absoluteDay then 0 else (-absoluteDay) / 146097 + 1
  let date ← CivilDate.ofUnixEpochDay? (epochDay + lift * 146097)
  pure { date.parts with year := date.parts.year - 400 * lift }

end DateParts

end A12Kernel
