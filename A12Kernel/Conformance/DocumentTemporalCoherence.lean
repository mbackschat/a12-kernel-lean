module

public import A12Kernel.Elaboration.CheckedDocument
public meta import A12Kernel.Elaboration.CheckedDocument
public import A12Kernel.Elaboration.CheckedDocumentTemporal
public meta import A12Kernel.Elaboration.CheckedDocumentTemporal

@[expose] public section

/-! # Placed-temporal-cell coherence locks

`CheckedDocument.temporallyCoherent` reports whether every supported placed temporal cell agrees with the
value its own classifier derives from its stored text, a precision-partial and a component-omitting Date
included. It is a property a consumer asks for, never a
construction gate, and these cases fix both halves of that boundary: what it detects, and what it
deliberately does not.

**Internal, not measured.** Nothing here reads a kernel output. Each case pins this project's own
representation decision, which is why the deliberately incoherent documents below are *asserted*
incoherent rather than left as an unexamined accident of a fixture. -/

namespace A12Kernel.Conformance.DocumentTemporalCoherence

open A12Kernel

private def dateField : FlatFieldDecl := {
  id := 1
  groupPath := ["Policy"]
  name := "EffectiveOn"
  policy := { kind := .temporal .date TemporalComponents.fullDate }
  temporalTargetPolicy := some { format := "yyyy-MM-dd", partialMode := .full } }

private def momentField : FlatFieldDecl := {
  id := 2
  groupPath := ["Policy"]
  name := "SignedAt"
  policy := { kind := .temporal .dateTime TemporalComponents.now }
  temporalTargetPolicy := some {
    format := "yyyy-MM-dd'T'HH:mm:ss", partialMode := .full } }

/-- A precision-partial Date, owned by the partial-Date classifier. -/
private def partialField : FlatFieldDecl := {
  id := 3
  groupPath := ["Policy"]
  name := "KnownMonth"
  policy := { kind := .temporal .date TemporalComponents.fullDate }
  temporalTargetPolicy := some {
    format := "yyyy-MM-dd", partialMode := .dayOptional } }

private def clockField : FlatFieldDecl := {
  id := 4
  groupPath := ["Policy"]
  name := "PickupAt"
  policy := { kind := .temporal .time TemporalComponents.time }
  temporalTargetPolicy := some { format := "HH:mm:ss", partialMode := .full } }

/-- Inconsistent date components and clock format, so no classifier certifies this declaration. -/
private def uncertifiedField : FlatFieldDecl := {
  id := 5
  groupPath := ["Policy"]
  name := "LooseDate"
  policy := { kind := .temporal .date TemporalComponents.fullDate }
  temporalTargetPolicy := some { format := "HH:mm:ss", partialMode := .full } }

/-- A `yyyy-MM` date fragment, owned by the component-omitting classifier. -/
private def fragmentField : FlatFieldDecl := {
  id := 7
  groupPath := ["Policy"]
  name := "CardExpiry"
  policy := { kind := .temporal .date TemporalComponents.fullDate }
  temporalTargetPolicy := some { format := "yyyy-MM", partialMode := .yearOptional } }

/-- A TIME declaration carrying a complete-date format. The Kernel's parser follows that format and
the declared kind supplies no fallback, so this cell stores a Date and the complete-Date classifier
owns it (`SPEC-2026-09-06-09`). -/
private def dateDeclaredClockField : FlatFieldDecl := {
  id := 6
  groupPath := ["Policy"]
  name := "RenewsOn"
  policy := { kind := .temporal .time TemporalComponents.fullDate }
  temporalTargetPolicy := some { format := "yyyy-MM-dd", partialMode := .full } }

private def model : FlatModel := {
  fields := [dateField, momentField, partialField, clockField, uncertifiedField,
    dateDeclaredClockField, fragmentField]
  timeZoneId := "Europe/Berlin" }

private def prepared :
    PreparedFlatStringContext model builtinStringPatternCompiler :=
  (prepareFlatStringContext { now := { epochMillis := 0 } }
    builtinStringPatternCompiler model).toOption.get (by native_decide)

/-- The value a certified Date declaration derives from `text`, so a coherent fixture is built the way a
real document is rather than by transcribing an instant. -/
private def canonicalDate (text : String) : RawCell :=
  match certifyFullDateInputField dateField with
  | .error _ => .rejected .dateFormat
  | .ok owner =>
      match owner.classifyStoredForModel model.timeZoneId text with
      | .ok raw => raw
      | .error _ => .rejected .dateFormat

private def canonicalMoment (text : String) : RawCell :=
  match certifyDateTimeInputField momentField with
  | .error _ => .rejected .dateFormat
  | .ok owner =>
      match owner.classifyStoredForModel model.timeZoneId text with
      | .ok raw => raw
      | .error _ => .rejected .dateFormat

private def coherent? (cells : List ClassifiedCellInput) : Option Bool := do
  let checked ←
    (checkDocument prepared "en_US" { instantiatedRows := [], cells }).toOption
  pure checked.temporallyCoherent

private def cell (field : FieldId) (stored : String) (raw : RawCell) :
    ClassifiedCellInput :=
  { address := { field, path := [] }, stored, raw }

/-- The same wall label as `momentField` carries, shifted by an exact millisecond remainder. -/
private def momentWithMillis (text : String) (remainder : Int) : RawCell :=
  match canonicalMoment text with
  | .parsed (.temporal (.dateTime instant parts clock)) =>
      .parsed (.temporal (.dateTime
        { epochMillis := instant.epochMillis + remainder } parts clock))
  | other => other

/- A document built the way a real one is: every placed value derived from its own stored text. Empty
and present-empty placements are coherent too, since emptiness is not a contradicted value. -/
example :
    coherent? [cell 1 "2024-02-29" (canonicalDate "2024-02-29"),
        cell 2 "2024-06-15T14:30:00" (canonicalMoment "2024-06-15T14:30:00")] =
      some true ∧
    coherent? [cell 1 "" .presentEmpty] = some true ∧
    coherent? [] = some true := by
  native_decide

/- A **formal rejection** is coherent when the stored text is the one that earns it, and incoherent when
the cell claims a different cause than the text produces. This is the arm that keeps a rejected cell from
being treated as unconstrained. -/
example :
    coherent? [cell 1 "2024-02-30" (canonicalDate "2024-02-30")] = some true ∧
    coherent? [cell 1 "2024-02-30" (.rejected .dateInvalid)] = some false ∧
    coherent? [cell 1 "2024-02-30" (.rejected .dateFormat)] = some true := by
  native_decide

/- **The separator the duplicate-value clause needs.** Two temporal cells may carry the same decoded date
under distinct stored texts, and equal stored text with different decoded values; both documents are
constructible, and both are reported incoherent. That is the whole point of a property rather than a
gate: the clause under `SPEC-2026-08-05-03` compares the stored text, so the disagreeing pair has to
remain expressible while still being recognisable as unreachable. -/
example :
    coherent? [cell 1 "2024-06-15" (canonicalDate "2024-01-01")] = some false ∧
    coherent? [cell 2 "2024-06-15T14:30:00"
      (canonicalMoment "2001-02-03T04:05:06")] = some false := by
  native_decide

/- **A sub-second remainder is coherent; a whole-hour disagreement is not.** Stored text cannot express
milliseconds, and this project already locks milliseconds surviving an exact shift, so a retained
remainder below one second is not a contradiction. An instant an hour away — a UTC-resolved label under
this non-UTC model zone — is one, so the tolerance does not quietly swallow a zone error. -/
example :
    coherent? [cell 2 "2024-06-15T14:30:00"
      (momentWithMillis "2024-06-15T14:30:00" 999)] = some true ∧
    coherent? [cell 2 "2024-06-15T14:30:00"
      (momentWithMillis "2024-06-15T14:30:00" (-999))] = some true ∧
    coherent? [cell 2 "2024-06-15T14:30:00"
      (momentWithMillis "2024-06-15T14:30:00" 1000)] = some false ∧
    coherent? [cell 2 "2024-06-15T14:30:00"
      (momentWithMillis "2024-06-15T14:30:00" 7200000)] = some false := by
  native_decide

/- **A precision-partial and a component-omitting Date are owned.** A partially known text holds the
`partialDate` arm carrying it, and a temporal value beside it is incoherent even at the interval's first
day; a fully known text holds its date. A fragment holds the earliest date its text denotes, so an
invented date beside `2024-06` is incoherent. -/
example :
    coherent? [cell 3 "2024-06-00" (.parsed (.partialDate "2024-06-00"))] = some true ∧
    coherent? [cell 3 "2024-06-00" (canonicalDate "2024-06-01")] = some false ∧
    coherent? [cell 3 "2024-06-15" (canonicalDate "2024-06-15")] = some true ∧
    coherent? [cell 3 "2024-06-15" (canonicalDate "2024-06-16")] = some false ∧
    coherent? [cell 7 "2024-06" (canonicalDate "2024-06-01")] = some true ∧
    coherent? [cell 7 "2024-06" (canonicalDate "1999-12-31")] = some false := by
  native_decide

/- A fully known partial text and a fragment are compared with the model-zone cell their date takes, by
instant as a complete Date is, not by date parts alone: the right parts at the epoch are incoherent on
both. -/
example :
    let misplaced (year month day : Nat) : RawCell := .parsed (.temporal (.date {
      instant := { epochMillis := 0 }
      parts := { year := (year : Int), month, day } }))
    coherent? [cell 3 "2024-06-15" (misplaced 2024 6 15)] = some false ∧
    coherent? [cell 7 "2024-06" (misplaced 2024 6 1)] = some false := by
  native_decide

/-- Whether a one-field model holding `stored` under a yearless fragment `format` reads coherent beside
the model-zone cell of the given date, in a model with the given Base Year. -/
private def yearlessCoherent? (baseYear : Option Int) (format stored : String)
    (year : Int) (month day : Nat) : Option Bool := do
  let field : FlatFieldDecl := {
    id := 1, groupPath := ["Policy"], name := "Due"
    policy := { kind := .temporal .date TemporalComponents.fullDate }
    temporalTargetPolicy := some { format, partialMode := .yearOptional } }
  let yearless : FlatModel := { fields := [field], timeZoneId := "Europe/Berlin", baseYear }
  let prepared ← (prepareFlatStringContext { now := { epochMillis := 0 } }
    builtinStringPatternCompiler yearless).toOption
  let profile ← ModelZone.ConcreteProfile.ofId? yearless.timeZoneId
  let date ← CivilDate.ofParts? { year, month, day }
  let value ← profile.resolveStoredDate? date
  let checked ← (checkDocument prepared "en_US" { instantiatedRows := [], cells := [
    { address := { field := 1, path := [] }, stored, raw := .parsed (.temporal (.date value)) }] }).toOption
  pure checked.temporallyCoherent

/- **A yearless fragment holds its Base Year's date, or the default year's.** With no Base Year an `MM`
value is coherent only in 2000, with Base Year 2011 only in 2011, and a February 29 is coherent under the
leap Base Year 2024. -/
example :
    yearlessCoherent? none "MM" "03" 2000 3 1 = some true ∧
    yearlessCoherent? none "MM" "03" 2011 3 1 = some false ∧
    yearlessCoherent? (some 2011) "MM" "03" 2011 3 1 = some true ∧
    yearlessCoherent? (some 2011) "MM" "03" 2000 3 1 = some false ∧
    yearlessCoherent? (some 2024) "MM-dd" "02-29" 2024 2 29 = some true := by
  native_decide

/- A clock now has an owning classifier; an inconsistent format/component declaration still has
none. Coherence reports the latter as uncovered rather than inventing a decoded value. -/
example :
    coherent? [cell 4 "14:30:00" (canonicalDate "1999-01-01")] = some false ∧
    coherent? [cell 5 "nonsense" (canonicalDate "1999-01-01")] = some true := by
  native_decide

private def canonicalClock (text : String) : RawCell :=
  match certifyTimeInputField clockField with
  | .error _ => .rejected .dateFormat
  | .ok owner => (owner.classifyStoredForModel model.timeZoneId text).toOption.getD
      (.rejected .dateFormat)

private def clockWithMillis (remainder : Int) : RawCell :=
  match canonicalClock "14:30:00" with
  | .parsed (.temporal (.time instant clock)) =>
      .parsed (.temporal (.time { epochMillis := instant.epochMillis + remainder } clock))
  | other => other

example : coherent? [cell 4 "14:30:00" (canonicalClock "14:30:00")] = some true ∧
    coherent? [cell 4 "14:30:00" (canonicalClock "15:30:00")] = some false ∧
    coherent? [cell 4 "2024-03-05" (.rejected .dateFormat)] = some true ∧
    coherent? [cell 4 "2024-03-05" (.rejected .dateInvalid)] = some false := by
  native_decide

example : [-999, 0, 999].all (fun remainder =>
    coherent? [cell 4 "14:30:00" (clockWithMillis remainder)] == some true) ∧
    [-3600000, -1000, 1000, 3600000].all (fun remainder =>
      coherent? [cell 4 "14:30:00" (clockWithMillis remainder)] == some false) := by
  native_decide

example :
    let changedClock := match canonicalClock "14:30:00", canonicalClock "15:30:00" with
      | .parsed (.temporal (.time instant _)), .parsed (.temporal (.time _ clock)) =>
          .parsed (.temporal (.time instant clock))
      | _, _ => RawCell.empty
    coherent? [cell 4 "14:30:00" changedClock] = some false := by
  native_decide

/- **The coverage limit is the declared component set, not the declared kind.** A TIME field declared
`yyyy-MM-dd` stores a Date, because the parser follows the format and the kind supplies no fallback,
so the complete-Date classifier owns that cell and a contradicted value there is detected. -/
example :
    coherent? [cell 6 "2024-06-15" (canonicalDate "2024-06-15")] = some true ∧
    coherent? [cell 6 "2024-06-15" (canonicalDate "1999-01-01")] = some false := by
  native_decide

end A12Kernel.Conformance.DocumentTemporalCoherence
