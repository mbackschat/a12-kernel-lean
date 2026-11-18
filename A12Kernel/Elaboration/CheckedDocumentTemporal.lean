module

public import A12Kernel.Elaboration.CheckedDocument

public section

/-! # Temporal coherence of a checked document

Whether every placed temporal cell agrees with what the model's own classifier derives from its stored
text, and the canonical cell that classifier makes. -/

namespace A12Kernel

/-- Whether a caller's temporal cell agrees with what the model's own classifier derives from its
stored text. This is **not** `RawCell` equality, and the difference is load-bearing: the stored text
fixes the wall-label components, the calendar provenance, and the *second*, but a retained instant may
carry a **sub-second remainder** the text cannot express — established behaviour this project already
tests, where milliseconds survive an exact shift until a target renderer drops them. So the instant is
compared to within one second and everything the text does determine is compared exactly. A whole-hour
disagreement, such as a UTC-resolved instant under a non-UTC model zone, still fails. -/
private def temporalCellAgrees (canonical actual : RawCell) : Bool :=
  let sameSecond (left right : Instant) : Bool :=
    (left.epochMillis - right.epochMillis).natAbs < 1000
  match canonical, actual with
  | .empty, .empty => true
  | .presentEmpty, .presentEmpty => true
  | .rejected expected, .rejected found => expected == found
  | .parsed (.temporal (.date expected)),
    .parsed (.temporal (.date found)) =>
      expected.parts == found.parts && sameSecond expected.instant found.instant
  | .parsed (.temporal (.dateTime expectedInstant expectedDate expectedTime)),
    .parsed (.temporal (.dateTime foundInstant foundDate foundTime)) =>
      expectedDate == foundDate && expectedTime == foundTime &&
        sameSecond expectedInstant foundInstant
  | .parsed (.temporal (.time expectedInstant expectedTime)),
    .parsed (.temporal (.time foundInstant foundTime)) =>
      expectedTime == foundTime && sameSecond expectedInstant foundInstant
  | _, _ => false

namespace CheckedDocument

/-- The cell a concrete date takes in the model zone, as the fragment read-back builds it, so a
classifier-completed date is compared with an actual cell by instant as well as by parts, exactly as a
complete Date is. -/
private def canonicalDateCell? (model : FlatModel) (date : CivilDate) : Option RawCell := do
  let profile ← ModelZone.ConcreteProfile.ofId? model.timeZoneId
  let value ← profile.resolveCompletedDateParts? date.parts
  pure (.parsed (.temporal (.date value)))

/-- The cell the owning classifier makes of a temporal declaration's stored text: `none` when no
classifier owns the declaration, and `some none` when one does but the text resolves to no instant in
the model zone. A precision-partial text that is only partly known is the `partialDate` arm carrying
that text; a component-omitting text is the earliest date it denotes. A clock uses the existing
Time classifier's model-zone anchor, regardless of the declaration's temporal kind. -/
def canonicalTemporalCell? (model : FlatModel) (declaration : FlatFieldDecl) (stored : String) :
    Option (Option RawCell) :=
  match declaration.policy.kind with
  | .temporal _ components =>
      match certifyPartialDateInputField declaration, certifyOmittingDateInputField declaration with
      | .ok owner, _ =>
          -- Calendar reality is zone-dependent (spec/05 §4), so a model zone outside the concrete
          -- profiles classifies nothing and the text resolves to no instant.
          some <| match ModelZone.ConcreteProfile.ofId? model.timeZoneId with
            | none => none
            | some profile =>
                match owner.classifyStored profile stored with
                | .presentEmpty => some .presentEmpty
                | .rejected cause => some (.rejected cause)
                | .admitted value => match value.value with
                  | .full date => canonicalDateCell? model date.civil
                  | .omittedDay _ | .omittedMonth _ | .omittedYear => some (.parsed (.partialDate stored))
      | .error _, .ok owner =>
          some <| match ModelZone.ConcreteProfile.ofId? model.timeZoneId with
            | none => none
            | some profile =>
                match owner.classifyStoredForModel profile model.baseYear stored with
                | .presentEmpty => some .presentEmpty
                | .rejected cause => some (.rejected cause)
                -- A completion below year 1 or past the millisecond `Date` is admitted by the Kernel but
                -- faults on every read that completes it; with no representation for that cell yet, it
                -- resolves to no instant and the document is refused (src-fc2b-base-year-carriers).
                | .admitted value => (value.earliestCivil? model.baseYearOrDefault).bind fun date =>
                    if profile.constantReached date.parts false then canonicalDateCell? model date else none
      | .error _, .error _ =>
          if components == TemporalComponents.fullDate then
            (certifyFullDateInputField declaration).toOption.map fun owner =>
              (owner.classifyStoredForModel model.timeZoneId stored).toOption
          else if components == TemporalComponents.now then
            (certifyDateTimeInputField declaration).toOption.map fun owner =>
              (owner.classifyStoredForModel model.timeZoneId stored).toOption
          else
            (certifyTimeInputField declaration).toOption.map fun owner =>
              (owner.classifyStoredForModel model.timeZoneId stored).toOption
  | _ => none

/-- Whether every placed temporal cell whose declaration a classifier owns agrees with the value that
classifier derives from that cell's **own** stored text.

**Deliberately a property a consumer asks for, not a construction gate.** `checkDocument` does enforce
stored/value correspondence for Boolean, Confirm, Number, and DateRange cells; temporal cells are the
documented exception, for two independent reasons.

The first is semantic. The duplicate-value clause compares a temporal cell's *exact stored text*, so the
case that pins which account that clause states needs two cells whose text and decoded value disagree —
`SPEC-2026-08-05-03` records whether a real model can store such a pair as its open residual. Making the
text a function of the value would delete the clause's own subject from the representation.

The second is coverage, and it is bounded by the declared format rather than the declared kind, because
the Kernel's parser follows the declared format with no fallback to the kind (`SPEC-2026-09-06-09`). Five
declaration families have an owning classifier: a complete Date, a complete DateTime, a precision-partial
Date, whose partially known text is the `partialDate` arm and whose fully known text is that date, and a
component-omitting Date or date fragment, whose value is the earliest date its text denotes, and a
clock at the bounded `HH:mm:ss` profile. A gate covering part of a family is one no consumer could
rely on, whereas a property may honestly report on the part it knows.

`true` therefore means: no cell on one of those five declaration families contradicts its stored text.
It does not certify an unsupported declaration and is not a claim that the kernel would produce this
document. -/
def temporallyCoherent (checked : CheckedDocument model) : Bool :=
  checked.source.cells.all fun input =>
    match model.lookupUniqueId input.address.field with
    | .error _ => true
    | .ok declaration =>
        match canonicalTemporalCell? model declaration input.stored with
        | none => true
        | some none => false
        | some (some canonical) => canonical == input.raw || temporalCellAgrees canonical input.raw

end CheckedDocument

end A12Kernel
