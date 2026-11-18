module

public import A12Kernel.Elaboration.FullDateInput
public import A12Kernel.Semantics.CalendarExpression
public import A12Kernel.Semantics.Observation
public import A12Kernel.Semantics.TemporalFormat
public import A12Kernel.Elaboration.Flat.Types

public section

/-! # Checked DateRange declaration and stored-text ingestion

This module owns the eight admitted DateRange input profiles and retains empty placement and distinct formal causes. Model-wide declared conversion, shared formatting and target checking are owned by `DateRangeRuntimeInput`. Anchored endpoints resolve classified components without imposing a second storage floor; unanchored uninterpreted ranges retain component identity. Wider lexical syntax and zones remain separate capabilities.
-/

namespace A12Kernel

inductive CanonicalDateRangeFieldError where
  | notDateRange (path : List String) (actual : FieldKind)
  | unsupportedPolicy (path : List String) (format separator : String)
  | incoherentCore
  deriving Repr, DecidableEq

/-- One DateRange declaration with its field identity and coherent policy recovered once for every checked input profile. -/
structure CheckedDateRangeFieldPolicy where
  private mk ::
  declaration : FlatFieldDecl
  field : FlatDateRangeField
  policy : DateRangeDeclarationPolicy
  fieldOwned : declaration.toDateRangeField? = some field
  policyOwned : declaration.toDateRangeDeclarationPolicy? = some policy

/-- Recover the shared DateRange field and declaration policy before a consumer selects its supported input profile. -/
private def certifyDateRangeFieldPolicy (declaration : FlatFieldDecl) :
    Except CanonicalDateRangeFieldError CheckedDateRangeFieldPolicy :=
  match hField : declaration.toDateRangeField? with
  | none => .error (.notDateRange declaration.path
      declaration.policy.kind)
  | some field =>
      match hPolicy : declaration.toDateRangeDeclarationPolicy? with
      | none => .error .incoherentCore
      | some policy => .ok {
          declaration
          field
          policy
          fieldOwned := hField
          policyOwned := hPolicy }

/-- One DateRange declaration with its exact field identity, policy, and full-year parser selected once. -/
structure CheckedCanonicalDateRangeField extends CheckedDateRangeFieldPolicy where
  private mk ::
  format : DateRangeFormat
  formatOwned : DateRangeFormat.ofPolicy? policy = some format

/-- Certify one full-year declaration without imposing direct-versus-repeatable addressing; each consumer owns that separate shape gate. -/
def certifyCanonicalDateRangeField (declaration : FlatFieldDecl) :
    Except CanonicalDateRangeFieldError CheckedCanonicalDateRangeField := do
  let checked ← certifyDateRangeFieldPolicy declaration
  match hFormat : DateRangeFormat.ofPolicy? checked.policy with
  | none => throw (.unsupportedPolicy declaration.path
      checked.policy.format checked.policy.separator)
  | some format => pure { checked with format, formatOwned := hFormat }

/-- Stored DateRange presentations classified by the checked-document route and reused as checked target profiles. Parsing and exact-or-yearless cell construction remain input-owned. A constructor names one stored presentation rather than one component shape: two constructors retain a month pair and two retain a month/day pair, because the declared separator and endpoint spelling change the stored text without changing the retained components. -/
inductive DateRangeInputFormat where
  | exact (format : DateRangeFormat)
  | yearFragment
  | yearMonthFragment
  | yearlessMonth
  | yearlessMonthDay
  /-- `dd.MM` with dash, whose endpoints spell day before month. -/
  | yearlessDayMonthDotted
  deriving Repr, DecidableEq

namespace DateRangeInputFormat

/-- Recognize every admitted declaration pair: the two exact full-Date policies, the slash-separated fragment policies, and the dotted variant that shares a fragment's components under a different stored spelling. An empty declared separator reads as `/` (spec/05 §8.1), so `MM` with it is the slash-separated month fragment; kernel 30.8.1 read it as a concatenation of the two months. -/
def ofPolicy? (policy : DateRangeDeclarationPolicy) : Option DateRangeInputFormat :=
  match DateRangeFormat.ofPolicy? policy with
  | some format => some (.exact format)
  | none =>
      if policy.format == "yyyy" && policy.runtimeSeparator == "/" then
        some .yearFragment
      else if policy.format == "yyyy-MM" && policy.runtimeSeparator == "/" then
        some .yearMonthFragment
      else if policy.format == "MM" && policy.runtimeSeparator == "/" then
        some .yearlessMonth
      else if policy.format == "MM-dd" && policy.runtimeSeparator == "/" then
        some .yearlessMonthDay
      else if policy.format == "dd.MM" && policy.runtimeSeparator == "-" then
        some .yearlessDayMonthDotted
      else
        none

/-- Whether the declared endpoints carry a year of their own. This is the declaration's own
component set, independent of any model: a yearless profile gains a year only from a configured
Base Year, and the consuming operator decides whether that completion counts. -/
def includesYear : DateRangeInputFormat → Bool
  | .exact _ | .yearFragment | .yearMonthFragment => true
  | .yearlessMonth | .yearlessMonthDay | .yearlessDayMonthDotted => false

/-- The date components one stored DateRange profile exposes. A DateRange declaration carries no wall-time component, so only the three calendar halves vary, and two profiles expose the same set exactly when their lexical spellings retain the same components: both full-Date spellings, both month-only spellings, and both day-and-month spellings agree. -/
def components : DateRangeInputFormat → TemporalComponents
  | .exact _ => TemporalComponents.fullDate
  | .yearFragment =>
      { TemporalComponents.fullDate with month := false, day := false }
  | .yearMonthFragment => { TemporalComponents.fullDate with day := false }
  | .yearlessMonth =>
      { TemporalComponents.fullDate with year := false, day := false }
  | .yearlessMonthDay | .yearlessDayMonthDotted =>
      { TemporalComponents.fullDate with year := false }

end DateRangeInputFormat

/-- One DateRange declaration with any checked-document input profile selected once. -/
structure CheckedDateRangeInputField extends CheckedDateRangeFieldPolicy where
  private mk ::
  format : DateRangeInputFormat
  formatOwned : DateRangeInputFormat.ofPolicy? policy = some format

/-- Certify one of the eight checked-document DateRange input profiles without imposing an addressing shape. -/
def certifyDateRangeInputField (declaration : FlatFieldDecl) :
    Except CanonicalDateRangeFieldError CheckedDateRangeInputField := do
  let checked ← certifyDateRangeFieldPolicy declaration
  match hFormat : DateRangeInputFormat.ofPolicy? checked.policy with
  | none => throw (.unsupportedPolicy declaration.path
      checked.policy.format checked.policy.separator)
  | some format => pure { checked with format, formatOwned := hFormat }

/-- Decode one fixed-width ASCII component. -/
private def parseDateRangeComponent? (width : Nat) (text : String) : Option Nat :=
  if text.length = width then parseAsciiNatural? text else none

/-- Split one range token while retaining the established missing-separator versus malformed-shape precedence. -/
private def splitDateRange (separator text : String) :
    Except BaseFormalCause (String × String) :=
  match text.splitOn separator with
  | [_] => throw .dateRangeSeparator
  | [startText, finishText] => pure (startText, finishText)
  | _ => throw .dateRangeFormat

/-- Split a range token for document conversion, which reads the first two pieces and ignores any
further ones, so `01.01.2024-31.12.2024-x` converts and is stored as its two-endpoint rendering. The
formal check's own split stays exact; an empty first or second piece fails conversion, leaving the raw
text to that check (FC2 domain capture, kernel 31.3.1). -/
private def splitConvertedDateRange (separator text : String) :
    Except BaseFormalCause (String × String) :=
  match text.splitOn separator with
  | startText :: finishText :: _ => pure (startText, finishText)
  | _ => throw .dateRangeSeparator

private def requireDateRangeFormat : Option α → Except BaseFormalCause α
  | some value => pure value
  | none => throw .dateRangeFormat

namespace DateRangeFormat

/-- Reuse the scalar full-Date parser selected by each exact DateRange presentation. -/
private def endpointFormat : DateRangeFormat → FullDateTargetFormat
  | .isoSlash => .yearMonthDayDashes
  | .dayMonthYearDash => .dayMonthYearDots

/-- Decode one endpoint through the exact component order and the model zone's stored-label reality check of the selected presentation. The universal floor is deliberately later because it has its own DateRange cause and precedence. -/
private def parseEndpoint? (format : DateRangeFormat) (profile : ModelZone.ConcreteProfile)
    (text : String) : Option DateParts :=
  format.endpointFormat.parseParts? profile text

/-- Parse and formally classify both endpoint labels before model-zone resolution. Separator absence wins first; malformed split shape or endpoint format/calendar reality comes second, endpoint order third, and the universal floor last. -/
private def parseCivilRange (format : DateRangeFormat) (profile : ModelZone.ConcreteProfile)
    (text : String) : Except BaseFormalCause (CivilDate × CivilDate) := do
  let (startText, finishText) ← splitDateRange format.separator text
  let start ← match format.parseEndpoint? profile startText with
    | some start => pure start
    | none => throw .dateRangeFormat
  let finish ← match format.parseEndpoint? profile finishText with
    | some finish => pure finish
    | none => throw .dateRangeFormat
  -- Order and floor compare the endpoints as read: under UTC a Julian leap day reads as its Julian
  -- instant's proleptic label, so `29.02.1500-01.03.1500` is inverted (FC2 domain capture).
  let (start, finish) := (profile.readStoredParts start, profile.readStoredParts finish)
  if decide (finish.Before start) then
    throw .dateRangeInvalid
  else if decide (start.Before CivilDate.gregorianFloor.parts) then
    throw .dateRangeTooEarly
  else do
    let startDate ← requireDateRangeFormat (CivilDate.ofParts? start)
    let finishDate ← requireDateRangeFormat (CivilDate.ofParts? finish)
    pure (startDate, finishDate)

end DateRangeFormat

/-- Resolve an already admitted civil range to the shared exact stored carrier. -/
private def resolveCivilRange (profile : ModelZone.ConcreteProfile)
    (start finish : CivilDate) : Except DateRangeInputError RawCell := do
  let startValue ← match profile.resolveStoredDate? start with
    | some value => pure value
    | none => throw (.unresolvableEndpoint start.parts)
  let finishValue ← match profile.resolveStoredDate? finish with
    | some value => pure value
    | none => throw (.unresolvableEndpoint finish.parts)
  pure (.parsed (.dateRange (.exact { start := startValue, finish := finishValue })))

namespace DateRangeInputFormat

private def parseYear? (text : String) : Option Int := do
  let year ← parseDateRangeComponent? 4 text
  pure (Int.ofNat year)

private def parseMonth? (text : String) : Option Nat := do
  let month ← parseDateRangeComponent? 2 text
  if 1 ≤ month && month ≤ 12 then some month else none

/-- Parse a year-only range and apply the same separator, shape, order, and floor precedence as exact stored ranges. -/
private def parseYearRange (separator text : String) :
    Except BaseFormalCause (CivilDate × CivilDate) := do
  let (startText, finishText) ← splitDateRange separator text
  let startYear ← requireDateRangeFormat (parseYear? startText)
  let finishYear ← requireDateRangeFormat (parseYear? finishText)
  let start ← requireDateRangeFormat (CivilDate.ofYmd? startYear 1 1)
  let finish ← requireDateRangeFormat (CivilDate.ofYmd? finishYear 12 31)
  if decide (finish.Before start) then
    throw .dateRangeInvalid
  else if decide (start.Before CivilDate.gregorianFloor) then
    throw .dateRangeTooEarly
  else
    pure (start, finish)

private def parseYearMonth? (text : String) : Option (Int × Nat) :=
  match text.splitOn "-" with
  | [yearText, monthText] => do
      pure (← parseYear? yearText, ← parseMonth? monthText)
  | _ => none

/- Parse a year-month range and complete each endpoint according to its authored range position. -/
private def parseYearMonthRange (separator text : String) :
    Except BaseFormalCause (CivilDate × CivilDate) := do
  let (startText, finishText) ← splitDateRange separator text
  let (startYear, startMonth) ← requireDateRangeFormat
    (parseYearMonth? startText)
  let (finishYear, finishMonth) ← requireDateRangeFormat
    (parseYearMonth? finishText)
  let start ← requireDateRangeFormat
    (CivilDate.ofYmd? startYear startMonth 1)
  let finishDay ← requireDateRangeFormat
    (DateParts.daysInMonth? finishYear finishMonth)
  let finish ← requireDateRangeFormat
    (CivilDate.ofYmd? finishYear finishMonth finishDay)
  if decide (finish.Before start) then
    throw .dateRangeInvalid
  else if decide (start.Before CivilDate.gregorianFloor) then
    throw .dateRangeTooEarly
  else
    pure (start, finish)

private def parseMonthDay? (text : String) : Option MonthDayValue :=
  match text.splitOn "-" with
  | [monthText, dayText] => do
      let month ← parseDateRangeComponent? 2 monthText
      let day ← parseDateRangeComponent? 2 dayText
      let _ ← CivilDate.ofYmd? 2000 month day
      pure { month, day }
  | _ => none

/-- Decode one dotted endpoint whose components spell day before month. The leap probe year is the same one the slash-separated profile uses, so February 29 stays a real month/day label. -/
private def parseDayMonth? (text : String) : Option MonthDayValue :=
  match text.splitOn "." with
  | [dayText, monthText] => do
      let day ← parseDateRangeComponent? 2 dayText
      let month ← parseDateRangeComponent? 2 monthText
      let _ ← CivilDate.ofYmd? 2000 month day
      pure { month, day }
  | _ => none

/-- Decode one yearless range's endpoint labels without manufacturing a calendar year and without deciding their order. February 29 is admitted because it denotes a real month/day label in the Gregorian calendar. The stored presentation selects the split and the endpoint spelling; the retained component pair is shared, so the order rule can be applied once by the caller that knows whether a wrap is legal. Document conversion passes `converting` and reads the first two pieces only. -/
private def parseYearlessEndpoints (format : DateRangeInputFormat) (separator text : String)
    (converting : Bool := false) : Except BaseFormalCause DateRangeCellValue := do
  let (startText, finishText) ← if converting then splitConvertedDateRange separator text
    else splitDateRange separator text
  match format with
  | .yearFragment | .yearMonthFragment => throw .dateRangeFormat
  | .yearlessMonth =>
      let start ← requireDateRangeFormat (parseMonth? startText)
      let finish ← requireDateRangeFormat (parseMonth? finishText)
      pure (.yearlessMonth start finish)
  | .yearlessMonthDay =>
      let start ← requireDateRangeFormat (parseMonthDay? startText)
      let finish ← requireDateRangeFormat (parseMonthDay? finishText)
      pure (.yearlessMonthDay start finish)
  | .yearlessDayMonthDotted =>
      let start ← requireDateRangeFormat (parseDayMonth? startText)
      let finish ← requireDateRangeFormat (parseDayMonth? finishText)
      pure (.yearlessMonthDay start finish)
  | .exact _ => throw .dateRangeFormat

/-- Complete endpoint labels in their placed years, a day-and-month label judged real by the model zone's
stored-label reality. The formal-check year remains separate; month-only endpoints can precede the
storage floor (KF276). -/
private def completedParts (profile : ModelZone.ConcreteProfile) (startYear finishYear : Int) :
    DateRangeCellValue → Except BaseFormalCause (DateParts × DateParts)
  | .yearlessMonth start finish => do
      let lastDay ← requireDateRangeFormat (DateParts.daysInMonth? finishYear finish)
      pure ({ year := startYear, month := start, day := 1 },
        { year := finishYear, month := finish, day := lastDay })
  | .yearlessMonthDay start finish => do
      let left : DateParts := { year := startYear, month := start.month, day := start.day }
      let right : DateParts := { year := finishYear, month := finish.month, day := finish.day }
      if profile.storedLabelReal left && profile.storedLabelReal right then
        pure (left, right)
      else throw .dateRangeFormat
  | .exact _ => throw .dateRangeFormat

end DateRangeInputFormat

private def classifyExactFragmentRange (zoneId text : String)
    (parseRange : String → Except BaseFormalCause (CivilDate × CivilDate)) :
    Except DateRangeInputError RawCell := do
  let profile ← match ModelZone.ConcreteProfile.ofId? zoneId with
    | some profile => pure profile
    | none => throw (.unsupportedZone zoneId)
  if text.isEmpty then
    pure .presentEmpty
  else
    match parseRange text with
    | .error cause => pure (.rejected cause)
    | .ok (start, finish) => resolveCivilRange profile start finish

/-- Select each endpoint's calendar year under a declared Base Year. An ordered pair takes that year twice, so every interpretation agrees on it; a wrapping pair takes the adjacent pair its interpretation selects, and has no placement at all without one. -/
def completionYears (interpretation : Option DateRangeYearInterpretation)
    (baseYear : Int) (yearless : DateRangeCellValue) : Option (Int × Int) :=
  if yearless.wrapsYearBoundary then
    interpretation.map (·.wrappingYears baseYear)
  else
    some (baseYear, baseYear)

/-- Decode the document's basic Date endpoints before shared runtime formatting. Missing
month/day defaults to 1 at this ingress, not the positional completion of an endpoint read
(spec/05 §8, `FieldValueConverter.parseDateRange`). Conversion preserves inverted pairs;
runtime formal checking applies to their subsequently formatted text. -/
def DateRangeInputFormat.parseBasicEndpoints (format : DateRangeInputFormat)
    (policy : DateRangeDeclarationPolicy) (baseYear : Int)
    (profile? : Option ModelZone.ConcreteProfile) (text : String) :
    Except BaseFormalCause (DateParts × DateParts) := do
  let pair : DateParts × DateParts ← match format with
    | .exact exactFormat => do
        -- Only the exact formats judge endpoint reality, which is zone-dependent (spec/05 §4). A model
        -- zone without a concrete profile cannot judge it, so conversion fails like any unreadable
        -- text and the raw text reaches the classifier, which refuses that zone.
        let some profile := profile? | throw .dateRangeFormat
        let (left, right) ← splitConvertedDateRange policy.runtimeSeparator text
        pure (← requireDateRangeFormat (exactFormat.parseEndpoint? profile left),
          ← requireDateRangeFormat (exactFormat.parseEndpoint? profile right))
    | .yearFragment => do
        let (left, right) ← splitConvertedDateRange policy.runtimeSeparator text
        pure ({ year := ← requireDateRangeFormat (DateRangeInputFormat.parseYear? left), month := 1, day := 1 },
          { year := ← requireDateRangeFormat (DateRangeInputFormat.parseYear? right), month := 1, day := 1 })
    | .yearMonthFragment => do
        let (left, right) ← splitConvertedDateRange policy.runtimeSeparator text
        let (leftYear, leftMonth) ← requireDateRangeFormat (DateRangeInputFormat.parseYearMonth? left)
        let (rightYear, rightMonth) ← requireDateRangeFormat (DateRangeInputFormat.parseYearMonth? right)
        pure ({ year := leftYear, month := leftMonth, day := 1 },
          { year := rightYear, month := rightMonth, day := 1 })
    | .yearlessMonth | .yearlessMonthDay | .yearlessDayMonthDotted => do
        let labels ← format.parseYearlessEndpoints policy.runtimeSeparator text (converting := true)
        match labels with
        | .yearlessMonth left right =>
            pure ({ year := baseYear, month := left, day := 1 },
              { year := baseYear, month := right, day := 1 })
        | .yearlessMonthDay left right =>
            let (leftYear, rightYear) :=
              (completionYears policy.interpretationOfYear baseYear labels).getD (baseYear, baseYear)
            pure ({ year := leftYear, month := left.month, day := left.day },
              { year := rightYear, month := right.month, day := right.day })
        | .exact _ => throw .dateRangeFormat
  if pair.1.isReal && pair.2.isReal then
    pure pair
  else throw .dateRangeFormat

/-- Place a decoded yearless pair under the model's Base Year and declared year interpretation.

Without a Base Year there is no anchor year to complete against, so the pair keeps its ordered component identity and a wrapping pair stays outside this field-local route under every interpretation. The Kernel's measured unconfigured result also depends on model declaration order through shared generated formats, a distinction this function does not receive. Under a Base Year the placement comes from `completionYears`, an uninterpreted wrapping pair staying in the Base Year, and the completed pair is checked as an exact range is: reality, order on the read labels, then the floor. The model zone is consulted only where a completion actually happens, so an unsupported zone is not refused on the uncompleted route.
-/
def resolveYearlessForModel (zoneId : String) (baseYear : Option Int)
    (interpretation : Option DateRangeYearInterpretation)
    (yearless : DateRangeCellValue) : Except DateRangeInputError RawCell :=
  match baseYear with
  | none =>
      if yearless.wrapsYearBoundary then .ok (.rejected .dateRangeInvalid)
      else .ok (.parsed (.dateRange yearless))
  | some year => do
      let profile ← match ModelZone.ConcreteProfile.ofId? zoneId with
        | some profile => pure profile
        | none => throw (.unsupportedZone zoneId)
      -- A stored day and month is a range format failure under every Base Year outside 1 to 9999, read
      -- unknown and poison like any other, where the same text in a Date reads as empty from 10000
      -- (src-fc2b-base-year-reads); a month-only range is not, its formal check reading no year.
      if (match yearless with | .yearlessMonthDay _ _ => true | _ => false) && (year < 1 || 9999 < year) then
        return .rejected .dateRangeFormat
      -- An uninterpreted wrapping pair stays in the Base Year, where the order check refuses it.
      let (startYear, finishYear) := (completionYears interpretation year yearless).getD (year, year)
      match DateRangeInputFormat.completedParts profile startYear finishYear yearless with
      | .error cause => pure (.rejected cause)
      | .ok (start, finish) =>
          -- Reality, then order on the read labels, then the floor, as an exact range is checked: under
          -- 2023 `01.03-29.02` is a format failure, and under UTC and 1500 `29.02-01.03` reads its
          -- Julian end as 10 March and is inverted (FC2 domain capture).
          let (start, finish) := (profile.readStoredParts start, profile.readStoredParts finish)
          -- KF276: only day/month formal parsing takes Base Year; month-only
          -- endpoint completion must not introduce a formal date-position failure.
          let checksPosition := match yearless with
            | .yearlessMonth _ _ => false
            | _ => true
          if decide (finish.Before start) then
            pure (.rejected .dateRangeInvalid)
          else if checksPosition && decide (start.Before CivilDate.gregorianFloor.parts) then
            pure (.rejected .dateRangeTooEarly)
          -- An endpoint completed below year 1 or past the millisecond `Date`, a month-only finish at its
          -- month's last day included, is admitted by the Kernel but faults on every read that completes it;
          -- with no representation for that cell yet, the endpoint is unresolvable and the document refused
          -- (src-fc2b-base-year-carriers).
          else if !(profile.constantReached start false && profile.constantReached finish false) then
            throw (.unresolvableEndpoint (if profile.constantReached start false then finish else start))
          else
            let startValue ← match profile.resolveCompletedDateParts? start with
              | some value => pure value
              | none => throw (.unresolvableEndpoint start)
            let finishValue ← match profile.resolveCompletedDateParts? finish with
              | some value => pure value
              | none => throw (.unresolvableEndpoint finish)
            pure (.parsed (.dateRange (.exact { start := startValue, finish := finishValue })))

/-- Classify one physical DateRange token under a declaration and model zone. Formal text failures are successful classifications carrying their exact cause; only unsupported semantic capability returns `Except.error`. -/
def classifyStoredDateRange (zoneId : String)
    (policy : DateRangeDeclarationPolicy) (text : String) :
    Except DateRangeInputError RawCell := do
  let format ← match DateRangeFormat.ofPolicy? policy with
    | some format => pure format
    | none => throw (.unsupportedPolicy policy.format policy.separator)
  let profile ← match ModelZone.ConcreteProfile.ofId? zoneId with
    | some profile => pure profile
    | none => throw (.unsupportedZone zoneId)
  if text.isEmpty then
    pure .presentEmpty
  else
    match format.parseCivilRange profile text with
    | .error cause => pure (.rejected cause)
    | .ok (start, finish) => resolveCivilRange profile start finish

/-- Classify all currently checked stored DateRange profiles. Year-bearing fragments are always exact; Base Year resolves the two shorter fragments to the existing exact carrier, while its absence retains their component identity. -/
def classifyStoredDateRangeForModel (zoneId : String) (baseYear : Option Int)
    (policy : DateRangeDeclarationPolicy) (text : String) :
    Except DateRangeInputError RawCell := do
  let format ← match DateRangeInputFormat.ofPolicy? policy with
    | some format => pure format
    | none => throw (.unsupportedPolicy policy.format policy.separator)
  match format with
  | .exact _ => classifyStoredDateRange zoneId policy text
  | .yearFragment =>
      classifyExactFragmentRange zoneId text
        (DateRangeInputFormat.parseYearRange policy.runtimeSeparator)
  | .yearMonthFragment =>
      classifyExactFragmentRange zoneId text
        (DateRangeInputFormat.parseYearMonthRange policy.runtimeSeparator)
  | .yearlessMonth | .yearlessMonthDay | .yearlessDayMonthDotted =>
      if text.isEmpty then
        pure .presentEmpty
      else
        match format.parseYearlessEndpoints policy.runtimeSeparator text with
        | .error cause => pure (.rejected cause)
        | .ok yearless =>
            resolveYearlessForModel zoneId baseYear policy.interpretationOfYear yearless

/-- Whether one checked input profile supplies exact full-Date endpoints under the model's optional Base Year. -/
def DateRangeInputFormat.supportsDirectBound
    (format : DateRangeInputFormat) (baseYear : Option Int) : Bool :=
  match format with
  | .exact _ | .yearFragment | .yearMonthFragment => true
  -- Every yearless presentation needs the model's Base Year to supply the missing
  -- year, and the declared spelling does not change that.
  | .yearlessMonth | .yearlessMonthDay | .yearlessDayMonthDotted => baseYear.isSome

/-- An interpreted endpoint exposes a full Date independently of declared spelling and Base Year
(CheckDatumBereichOpImpl, spec/05 §8). Uninterpreted endpoints retain their declared components. -/
def DateRangeDeclarationPolicy.endpointComponents (policy : DateRangeDeclarationPolicy)
    (format : DateRangeInputFormat) : TemporalComponents :=
  if policy.interpretationOfYear.isSome then TemporalComponents.fullDate else format.components

/-- Interpretation uses the model's configured or default runtime anchor, so it belongs to the
exact endpoint route even when the declaration itself omits year (spec/05 §8). -/
def DateRangeDeclarationPolicy.supportsExactBound (policy : DateRangeDeclarationPolicy)
    (format : DateRangeInputFormat) (baseYear : Option Int) : Bool :=
  policy.interpretationOfYear.isSome || format.supportsDirectBound baseYear

end A12Kernel
