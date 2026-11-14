module

public import A12Kernel.Elaboration.ConstructedDateComponents
public meta import A12Kernel.Elaboration.ConstructedDateComponents

@[expose] public section

/-! # Checked constructed-Date component locks -/

namespace A12Kernel.Conformance.ConstructedDateComponents

open A12Kernel

private def componentField
    (id : FieldId) (constraints : NumericTargetConstraints)
    (info : NumField := { scale := 0, signed := false }) : FlatFieldDecl := {
  id
  groupPath := ["Order"]
  name := s!"DateComponent{id}"
  policy := { kind := .number info }
  numericTargetConstraints := constraints
}

private def dateModel (zoneId : String := "UTC") : FlatModel := {
  fields := [
    componentField 1 { maximum := some 31 },
    componentField 2 { maximum := some 12 },
    componentField 3 { maxStoredLength := some 4 },
    componentField 4 { maximum := some 22 },
    componentField 5 { maximum := some 99 }]
  timeZoneId := zoneId
}

private def temporalField (id : FieldId) (kind : TemporalKind)
    (components : TemporalComponents) : FlatFieldDecl := {
  id
  groupPath := ["Order"]
  name := s!"TemporalComponent{id}"
  policy := { kind := .temporal kind components }
}

private def formattedTemporalField (id : FieldId) (kind : TemporalKind)
    (components : TemporalComponents) (format : String) : FlatFieldDecl := {
  temporalField id kind components with
  temporalTargetPolicy := some { format }
}

private def yearOnlyComponents : TemporalComponents := {
  year := true
  month := false
  day := false
  hour := false
  minute := false
  second := false
}

private def stringComponentField (id : FieldId) (maximum : Nat)
    (pattern : String := "[0-9]+") : FlatFieldDecl := {
  id
  groupPath := ["Order"]
  name := s!"StringComponent{id}"
  policy := { kind := .string }
  stringPolicy := { maxLength := some maximum }
  stringPatternSource := some pattern
}

private def extractorModel (baseYear : Option Int := none) : FlatModel :=
  let base := dateModel "UTC"
  { base with
    fields := base.fields ++ [
      temporalField 10 .date TemporalComponents.fullDate,
      temporalField 11 .dateTime TemporalComponents.now,
      temporalField 12 .date {
        year := false
        month := true
        day := true
        hour := false
        minute := false
        second := false },
      temporalField 13 .time {
        year := false
        month := false
        day := false
        hour := true
        minute := false
        second := false },
      -- Two declarations whose kind and format disagree, in opposite directions. A same-kind
      -- source cannot separate a kind test from a component test, so the conjunct these refute
      -- survived every other row in this module.
      temporalField 14 .time TemporalComponents.fullDate,
      temporalField 15 .date TemporalComponents.time]
    baseYear }

private def stringModel : FlatModel :=
  let base := extractorModel
  { base with
    fields := base.fields ++ [
      stringComponentField 20 2,
      stringComponentField 21 2 "\\d{2}",
      stringComponentField 22 4 "[0-9]{4}",
      stringComponentField 23 2,
      stringComponentField 24 2,
      formattedTemporalField 30 .date yearOnlyComponents "yyyy",
      formattedTemporalField 31 .date
        TemporalComponents.fullDate "dd.MM.yyyy",
      formattedTemporalField 32 .dateTime
        TemporalComponents.now "yyyy",
      formattedTemporalField 33 .time yearOnlyComponents "yyyy",
      formattedTemporalField 34 .time
        TemporalComponents.fullDate "yyyy-MM-dd",
      formattedTemporalField 35 .dateTime
        TemporalComponents.fullDate "yyyy-MM-dd"] }

/- The exact Date declaration gate accepts the positional maximum or stored width with
   the declaration-default zero fractional scale, but rejects a positive fractional
   scale, an integer-digit cap, or a complete-year maximum below 1000. -/
example :
    let positiveFractional : FlatModel := {
      fields := [componentField 1 { maximum := some 31 }
        { scale := 1, signed := false }]
    }
    let wrongWidth : FlatModel := {
      fields := [componentField 1 { maxIntegerDigits := some 2 }]
    }
    let shortYear : FlatModel := {
      fields := [componentField 3 { maximum := some 999 }]
    }
    let boundedYear : FlatModel := {
      fields := [componentField 3 { maximum := some 1000 }]
    }
    (elaborateConstructedDateNumberField
        (dateModel "UTC") .day 1).isOk = true ∧
      (elaborateConstructedDateNumberField
        positiveFractional .day 1).isOk = false ∧
      (elaborateConstructedDateNumberField wrongWidth .day 1).isOk = false ∧
      (elaborateConstructedDateNumberField shortYear .year 3).isOk = false ∧
      (elaborateConstructedDateNumberField boundedYear .year 3).isOk = true := by
  native_decide

/- A legal but unsupported model zone fails before any Date component is read. -/
example :
    (match elaborateConstructedDateComponents
        (dateModel "Pacific/Apia") 1 2 3 with
    | .error (.unsupportedZone zoneId) => zoneId == "Pacific/Apia"
    | _ => false) = true := by
  native_decide

/- The two-argument form requires an explicit model Base Year and retains it as a
   fixed checked component rather than fabricating a field read. -/
private def baseYearOf? (model : FlatModel) : Option Int :=
  match elaborateConstructedDateBaseYearComponents model 1 2 with
  | .ok checked =>
      match checked.year with
      | .baseYear year => some year
      | .complete _ | .centuryAndShortYear _ _ => none
  | .error _ => none

example :
    baseYearOf? (dateModel "UTC") = none ∧
      baseYearOf? { dateModel "UTC" with baseYear := some 2024 } =
        some 2024 := by
  native_decide

/- Day admission precedes the missing-Base-Year rejection, matching the source checker. -/
example :
    (match elaborateConstructedDateBaseYearComponents
        (dateModel "UTC") 99 2 with
    | .error (.field .day _) => true
    | _ => false) = true := by
  native_decide

/- The split-year form admits the Century checker's flexible maximum but keeps the
   Short-Year maximum exact. -/
example :
    (elaborateConstructedDateCenturyComponents
      (dateModel "UTC") 1 2 4 5).isOk = true ∧
    (elaborateConstructedDateNumberField {
        dateModel "UTC" with
        fields := [componentField 4 { maximum := some 9 }]
      } .century 4).isOk = false ∧
    (elaborateConstructedDateNumberField {
        dateModel "UTC" with
        fields := [componentField 5 { maximum := some 98 }]
      } .shortYear 5).isOk = false := by
  native_decide

private def extractorDateIsOk (model : FlatModel)
    (day month : SurfaceConstructedDateSource)
    (year : SurfaceConstructedDateYear) : Bool :=
  (elaborateConstructedDateSources model { day, month, year }).isOk

/- Direct component extractors are position-specific. Complete Year may use the model's
   Base Year supplement, while neither split-year position admits an extractor. -/
example :
    extractorDateIsOk extractorModel
        (.extractor .day 10) (.extractor .month 11)
        (.complete (.extractor .year 10)) = true ∧
      extractorDateIsOk extractorModel
        (.extractor .month 10) (.constant "6")
        (.complete (.constant "1963")) = false ∧
      extractorDateIsOk extractorModel
        (.extractor .quarter 10) (.constant "6")
        (.complete (.constant "1963")) = false ∧
      extractorDateIsOk extractorModel
        (.extractor .day 13) (.constant "6")
        (.complete (.constant "1963")) = false ∧
      extractorDateIsOk extractorModel
        (.constant "15") (.constant "6")
        (.complete (.extractor .year 12)) = false ∧
      extractorDateIsOk (extractorModel (some 2024))
        (.constant "15") (.constant "6")
        (.complete (.extractor .year 12)) = true ∧
      extractorDateIsOk extractorModel
        (.constant "15") (.constant "6")
        (.centuryAndShortYear
          (.extractor .year 10) (.constant "63")) = false := by
  native_decide

/- The extractor gate reads the declared **format**'s components and never the declared kind,
Kernel-calibrated on both codegen strategies at the [difference-gate checkpoint](../../docs/sources/computation-placement-and-constant-probes.md#src-temporal-difference-gates-read-the-format).
A TIME-declared field formatted as a complete date exposes Day at this very position, while a
DATE-declared bare clock does not — so each kind appears on both sides of both outcomes and no row
reads as one kind being privileged. The conjunct these rows replaced refused the TIME-declared
admission on its declared kind alone. -/
example :
    let notAdmitted (field : FieldId) :=
      match elaborateConstructedDateExtractorField extractorModel .day .day
          field with
      | .error error =>
          error == .extractorDeclarationNotAdmitted .day .day field
      | .ok _ => false
    (elaborateConstructedDateExtractorField extractorModel .day .day
        14).isOk = true ∧
      (elaborateConstructedDateExtractorField extractorModel .day .day
        10).isOk = true ∧
      (elaborateConstructedDateExtractorField extractorModel .day .day
        11).isOk = true ∧
      notAdmitted 15 = true ∧
      notAdmitted 13 = true := by
  native_decide

/- Base Year is a complete Date source for all three matching constructor positions.
   A mismatched extractor, either split-year position, and missing model configuration
   remain static rejections. -/
example :
    extractorDateIsOk (extractorModel (some 2024))
        (.baseYearExtractor .day) (.baseYearExtractor .month)
        (.complete (.baseYearExtractor .year)) = true ∧
      extractorDateIsOk (extractorModel (some 2024))
        (.baseYearExtractor .month) (.constant "6")
        (.complete (.constant "1963")) = false ∧
      extractorDateIsOk extractorModel
        (.baseYearExtractor .day) (.constant "6")
        (.complete (.constant "1963")) = false ∧
      extractorDateIsOk (extractorModel (some 2024))
        (.constant "15") (.constant "6")
        (.centuryAndShortYear
          (.baseYearExtractor .year) (.constant "63")) = false := by
  native_decide

/- Both selected Base-Year range endpoints are complete fixed Dates beneath ordinary
   extraction. They retain the same matching-position and split-year gates as direct
   Base-Year extraction. -/
example :
    extractorDateIsOk (extractorModel (some 2024))
        (.baseYearRangeExtractor .start .day)
        (.baseYearRangeExtractor .finish .month)
        (.complete (.baseYearRangeExtractor .finish .year)) = true ∧
      extractorDateIsOk (extractorModel (some 2024))
        (.baseYearRangeExtractor .finish .month)
        (.constant "6") (.complete (.constant "1963")) = false ∧
      extractorDateIsOk extractorModel
        (.baseYearRangeExtractor .start .day)
        (.constant "6") (.complete (.constant "1963")) = false ∧
      extractorDateIsOk (extractorModel (some 2024))
        (.constant "15") (.constant "6")
        (.centuryAndShortYear
          (.baseYearRangeExtractor .finish .year)
          (.constant "63")) = false := by
  native_decide

/- `Today` is a complete dynamic Date beneath ordinary extraction. The extracted part
   must match its outer constructor position, and split-year positions remain closed. -/
example :
    extractorDateIsOk extractorModel
        (.todayExtractor .day) (.todayExtractor .month)
        (.complete (.todayExtractor .year)) = true ∧
      extractorDateIsOk extractorModel
        (.todayExtractor .month) (.constant "6")
        (.complete (.constant "1963")) = false ∧
      extractorDateIsOk extractorModel
        (.constant "15") (.constant "6")
        (.centuryAndShortYear
          (.todayExtractor .year) (.constant "63")) = false := by
  native_decide

/- `Now` is a complete dynamic DateTime beneath ordinary extraction. Its matching
   components are legal, but mismatched and split-year placements remain closed. -/
example :
    extractorDateIsOk extractorModel
        (.nowExtractor .day) (.nowExtractor .month)
        (.complete (.nowExtractor .year)) = true ∧
      extractorDateIsOk extractorModel
        (.nowExtractor .month) (.constant "6")
        (.complete (.constant "1963")) = false ∧
      extractorDateIsOk extractorModel
        (.constant "15") (.constant "6")
        (.centuryAndShortYear
          (.nowExtractor .year) (.constant "63")) = false := by
  native_decide

/- Pattern-backed String fields reuse the six exact checker-recognized digit sources at
   the position's complete stored width. Regex equivalence and a wrong width do not pass. -/
example :
    let admitted (position : ConstructedDateComponentPosition)
        (maximum : Nat) (pattern : String) :=
      let model : FlatModel := {
        fields := [stringComponentField 20 maximum pattern]
      }
      (elaborateConstructedDateSource model position (.stringField 20)).isOk
    ["[0-9]+", "[0-9]*", "\\d+", "\\d*"].all
        (admitted .day 2) = true ∧
      admitted .day 2 "[0-9]{2}" = true ∧
      admitted .day 2 "\\d{2}" = true ∧
      admitted .year 4 "[0-9]{4}" = true ∧
      admitted .year 4 "\\d{4}" = true ∧
      admitted .day 2 "[0-9]{1,2}" = false ∧
      admitted .day 3 "[0-9]+" = false ∧
      admitted .year 2 "[0-9]+" = false := by
  native_decide

/- String sources mix with fixed and extractor sources, and both split-year positions
   accept their own two-character String declarations. -/
example :
    extractorDateIsOk stringModel
        (.stringField 20) (.constant "6")
        (.complete (.extractor .year 10)) = true ∧
      extractorDateIsOk stringModel
        (.constant "15") (.stringField 21)
        (.complete (.stringField 22)) = true ∧
      extractorDateIsOk stringModel
        (.constant "15") (.constant "6")
        (.centuryAndShortYear
          (.stringField 23) (.stringField 24)) = true := by
  native_decide

/- A direct temporal field is a numeric constructor source only for complete Year and the exact
`yyyy` format, and the declared kind is no part of it — Kernel-calibrated at the
[difference-gate checkpoint](../../docs/sources/computation-placement-and-constant-probes.md#src-temporal-difference-gates-read-the-format).
All three date-bearing kinds declared `yyyy` are admitted; each declared another format is refused,
which isolates the format, and a `yyyy` declaration at Day, Month, or either split-year position is
refused, which isolates the position. Field 32's row read `false` while a `kind == .date` conjunct
stood here, so this case is where that conjunct's removal is visible. -/
example :
    let admitted (position : ConstructedDateComponentPosition)
        (field : FieldId) :=
      (elaborateConstructedDateSource stringModel position
        (.dateYearField field)).isOk
    admitted .year 30 = true ∧
      admitted .year 32 = true ∧
      admitted .year 33 = true ∧
      admitted .year 31 = false ∧
      admitted .year 34 = false ∧
      admitted .year 35 = false ∧
      admitted .day 30 = false ∧
      admitted .day 33 = false ∧
      admitted .month 30 = false ∧
      admitted .century 30 = false ∧
      admitted .shortYear 30 = false := by
  native_decide

private def constantDateIsOk (day month : String)
    (year : SurfaceConstructedDateYear) : Bool :=
  (elaborateConstructedDateSources (dateModel "UTC") {
    day := .constant day
    month := .constant month
    year
  }).isOk

/- Constant Day/Month have range but no width gate. Complete and split years retain
   their exact lexical widths and exclusive range ends. -/
example :
    constantDateIsOk "0001" "06" (.complete (.constant "1963")) = true ∧
      constantDateIsOk "١٥" "٦" (.complete (.constant "١٩٦٣")) = true ∧
      constantDateIsOk "15" "6"
        (.centuryAndShortYear (.constant "19") (.constant "63")) = true ∧
      constantDateIsOk "15" "6"
        (.centuryAndShortYear (.constant "19") (.constant "00")) = true ∧
      constantDateIsOk "𐒡" "6" (.complete (.constant "1963")) = false ∧
      constantDateIsOk "32" "6" (.complete (.constant "1963")) = false ∧
      constantDateIsOk "15" "13" (.complete (.constant "1963")) = false ∧
      constantDateIsOk "15" "6" (.complete (.constant "01963")) = false ∧
      constantDateIsOk "15" "6" (.complete (.constant "2200")) = false ∧
      constantDateIsOk "15" "6"
        (.centuryAndShortYear (.constant "22") (.constant "00")) = false ∧
      constantDateIsOk "15" "6"
        (.centuryAndShortYear (.constant "19") (.constant "0")) = false := by
  native_decide

private def extensibleStringModel (width : Nat := 2) (extensible : Bool := true) : FlatModel := {
  fields := [{ (stringComponentField 90 width) with
    stringPatternSource := none, stringExtensibleEnum := extensible }]
}

example : [ConstructedDateComponentPosition.day, .month, .century, .shortYear].all
    (fun position => (extensibleStringModel).admitsConstructedDateStringField position { id := 90 }) = true ∧
    (extensibleStringModel 4).admitsConstructedDateStringField .year { id := 90 } = true ∧
    (extensibleStringModel 3).admitsConstructedDateStringField .day { id := 90 } = false ∧
    (extensibleStringModel 2 false).admitsConstructedDateStringField .day { id := 90 } = false := by native_decide

example : ["+1", "1.", "1,5", "١", "2e3", "1E+2", "-.5", "3e9"].map
    parseTemporalComponentInt32? =
      [some 1, some 1, some 1, some 1, some 2000, some 100, some 0, some (-1294967296)] ∧
    ["", "x", " 1", "1e", "1..2", "𐒡"].map parseTemporalComponentInt32? =
      List.replicate 6 none := by native_decide

example : [
    { (stringComponentField 90 2) with stringExtensibleEnum := true, stringValueMode := .raw },
    { (stringComponentField 90 2) with stringExtensibleEnum := true, policy := { kind := .enumeration } },
    { (stringComponentField 90 2) with stringExtensibleEnum := true, repeatableScope := [10] }].all
    (fun field => !({ fields := [field] } : FlatModel).admitsConstructedDateStringField .day { id := 90 }) := by native_decide

end A12Kernel.Conformance.ConstructedDateComponents
