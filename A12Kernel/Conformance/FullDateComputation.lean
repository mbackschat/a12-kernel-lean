module

public import A12Kernel.Elaboration.FullDateComputation
public meta import A12Kernel.Elaboration.FullDateComputation

@[expose] public section

/-! # Checked full-Date computation locks -/

namespace A12Kernel.Conformance.FullDateComputation

open A12Kernel

private def fullDate : TemporalComponents := TemporalComponents.fullDate

private def source : FlatFieldDecl := {
  id := 1
  groupPath := ["Order"]
  name := "SourceDate"
  policy := { kind := .temporal .date fullDate } }

private def target : FlatFieldDecl := {
  id := 2
  groupPath := ["Order"]
  name := "TargetDate"
  policy := { kind := .temporal .date fullDate }
  temporalTargetPolicy := some {
    format := "dd.MM.yyyy"
    partialMode := .full } }

/-- Three further legal declarations whose declared **kind** and declared **format** disagree, which
    is what makes this gate's keying observable at all. A same-kind, same-format source cannot
    separate a kind test from a component test, so the conjunct this fixture now refutes survived
    every earlier row here. -/
private def timeAsDate : FlatFieldDecl := {
  id := 3
  groupPath := ["Order"]
  name := "TimeAsDate"
  policy := { kind := .temporal .time fullDate } }

private def stampAsDate : FlatFieldDecl := {
  id := 4
  groupPath := ["Order"]
  name := "StampAsDate"
  policy := { kind := .temporal .dateTime fullDate } }

private def dateAsClock : FlatFieldDecl := {
  id := 5
  groupPath := ["Order"]
  name := "DateAsClock"
  policy := { kind := .temporal .date TemporalComponents.time } }

private def modelFor (zoneId : String) : FlatModel := {
  fields := [source, target, timeAsDate, stampAsDate, dateAsClock]
  timeZoneId := zoneId
  baseYear := some 2020 }

private def prepared? (zoneId : String) :=
  (prepareFlatStringContext { now := { epochMillis := 0 } }
    builtinStringPatternCompiler (modelFor zoneId)).toOption

private def instant? (year : Int) (month day : Nat) : Option Instant :=
  (LocalDateTime.ofYmdHms? year month day 0 0 0).map (·.resolveUtc)

private def temporalRaw (year : Int) (month day : Nat) : RawCell :=
  match instant? year month day with
  | none => .rejected .malformed
  | some instant =>
      .parsed (.temporal (.date {
        instant
        parts := { year, month, day } }))

/-- The same stored label in a **named zone**. A document belongs to one model, and a stored Date's
retained instant is that model zone's local midnight, so a fixture reused across two zones needs one
raw per zone: the checked-document coherence gate compares the caller's cell against what the model's
own classifier derives, and a UTC-resolved instant is not what a Berlin model derives. -/
private def temporalRawIn (zoneId : String) (year : Int) (month day : Nat) :
    RawCell :=
  match ModelZone.ConcreteProfile.ofId? zoneId,
      LocalDateTime.ofYmdHms? year month day 0 0 0 with
  | some profile, some wallLabel =>
      match profile.resolveLocal? wallLabel with
      | some instant =>
          .parsed (.temporal (.date {
            instant
            parts := { year, month, day } }))
      | none => .rejected .malformed
  | _, _ => .rejected .malformed

private def input (sourceStored targetStored : String)
    (sourceRaw targetRaw : RawCell) : DocumentData := {
  instantiatedRows := []
  cells := [
    { address := { field := source.id, path := [] }
      stored := sourceStored
      raw := sourceRaw },
    { address := { field := target.id, path := [] }
      stored := targetStored
      raw := targetRaw }
  ] }

private def checked? (zoneId : String) (data : DocumentData) :
    Option (CheckedDocument (modelFor zoneId)) := do
  let prepared ← prepared? zoneId
  (checkDocument prepared "en_US" data).toOption

private def fieldOperation? :
    Option (CheckedFullDateComputation (modelFor "UTC")) :=
  (elaborateFullDateFieldComputation
    (modelFor "UTC") source.id target.id).toOption

private def todayOperation? (zoneId : String) :
    Option (CheckedFullDateComputation (modelFor zoneId)) :=
  (elaborateFullDateTodayComputation
    (modelFor zoneId) target.id).toOption

private def baseYearOperation? (zoneId : String) :
    Option (CheckedFullDateComputation (modelFor zoneId)) :=
  (elaborateFullDateBaseYearComputation
    (modelFor zoneId) target.id).toOption

private def baseYearRangeOperation? (zoneId : String)
    (endpoint : BaseYearRangeEndpoint) :
    Option (CheckedFullDateComputation (modelFor zoneId)) :=
  (elaborateFullDateBaseYearRangeComputation
    (modelFor zoneId) target.id endpoint).toOption

private def errorOf (result : Except FullDateComputationElabError value) :
    Option FullDateComputationElabError :=
  match result with
  | .ok _ => none
  | .error error => some error

private def faultOf (result : Except FullDateComputationFault value) :
    Option FullDateComputationFault :=
  match result with
  | .ok _ => none
  | .error error => some error

private def fieldView? (data : DocumentData) :
    Option (FullDateComputationRunView FormalCause) := do
  let checked ← checked? "UTC" data
  let operation ← fieldOperation?
  operation.executeResult
    { now := { epochMillis := 0 },
      modelZoneRules := ModelZone.concreteRules }
    checked [] |>.toOption

private def todayView? (zoneId : String) (now : Instant)
    (data : DocumentData) :
    Option (FullDateComputationRunView FormalCause) := do
  let checked ← checked? zoneId data
  let operation ← todayOperation? zoneId
  operation.executeResult
    { now, modelZoneRules := ModelZone.concreteRules }
    checked [] |>.toOption

private def baseYearView? (zoneId : String) (world : World)
    (data : DocumentData) :
    Option (FullDateComputationRunView FormalCause) := do
  let checked ← checked? zoneId data
  let operation ← baseYearOperation? zoneId
  operation.executeResult world checked [] |>.toOption

private def baseYearRangeView? (zoneId : String)
    (endpoint : BaseYearRangeEndpoint) (world : World)
    (data : DocumentData) :
    Option (FullDateComputationRunView FormalCause) := do
  let checked ← checked? zoneId data
  let operation ← baseYearRangeOperation? zoneId endpoint
  operation.executeResult world checked [] |>.toOption

private def destinationWith (state : FullDateTargetState) :
    FullDateComputationDestination :=
  fun field => if field == target.id then state else .absent

private def oldDate : StoredDate := ⟨"06.04.2024", by decide⟩
private def copiedDate : StoredDate := ⟨"07.04.2024", by decide⟩
private def oldRaw : RawCell := temporalRaw 2024 4 6
private def copiedRaw : RawCell := temporalRaw 2024 4 7

/- One checked copy preserves the source instant through target rendering, result classification, and destination application. -/
example : (do
    let view ← fieldView?
      (input "2024-04-07" oldDate.text copiedRaw oldRaw)
    let applied ← view.applyTo (destinationWith (.presentValue oldDate)) |>.toOption
    pure (view.withoutErrors, view.withChanges,
      applied target.id)) =
    some ([
      { targetField := target.id, value := copiedDate }
    ], [
      { targetField := target.id, value := copiedDate }
    ], .presentValue copiedDate) := by
  native_decide

/- A source-relative unchanged result remains public but is not re-applied. -/
example : (fieldView?
    (input "2024-04-07" copiedDate.text copiedRaw copiedRaw)).map
      (fun view => (view.withoutErrors, view.withChanges)) =
    some ([
      { targetField := target.id, value := copiedDate }
    ], []) := by
  native_decide

/- Clean source absence and reached formal invalidity remain distinct quiet target outcomes; both clear only the filled target. -/
example :
    (fieldView? (input "" oldDate.text .presentEmpty oldRaw)).map
      (fun view => (view.cleared, view.noErrorOccurred)) =
        some ([target.id], true) ∧
    (fieldView? (input "bad" oldDate.text (.rejected .malformed) oldRaw)).map
      (fun view => (view.cleared, view.noErrorOccurred)) =
        some ([target.id], true) := by
  native_decide

/- The source gate reads the declared **format** and never the declared kind, Kernel-calibrated on
both codegen strategies at the [difference-gate checkpoint](../../docs/sources/computation-placement-and-constant-probes.md#src-temporal-difference-gates-read-the-format),
whose bare-copy rows are exactly this carrier. All three declared kinds carrying a complete-date
format are admitted, and a DATE declaration carrying a bare clock is refused — so each kind appears
on both sides, and no row reads as one kind being singled out. The conjunct these rows replaced
refused the two cross-kind admissions, a wrong refusal rather than a wrong message. Kernel-side this
carrier is also the one whose refusal code differs from its siblings' — `MVK_INVALID_COMPARE_TO_DATE`
rather than `MVK_WRONG_DATE_FORMAT_FOR_OP` — so the shared rule is the gate and not the diagnostic,
and the local cause below claims no Kernel code. -/
example :
    (elaborateFullDateFieldComputation (modelFor "UTC")
      source.id target.id).isOk = true ∧
      (elaborateFullDateFieldComputation (modelFor "UTC")
        timeAsDate.id target.id).isOk = true ∧
      (elaborateFullDateFieldComputation (modelFor "UTC")
        stampAsDate.id target.id).isOk = true ∧
      errorOf (elaborateFullDateFieldComputation (modelFor "UTC")
          dateAsClock.id target.id) =
        some (.sourceComponents dateAsClock.id TemporalComponents.time) := by
  native_decide

example :
    let selfModel : FlatModel := {
      fields := [target]
      timeZoneId := "UTC" }
    errorOf (elaborateFullDateFieldComputation selfModel
      target.id target.id) =
        some (.targetSelfReference target.id) ∧
      FullDateComputationElabError.diagnostic? (.targetSelfReference target.id) =
        some .errorReferenceToCalculatedField := by
  native_decide

/- One retained instant denotes different local dates in UTC and Berlin. Target rendering therefore follows the checked model zone, not the host zone or an instant-wide fixed offset. -/
example : (do
    let now ← instant? 2024 3 30 |>.bind fun day =>
      some { epochMillis := day.epochMillis + 23 * 60 * 60 * 1000 +
        30 * 60 * 1000 }
    let utcView ← todayView? "UTC" now
      (input "2024-04-07" oldDate.text
        (temporalRawIn "UTC" 2024 4 7) (temporalRawIn "UTC" 2024 4 6))
    let berlinView ← todayView? "Europe/Berlin" now
      (input "2024-04-07" oldDate.text
        (temporalRawIn "Europe/Berlin" 2024 4 7)
        (temporalRawIn "Europe/Berlin" 2024 4 6))
    pure (
      utcView.withoutErrors.map (·.value.text),
      berlinView.withoutErrors.map (·.value.text))) =
    some (["30.03.2024"], ["31.03.2024"]) := by
  native_decide

/- The checked operation retains no clock sample: changing only the explicit world across UTC midnight changes `Today`. -/
example : (do
    let first ← instant? 2024 4 6
    let second := { first with
      epochMillis := first.epochMillis + 24 * 60 * 60 * 1000 }
    let firstView ← todayView? "UTC" first
      (input "2024-04-07" oldDate.text copiedRaw oldRaw)
    let secondView ← todayView? "UTC" second
      (input "2024-04-07" oldDate.text copiedRaw oldRaw)
    pure (
      firstView.withoutErrors.map (·.value.text),
      secondView.withoutErrors.map (·.value.text))) =
    some (["06.04.2024"], ["07.04.2024"]) := by
  native_decide

/- Missing model-zone rules fail structurally instead of treating `now` as `Today` or assuming UTC. -/
example : (do
    let now ← instant? 2024 4 6
    let checked ← checked? "UTC"
      (input "2024-04-07" oldDate.text copiedRaw oldRaw)
    let operation ← todayOperation? "UTC"
    pure (faultOf (operation.executeResult { now } checked
      ([] : List FormalCause)))) =
    some (some (.todayUnavailable "UTC")) := by
  native_decide

/- Date-typed `BaseYear` is January 1 of the configured year and reaches the existing target/result boundary as a Date, not the number 2020. -/
example : (do
    let now ← instant? 2024 4 6
    let view ← baseYearView? "UTC"
      { now, modelZoneRules := ModelZone.concreteRules }
      (input "2024-04-07" oldDate.text copiedRaw oldRaw)
    pure (view.withoutErrors.map (·.value.text),
      view.withChanges.map (·.value.text))) =
    some (["01.01.2020"], ["01.01.2020"]) := by
  native_decide

/- Changing only the clock instant cannot change model-configured `BaseYear`. -/
example : (do
    let first ← instant? 2024 4 6
    let second ← instant? 2025 9 17
    let berlinInput := input "2024-04-07" oldDate.text
      (temporalRawIn "Europe/Berlin" 2024 4 7)
      (temporalRawIn "Europe/Berlin" 2024 4 6)
    let firstView ← baseYearView? "Europe/Berlin"
      { now := first, modelZoneRules := ModelZone.concreteRules }
      berlinInput
    let secondView ← baseYearView? "Europe/Berlin"
      { now := second, modelZoneRules := ModelZone.concreteRules }
      berlinInput
    pure (firstView.withoutErrors, secondView.withoutErrors)) =
    some ([
      { targetField := target.id,
        value := ⟨"01.01.2020", by decide⟩ }
    ], [
      { targetField := target.id,
        value := ⟨"01.01.2020", by decide⟩ }
    ]) := by
  native_decide

/- A model without configured Base Year is rejected before execution. -/
example :
    let noBaseYear : FlatModel := {
      modelFor "UTC" with baseYear := none }
    errorOf (elaborateFullDateBaseYearComputation
      noBaseYear target.id) =
        some .baseYearNotDeclared := by
  native_decide

/- Base Year needs model-zone label resolution but never falls back to a numeric year or the clock when that capability is missing. -/
example : (do
    let now ← instant? 2024 4 6
    let checked ← checked? "UTC"
      (input "2024-04-07" oldDate.text copiedRaw oldRaw)
    let operation ← baseYearOperation? "UTC"
    pure (faultOf (operation.executeResult { now } checked
      ([] : List FormalCause)))) =
    some (some (.baseYearUnavailable "UTC" 2020)) := by
  native_decide

/- Base-Year range extraction retains the endpoint: start agrees with direct Base Year while finish is December 31 of the same configured year. -/
example : (do
    let now ← instant? 2024 4 6
    let world : World :=
      { now, modelZoneRules := ModelZone.concreteRules }
    let start ← baseYearRangeView? "UTC" .start world
      (input "2024-04-07" oldDate.text copiedRaw oldRaw)
    let finish ← baseYearRangeView? "UTC" .finish world
      (input "2024-04-07" oldDate.text copiedRaw oldRaw)
    pure (
      start.withoutErrors.map (·.value.text),
      finish.withoutErrors.map (·.value.text))) =
    some (["01.01.2020"], ["31.12.2020"]) := by
  native_decide

/- A missing configured year rejects range extraction just as it rejects direct date-typed Base Year. -/
example :
    let noBaseYear : FlatModel := {
      modelFor "UTC" with baseYear := none }
    errorOf (elaborateFullDateBaseYearRangeComputation
      noBaseYear target.id .finish) =
        some .baseYearNotDeclared := by
  native_decide

/- Range endpoints require exact label resolution and never substitute the direct Base-Year start when the selected finish is unsupported. -/
example : (do
    let now ← instant? 2024 4 6
    let checked ← checked? "UTC"
      (input "2024-04-07" oldDate.text copiedRaw oldRaw)
    let operation ← baseYearRangeOperation? "UTC" .finish
    pure (faultOf (operation.executeResult { now } checked
      ([] : List FormalCause)))) =
    some (some (.baseYearRangeUnavailable "UTC" 2020 .finish)) := by
  native_decide

/- A copied field is a field-value read, so a partially known Date is refused although its complete
   format passes the component gate
   ([checkpoint](../../docs/sources/field-value-read-probes.md#src-field-value-read-grid),
   row `c1`). -/
example :
    let partialSource : FlatFieldDecl := {
      id := 6
      groupPath := ["Order"]
      name := "PartialDate"
      policy := { kind := .temporal .date fullDate }
      temporalTargetPolicy := some {
        format := "dd.MM.yyyy"
        partialMode := .dayOptional } }
    let partialModel : FlatModel := {
      modelFor "UTC" with fields := (modelFor "UTC").fields ++ [partialSource] }
    errorOf (elaborateFullDateFieldComputation partialModel partialSource.id target.id) =
      some (.source (.partialDateFieldValueRead ["Order", "PartialDate"])) := by
  native_decide

end A12Kernel.Conformance.FullDateComputation
