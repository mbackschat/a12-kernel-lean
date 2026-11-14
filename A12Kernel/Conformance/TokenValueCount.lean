module

public import A12Kernel.Elaboration.TokenValueCount
public meta import A12Kernel.Elaboration.TokenValueCount

@[expose] public section

/-! # Checked String/Enumeration value-count conformance locks -/

namespace A12Kernel

private def directString : FlatFieldDecl :=
  { id := 1
    groupPath := ["Form"]
    name := "Code"
    policy := { kind := .string }
    stringPolicy := { lineBreaksPermitted := true } }

private def directEnumeration : FlatFieldDecl :=
  { id := 2
    groupPath := ["Form"]
    name := "Priority"
    policy := { kind := .enumeration }
    enumeration := some {
      storedTokens := ["A", "B", "A\nB"]
      categories := [
        { name := "Band", tokens := ["A", "A", "B"] },
        { name := "Tier", tokens := ["A", "B", "A"] }] } }

private def directString2 : FlatFieldDecl :=
  { id := 3
    groupPath := ["Form"]
    name := "OtherCode"
    policy := { kind := .string } }

private def repeatedString : FlatFieldDecl :=
  { id := 4
    groupPath := ["Form", "Rows"]
    name := "Label"
    policy := { kind := .string }
    repeatableScope := [10] }

private def repeatedEnumeration : FlatFieldDecl :=
  { id := 5
    groupPath := ["Form", "Rows"]
    name := "Kind"
    policy := { kind := .enumeration }
    enumeration := directEnumeration.enumeration
    repeatableScope := [10] }

private def repeatedGuard : FlatFieldDecl :=
  { id := 6
    groupPath := ["Form", "Rows"]
    name := "Guard"
    policy := { kind := .number { scale := 0, signed := false } }
    repeatableScope := [10] }

private def model : FlatModel :=
  { fields := [directString, directEnumeration, directString2,
      repeatedString, repeatedEnumeration, repeatedGuard]
    repeatableGroups := [{
      level := 10, path := ["Form", "Rows"], repeatability := some 3 }] }

private def directPath (field : String) : SurfaceFieldPath :=
  { base := .absolute, groups := ["Form"], field }

private def mixedDirectSource : SurfaceTokenValueCountSource :=
  { first := .field (.direct (directPath "Code"))
    rest := [.field (.direct (directPath "Priority"))] }

private def directStringsSource : SurfaceTokenValueCountSource :=
  { first := .field (.direct (directPath "Code"))
    rest := [.field (.direct (directPath "OtherCode"))] }

private def starPath (field : String) : SurfaceStarFieldPath :=
  { base := .absolute
    groups := [{ name := "Form" }, { name := "Rows", starred := true }]
    field }

private def repeatedPath (field : String) : SurfaceFieldPath :=
  { base := .absolute, groups := ["Form", "Rows"], field }

private def selfFilter : SurfaceCorrelatedHaving :=
  .compareNumbers .equal
    { origin := .inner, field := repeatedPath "Guard" }
    { origin := .inner, field := repeatedPath "Guard" }

private def stringStar (having : Option SurfaceCorrelatedHaving := none) :
    SurfaceTokenValueCountSource :=
  match having with
  | none => { first := .star (starPath "Label") .stored, rest := [] }
  | some filter =>
      { first := .starHaving (starPath "Label") .stored filter, rest := [] }

private def enumerationStar : SurfaceTokenValueCountSource :=
  { first := .star (starPath "Kind") .stored, rest := [] }

private def storedAndCategorySource : SurfaceTokenValueCountSource :=
  { first := .field (.direct (directPath "Priority"))
    rest := [
      .field (.category (directPath "Priority") "Band")] }

private def categoryStar : SurfaceTokenValueCountSource :=
  { first := .star (starPath "Kind") (.category "Band")
    rest := [] }

private def booleanCountA : FlatFieldDecl :=
  { id := 20
    groupPath := ["Flags"]
    name := "A"
    policy := { kind := .boolean } }

private def booleanCountB : FlatFieldDecl :=
  { id := 21
    groupPath := ["Flags"]
    name := "B"
    policy := { kind := .boolean } }

private def confirmCount : FlatFieldDecl :=
  { id := 22
    groupPath := ["Flags"]
    name := "Confirmed"
    policy := { kind := .confirm } }

private def numberCount : FlatFieldDecl :=
  { id := 23
    groupPath := ["Flags"]
    name := "Amount"
    policy := { kind := .number { scale := 0, signed := false } } }

private def repeatedBooleanCount : FlatFieldDecl :=
  { id := 24
    groupPath := ["Flags", "Rows"]
    name := "Selected"
    policy := { kind := .boolean }
    repeatableScope := [20] }

private def repeatedConfirmCount : FlatFieldDecl :=
  { id := 25
    groupPath := ["Flags", "Rows"]
    name := "Confirmed"
    policy := { kind := .confirm }
    repeatableScope := [20] }

private def repeatedBooleanGuard : FlatFieldDecl :=
  { id := 26
    groupPath := ["Flags", "Rows"]
    name := "Guard"
    policy := { kind := .number { scale := 0, signed := false } }
    repeatableScope := [20] }

private def booleanCountModel : FlatModel :=
  { fields := [
      booleanCountA, booleanCountB, confirmCount, numberCount,
      repeatedBooleanCount, repeatedConfirmCount, repeatedBooleanGuard]
    repeatableGroups := [{
      level := 20
      path := ["Flags", "Rows"]
      repeatability := some 3 }] }

private def booleanCountPath (field : String) : SurfaceFieldPath :=
  { base := .absolute, groups := ["Flags"], field }

private def booleanCountSource (first second : String) :
    SurfaceBooleanValueCountSource :=
  { first := .field (booleanCountPath first)
    rest := [.field (booleanCountPath second)] }

private def booleanCountStar : SurfaceBooleanValueCountSource :=
  { first := .star {
      base := .absolute
      groups := [{ name := "Flags" }, { name := "Rows", starred := true }]
      field := "Selected" }
    rest := [] }

private def booleanCountConfirmStar : SurfaceBooleanValueCountSource :=
  { first := .star {
      base := .absolute
      groups := [{ name := "Flags" }, { name := "Rows", starred := true }]
      field := "Confirmed" }
    rest := [] }

private def booleanCountStarHaving : SurfaceBooleanValueCountSource :=
  { first := .starHaving {
      base := .absolute
      groups := [{ name := "Flags" }, { name := "Rows", starred := true }]
      field := "Selected" }
      (.compareNumbers .equal
        { origin := .inner
          field := {
            base := .absolute
            groups := ["Flags", "Rows"]
            field := "Guard" } }
        { origin := .inner
          field := {
            base := .absolute
            groups := ["Flags", "Rows"]
            field := "Guard" } })
    rest := [] }

private def booleanCountError (expected : Bool)
    (source : SurfaceBooleanValueCountSource) :
    Option BooleanValueCountElabError :=
  match elaborateBooleanValueCountSource booleanCountModel ["Flags"]
      expected source with
  | .ok _ => none
  | .error error => some error

private def evaluatedBooleanCount (expected : Bool)
    (source : SurfaceBooleanValueCountSource)
    (a b confirmed : RawCell) : Option NumericOperand :=
  match elaborateBooleanValueCountSource booleanCountModel ["Flags"]
      expected source with
  | .error _ => none
  | .ok checked =>
      checked.evaluateDirectAt? .validation fun field =>
        if field == booleanCountA.id then booleanCountA.checkRaw a
        else if field == booleanCountB.id then booleanCountB.checkRaw b
        else if field == confirmCount.id then confirmCount.checkRaw confirmed
        else malformedCheckedCell

private def booleanCountDocument (rows : List RowIndex) : Document :=
  { instantiatedRows := rows.map fun row => { group := 20, path := [row] }
    rawCells := fun _ => none }

private def evaluatedBooleanStarCount
    (authored : SurfaceBooleanValueCountSource)
    (rows : List RowIndex)
    (first second : RawCell) (firstGuard secondGuard : RawCell)
    (computation : Bool := false) :
    Option NumericOperand := do
  let checked ←
    (elaborateBooleanValueCountSource booleanCountModel ["Flags"]
      true authored).toOption
  let read := fun (environment : Env) (field : FieldId) =>
    let raw := match environment with
      | [(20, 1)] =>
          if field == repeatedBooleanGuard.id then firstGuard else first
      | [(20, 2)] =>
          if field == repeatedBooleanGuard.id then secondGuard else second
      | _ => .empty
    match booleanCountModel.lookupUniqueId field with
    | .ok declaration => declaration.checkRaw raw
    | .error _ => malformedCheckedCell
  let result :=
    if computation then
      checked.evaluateComputation (booleanCountDocument rows) []
        (fun _ => malformedCheckedCell) read read
    else
      checked.evaluateValidation (booleanCountDocument rows) []
        (fun _ => malformedCheckedCell) read
  result.toOption

private def unknownCategorySource : SurfaceTokenValueCountSource :=
  { first := .field (.category (directPath "Priority") "Missing")
    rest := [
      .field (.direct (directPath "Code"))] }

private def differentCategoriesSource : SurfaceTokenValueCountSource :=
  { first := .field (.category (directPath "Priority") "Band")
    rest := [
      .field (.category (directPath "Priority") "Tier")] }

private def duplicateCategorySource : SurfaceTokenValueCountSource :=
  { first := .field (.category (directPath "Priority") "Band")
    rest := [
      .field (.category (directPath "Priority") "Band")] }

private def checkedError (expected : String) :
    Option TokenValueCountElabError :=
  match elaborateTokenValueCountSource model ["Form"] expected mixedDirectSource with
  | .ok _ => none
  | .error error => some error

private def sourceError (expected : String)
    (authored : SurfaceTokenValueCountSource) :
    Option TokenValueCountElabError :=
  match elaborateTokenValueCountSource model ["Form"] expected authored with
  | .ok _ => none
  | .error error => some error

private def sourceReferences (expected : String)
    (authored : SurfaceTokenValueCountSource) :
    Option (Bool × Bool) :=
  match elaborateTokenValueCountSource model ["Form"] expected authored with
  | .error _ => none
  | .ok checked =>
      some (checked.referencesField repeatedString.id,
        checked.referencesField repeatedGuard.id)

/- A String token is unrestricted while every selected Enumeration must admit the same stored token. -/
example :
    checkedError "A" = none ∧
      checkedError "C" =
        some (.literalOutsideEnumerationDomain directEnumeration.path "C") := by
  native_decide

private def document (rows : List RowIndex) : Document :=
  { instantiatedRows := rows.map fun row => { group := 10, path := [row] }
    rawCells := fun _ => none }

private def directRead (code enumeration otherCode : RawCell) :
    FieldId → CheckedCell
  | id =>
      if id == directString.id then directString.checkRaw code
      else if id == directEnumeration.id then
        directEnumeration.checkRaw enumeration
      else if id == directString2.id then directString2.checkRaw otherCode
      else malformedCheckedCell

private def rowCell (a b c : RawCell) (environment : Env) : RawCell :=
  match environment with
  | [(10, 1)] => a
  | [(10, 2)] => b
  | [(10, 3)] => c
  | _ => .empty

private def starRead
    (stringCells enumerationCells guardCells : RawCell × RawCell × RawCell)
    (environment : Env) (field : FieldId) : CheckedCell :=
  if field == repeatedString.id then
    repeatedString.checkRaw
      (rowCell stringCells.1 stringCells.2.1 stringCells.2.2 environment)
  else if field == repeatedEnumeration.id then
    repeatedEnumeration.checkRaw
      (rowCell enumerationCells.1 enumerationCells.2.1 enumerationCells.2.2
        environment)
  else if field == repeatedGuard.id then
    repeatedGuard.checkRaw
      (rowCell guardCells.1 guardCells.2.1 guardCells.2.2 environment)
  else
    malformedCheckedCell

private def emptyCells : RawCell × RawCell × RawCell :=
  (.empty, .empty, .empty)

private def evaluatedValidationOf (expected : String)
    (authored : SurfaceTokenValueCountSource) (rows : List RowIndex)
    (code enumeration otherCode : RawCell)
    (stringCells enumerationCells guardCells :
      RawCell × RawCell × RawCell) : Option NumericOperand :=
  match elaborateTokenValueCountSource model ["Form"] expected authored with
  | .error _ => none
  | .ok checked =>
      match checked.evaluateValidation (document rows) []
          (directRead code enumeration otherCode)
          (starRead stringCells enumerationCells guardCells) with
      | .ok result => some result
      | .error _ => none

private def evaluatedComputationOf (expected : String)
    (authored : SurfaceTokenValueCountSource) (rows : List RowIndex)
    (stringCells enumerationCells guardCells :
      RawCell × RawCell × RawCell) : Option NumericOperand :=
  match elaborateTokenValueCountSource model ["Form"] expected authored with
  | .error _ => none
  | .ok checked =>
      match checked.evaluateComputation (document rows) []
          (directRead .empty .empty .empty)
          (starRead emptyCells emptyCells guardCells)
          (starRead stringCells enumerationCells guardCells) with
      | .ok result => some result
      | .error _ => none

private def evaluatedPartialOf (expected : String)
    (authored : SurfaceTokenValueCountSource) (rows : List RowIndex)
    (scope : ValidationRelevanceScope)
    (stringCells enumerationCells guardCells :
      RawCell × RawCell × RawCell) :
    Option PartialValidationAggregateResult :=
  match elaborateTokenValueCountSource model ["Form"] expected authored with
  | .error _ => none
  | .ok checked =>
      match checked.evaluatePartialValidation (document rows) [] scope
          (directRead .empty .empty .empty)
          (starRead stringCells enumerationCells guardCells) with
      | .ok result => some result
      | .error _ => none

private def capacityModel : FlatModel :=
  { fields := [repeatedString, repeatedEnumeration]
    repeatableGroups := [{
      level := 10, path := ["Form", "Rows"], repeatability := some 2 }] }

private def capacityPrepared :
    PreparedFlatStringContext capacityModel builtinStringPatternCompiler :=
  (prepareFlatStringContext { now := { epochMillis := 0 } }
    builtinStringPatternCompiler capacityModel).toOption.get (by native_decide)

private def capacityRow (index : Nat) : RowAddr :=
  { group := 10, path := [index] }

private def capacityCell (index : Nat) (value : String) : ClassifiedCellInput :=
  { address := { field := repeatedString.id, path := [index] }
    stored := value
    raw := .parsed (.str value) }

private def capacityEnumerationCell
    (index : Nat) (value : String) : ClassifiedCellInput :=
  { address := { field := repeatedEnumeration.id, path := [index] }
    stored := value
    raw := .parsed (.enum value) }

private def evaluatedCheckedCapacityStar
    (values : List String) : Option NumericOperand := do
  let checked ←
    (elaborateTokenValueCountSource capacityModel ["Form"] "X"
      (stringStar)).toOption
  let rows := values.mapIdx fun index _ => capacityRow (index + 1)
  let cells := values.mapIdx fun index value => capacityCell (index + 1) value
  let document ←
    (checkDocument capacityPrepared "en_US" {
      instantiatedRows := rows
      cells }).toOption
  (checked.evaluateCheckedDocumentValidation document []).toOption

private def capacityAllRowsHaving (root : String) : SurfaceCorrelatedHaving :=
  let group : SurfaceGroupReference := .path {
    base := .absolute
    groups := [root, "Rows"] }
  .compareRepetitions .equal
    { origin := .inner, group }
    { origin := .inner, group }

private def evaluatedCheckedFilteredCapacityStar
    (values : List String) : Option NumericOperand := do
  let checked ←
    (elaborateTokenValueCountSource capacityModel ["Form"] "X"
      (stringStar (some (capacityAllRowsHaving "Form")))).toOption
  let rows := values.mapIdx fun index _ => capacityRow (index + 1)
  let cells := values.mapIdx fun index value => capacityCell (index + 1) value
  let document ←
    (checkDocument capacityPrepared "en_US" {
      instantiatedRows := rows
      cells }).toOption
  (checked.evaluateCheckedDocumentValidation document []).toOption

private def evaluatedCheckedCapacityEnumerationStar
    (values : List String) : Option NumericOperand := do
  let checked ←
    (elaborateTokenValueCountSource capacityModel ["Form"] "A"
      enumerationStar).toOption
  let rows := values.mapIdx fun index _ => capacityRow (index + 1)
  let cells := values.mapIdx fun index value =>
    capacityEnumerationCell (index + 1) value
  let document ←
    (checkDocument capacityPrepared "en_US" {
      instantiatedRows := rows
      cells }).toOption
  (checked.evaluateCheckedDocumentValidation document []).toOption

private def booleanCapacityField : FlatFieldDecl :=
  { id := 30
    groupPath := ["Flags", "Rows"]
    name := "Selected"
    policy := { kind := .boolean }
    repeatableScope := [20] }

private def confirmCapacityField : FlatFieldDecl :=
  { id := 31
    groupPath := ["Flags", "Rows"]
    name := "Confirmed"
    policy := { kind := .confirm }
    repeatableScope := [20] }

private def booleanCapacityModel : FlatModel :=
  { fields := [booleanCapacityField, confirmCapacityField]
    repeatableGroups := [{
      level := 20, path := ["Flags", "Rows"], repeatability := some 2 }] }

private def booleanCapacityPrepared :
    PreparedFlatStringContext booleanCapacityModel builtinStringPatternCompiler :=
  (prepareFlatStringContext { now := { epochMillis := 0 } }
    builtinStringPatternCompiler booleanCapacityModel).toOption.get (by native_decide)

private def booleanCapacityStar : SurfaceBooleanValueCountSource :=
  { first := .star {
      base := .absolute
      groups := [{ name := "Flags" }, { name := "Rows", starred := true }]
      field := "Selected" }
    rest := [] }

private def confirmCapacityStar : SurfaceBooleanValueCountSource :=
  { first := .star {
      base := .absolute
      groups := [{ name := "Flags" }, { name := "Rows", starred := true }]
      field := "Confirmed" }
    rest := [] }

private def confirmCapacityStarHaving : SurfaceBooleanValueCountSource :=
  { first := .starHaving {
      base := .absolute
      groups := [{ name := "Flags" }, { name := "Rows", starred := true }]
      field := "Confirmed" }
      (capacityAllRowsHaving "Flags")
    rest := [] }

private def booleanCapacityStarHaving : SurfaceBooleanValueCountSource :=
  { first := .starHaving {
      base := .absolute
      groups := [{ name := "Flags" }, { name := "Rows", starred := true }]
      field := "Selected" }
      (capacityAllRowsHaving "Flags")
    rest := [] }

private def booleanCapacityCell
    (index : Nat) (value : Bool) : ClassifiedCellInput :=
  { address := { field := booleanCapacityField.id, path := [index] }
    stored := booleanValueCountToken value
    raw := .parsed (.bool value) }

private def evaluatedCheckedBooleanCapacityStar
    (expected : Bool) (values : List Bool) : Option NumericOperand := do
  let checked ←
    (elaborateBooleanValueCountSource booleanCapacityModel ["Flags"] expected
      booleanCapacityStar).toOption
  let rows := values.mapIdx fun index _ =>
    { group := 20, path := [index + 1] }
  let cells := values.mapIdx fun index value =>
    booleanCapacityCell (index + 1) value
  let document ←
    (checkDocument booleanCapacityPrepared "en_US" {
      instantiatedRows := rows
      cells }).toOption
  (checked.evaluateCheckedDocumentValidation document []).toOption

private def evaluatedCheckedFilteredBooleanCapacityStar
    (expected : Bool) (values : List Bool) : Option NumericOperand := do
  let checked ←
    (elaborateBooleanValueCountSource booleanCapacityModel ["Flags"] expected
      booleanCapacityStarHaving).toOption
  let rows := values.mapIdx fun index _ =>
    { group := 20, path := [index + 1] }
  let cells := values.mapIdx fun index value =>
    booleanCapacityCell (index + 1) value
  let document ←
    (checkDocument booleanCapacityPrepared "en_US" {
      instantiatedRows := rows
      cells }).toOption
  (checked.evaluateCheckedDocumentValidation document []).toOption

private def evaluatedCheckedConfirmCapacityStar
    (present : List Bool) : Option NumericOperand := do
  let checked ←
    (elaborateBooleanValueCountSource booleanCapacityModel ["Flags"] true
      confirmCapacityStar).toOption
  let rows := present.mapIdx fun index _ =>
    { group := 20, path := [index + 1] }
  let cells := (present.mapIdx fun index value =>
    if value then
      some {
        address := { field := confirmCapacityField.id, path := [index + 1] }
        stored := "true"
        raw := .parsed (.conf true) }
    else none).filterMap id
  let document ←
    (checkDocument booleanCapacityPrepared "en_US" {
      instantiatedRows := rows
      cells }).toOption
  (checked.evaluateCheckedDocumentValidation document []).toOption

private def evaluatedCheckedFilteredConfirmCapacityStar
    (present : List Bool) : Option NumericOperand := do
  let checked ←
    (elaborateBooleanValueCountSource booleanCapacityModel ["Flags"] true
      confirmCapacityStarHaving).toOption
  let rows := present.mapIdx fun index _ =>
    { group := 20, path := [index + 1] }
  let cells := (present.mapIdx fun index value =>
    if value then
      some {
        address := { field := confirmCapacityField.id, path := [index + 1] }
        stored := "true"
        raw := .parsed (.conf true) }
    else none).filterMap id
  let document ←
    (checkDocument booleanCapacityPrepared "en_US" {
      instantiatedRows := rows
      cells }).toOption
  (checked.evaluateCheckedDocumentValidation document []).toOption

/- Stored and category accesses on one physical Enumeration are distinct exact references, and the selected category domain owns literal admission. -/
example :
    sourceError "A" storedAndCategorySource = none ∧
      evaluatedValidationOf "A" storedAndCategorySource []
        .empty (.parsed (.enum "A")) .empty
        emptyCells emptyCells emptyCells =
          some (.value 2 .fixed) ∧
      evaluatedValidationOf "A" storedAndCategorySource []
        .empty (.parsed (.enum "B")) .empty
        emptyCells emptyCells emptyCells =
          some (.value 1 .fixed) ∧
      sourceError "C" storedAndCategorySource =
        some (.literalOutsideEnumerationDomain directEnumeration.path "C") ∧
      sourceError "A" unknownCategorySource =
        some (.source (.enumerationOperand directEnumeration.path
          (.unknownCategory "Missing"))) ∧
      sourceError "A" differentCategoriesSource = none ∧
      evaluatedValidationOf "A" differentCategoriesSource []
        .empty (.parsed (.enum "A")) .empty
        emptyCells emptyCells emptyCells =
          some (.value 2 .fixed) ∧
      sourceError "A" duplicateCategorySource =
        some (.source (.shape (.duplicateOperand directEnumeration.id))) := by
  native_decide

/- String and ordinary Enumeration share exact runtime token identity after declaration-owned checking. -/
example :
    evaluatedValidationOf "A" mixedDirectSource []
      (.parsed (.str "A")) (.parsed (.enum "A")) .empty
      emptyCells emptyCells emptyCells =
        some (.value 2 .fixed) ∧
      evaluatedValidationOf "a" mixedDirectSource []
        (.parsed (.str "A")) (.parsed (.enum "A")) .empty
        emptyCells emptyCells emptyCells = none := by
  native_decide

/- Unrestricted String literals still use exact, case-sensitive token identity. -/
example :
    evaluatedValidationOf "a" directStringsSource []
      (.parsed (.str "A")) .empty (.parsed (.str "A"))
      emptyCells emptyCells emptyCells =
        some (.value 0 .fixed) := by
  native_decide

/- Evaluated String CRLF normalization occurs before comparison with the already-decoded literal and stored Enumeration token. -/
example :
    evaluatedValidationOf "A\nB" mixedDirectSource []
      (.parsed (.str "A\r\nB")) (.parsed (.enum "A\nB")) .empty
      emptyCells emptyCells emptyCells =
        some (.value 2 .fixed) := by
  native_decide

/- Empty cells never match even an empty String constant and retain only growth potential. -/
example :
    evaluatedValidationOf "" directStringsSource []
      .empty .empty (.parsed (.str "X"))
      emptyCells emptyCells emptyCells =
        some (.value 0 .growOnly) := by
  native_decide

/- A complete star counts exact matches, while an omitted declared row can add a future match. -/
example :
    evaluatedValidationOf "A" (stringStar) [1, 2, 3]
        .empty .empty .empty
        ((.parsed (.str "A")), (.parsed (.str "B")),
          (.parsed (.str "A"))) emptyCells emptyCells =
      some (.value 2 .fixed) ∧
    evaluatedValidationOf "A" (stringStar) [1, 2]
        .empty .empty .empty
        ((.parsed (.str "A")), (.parsed (.str "A")), .empty)
        emptyCells emptyCells =
      some (.value 2 .growOnly) := by
  native_decide

/- A plain starred String field counts only in-capacity cells. With capacity two, an over-limit-only
   match answers zero while moving the match into row one answers one
   ([checkpoint](../../docs/sources/group-and-iteration-probes.md#src-token-starred-field-capacity)). -/
example :
    evaluatedCheckedCapacityStar ["A", "A", "X"] =
        some (.value 0 .fixed) ∧
      evaluatedCheckedCapacityStar ["X", "A", "A"] =
        some (.value 1 .fixed) ∧
      evaluatedCheckedCapacityStar ["X", "X", "A"] =
        some (.value 2 .fixed) := by
  native_decide

/- A plain starred Boolean field has the same measured capacity extent on its own carrier: a `True`
   match found only over limit contributes nothing, while the two in-capacity controls count normally
   ([checkpoint](../../docs/sources/group-and-iteration-probes.md#src-boolean-starred-field-capacity)). -/
example :
    evaluatedCheckedBooleanCapacityStar true [false, false, true] =
        some (.value 0 .fixed) ∧
      evaluatedCheckedBooleanCapacityStar true [true, false, false] =
        some (.value 1 .fixed) ∧
      evaluatedCheckedBooleanCapacityStar true [true, true, false] =
        some (.value 2 .fixed) ∧
      evaluatedCheckedBooleanCapacityStar false [false, false, true] =
        some (.value 2 .fixed) ∧
      evaluatedCheckedBooleanCapacityStar false [true, false, false] =
        some (.value 1 .fixed) ∧
      evaluatedCheckedBooleanCapacityStar false [true, true, false] =
        some (.value 0 .fixed) := by
  native_decide

/- A plain starred Confirm field uses the measured in-capacity extent on its distinct `True`-only
   carrier: an over-limit confirmation does not contribute, while in-capacity confirmations count
   normally ([checkpoint](../../docs/sources/group-and-iteration-probes.md#src-confirm-starred-field-capacity)). -/
example :
    evaluatedCheckedConfirmCapacityStar [false, false, true] =
        some (.value 0 .growOnly) ∧
      evaluatedCheckedConfirmCapacityStar [true, false, false] =
        some (.value 1 .growOnly) ∧
      evaluatedCheckedConfirmCapacityStar [true, true, false] =
        some (.value 2 .fixed) := by
  native_decide

/- A structural `Having` that selects every instantiated row still contributes no over-limit value.
   The over-limit-only match is excluded from the String, Boolean, and Confirm counts, while
   selected in-capacity matches retain the established filter movement. -/
example :
    evaluatedCheckedFilteredCapacityStar ["A", "A", "X"] =
        some (.value 0 .growOnly) ∧
      evaluatedCheckedFilteredCapacityStar ["X", "A", "A"] =
        some (.value 1 .both) ∧
      evaluatedCheckedFilteredCapacityStar ["X", "X", "A"] =
        some (.value 2 .both) ∧
      evaluatedCheckedFilteredBooleanCapacityStar true [false, false, true] =
        some (.value 0 .growOnly) ∧
      evaluatedCheckedFilteredBooleanCapacityStar true [true, false, false] =
        some (.value 1 .both) ∧
      evaluatedCheckedFilteredBooleanCapacityStar true [true, true, false] =
        some (.value 2 .both) ∧
      evaluatedCheckedFilteredConfirmCapacityStar [false, false, true] =
        some (.value 0 .growOnly) ∧
      evaluatedCheckedFilteredConfirmCapacityStar [true, false, false] =
        some (.value 1 .both) ∧
      evaluatedCheckedFilteredConfirmCapacityStar [true, true, false] =
        some (.value 2 .both) := by
  native_decide

/- The Enumeration carrier leaves an over-limit row out as the String one does, measured on full and
   partial validation ([checkpoint](../../docs/sources/group-list-and-capacity-probes.md#src-validation-capacity-consumers)):
   the over-limit `A` is not counted. -/
example :
    evaluatedCheckedCapacityEnumerationStar ["B", "B", "A"] =
      some (.value 0 { canGrow := false, canShrink := false }) := by
  native_decide

/- Filter provenance remains per selected cell in validation and computation: only a selected current match can later shrink the count. -/
example :
    let allSelected : RawCell × RawCell × RawCell :=
      ((.parsed (.num 1)), (.parsed (.num 1)), (.parsed (.num 1)))
    sourceReferences "A" (stringStar (some selfFilter)) =
        some (true, true) ∧
    evaluatedValidationOf "A" (stringStar (some selfFilter)) [1]
        .empty .empty .empty
        ((.parsed (.str "A")), .empty, .empty) emptyCells allSelected =
      some (.value 1 .both) ∧
    evaluatedValidationOf "A" (stringStar (some selfFilter)) [1]
        .empty .empty .empty
        ((.parsed (.str "B")), .empty, .empty) emptyCells allSelected =
      some (.value 0 .growOnly) ∧
    evaluatedComputationOf "A" (stringStar (some selfFilter)) [1]
        ((.parsed (.str "A")), .empty, .empty) emptyCells allSelected =
      some (.value 1 .both) ∧
    evaluatedComputationOf "A" (stringStar (some selfFilter)) [1]
        ((.parsed (.str "B")), .empty, .empty) emptyCells allSelected =
      some (.value 0 .growOnly) := by
  native_decide

/- Computation retains the shared one-kept-successor traversal: poison while seeking the successor precedes the pending selected target. -/
example :
    let guarded : RawCell × RawCell × RawCell :=
      ((.parsed (.num 1)), (.rejected .declaredConstraint), .empty)
    evaluatedComputationOf "A" (stringStar (some selfFilter)) [1, 2]
      ((.parsed (.str "A")), .empty, .empty) emptyCells guarded =
        some (.unknown .declaredConstraint) := by
  native_decide

/- The first reached formal failure owns the result before later matching cells. -/
example :
    evaluatedComputationOf "A" (stringStar) [1, 2, 3]
      ((.rejected .declaredConstraint), (.parsed (.str "A")),
        (.rejected .malformed)) emptyCells emptyCells =
        some (.unknown .declaredConstraint) := by
  native_decide

/- Token `NumberOfValueInFields` shares the numeric overload's existential value-list extent internally: a covering wildcard stays decisive beside a concrete group sibling, while filtered rules skip before relevance. The partial token overload's Kernel correspondence remains source-generalized from the shared runtime loop rather than independently matrix-measured. -/
example :
    let cells : RawCell × RawCell × RawCell :=
      ((.parsed (.str "A")), (.parsed (.str "B")), (.parsed (.str "A")))
    let concrete := ValidationRelevanceScope.partialSet [
      { path := repeatedString.path,
        indices := [.concrete 1, .concrete 1, .concrete 1] }]
    let wildcard := ValidationRelevanceScope.partialSet [
      { path := repeatedString.path,
        indices := [.concrete 1, .all, .concrete 1] }]
    let mixed := ValidationRelevanceScope.partialSet [
      { path := repeatedString.path,
        indices := [.concrete 1, .all, .concrete 1] },
      { path := ["Form", "Rows"],
        indices := [.concrete 1, .concrete 1] }]
    evaluatedPartialOf "A" (stringStar) [1, 2, 3] concrete
        cells emptyCells emptyCells = some .nonRelevant ∧
      evaluatedPartialOf "A" (stringStar) [1, 2, 3] wildcard
        cells emptyCells emptyCells =
          some (.evaluated (.value 2 .fixed)) ∧
      evaluatedPartialOf "A" (stringStar) [1, 2, 3] mixed
        cells emptyCells emptyCells =
          some (.evaluated (.value 2 .fixed)) ∧
      evaluatedPartialOf "A" (stringStar (some selfFilter)) [2]
        .full emptyCells emptyCells emptyCells =
          some .skippedHaving := by
  native_decide

/- A stored-Enumeration star uses exact token identity and still rejects an authored literal outside its declaration domain. -/
example :
    evaluatedValidationOf "A" enumerationStar [1, 2, 3]
        .empty .empty .empty emptyCells
        ((.parsed (.enum "A")), (.parsed (.enum "B")),
          (.parsed (.enum "A"))) emptyCells =
      some (.value 2 .fixed) ∧
    sourceError "C" enumerationStar =
      some (.literalOutsideEnumerationDomain repeatedEnumeration.path "C") := by
  native_decide

/- A repeated category projects positionally before counting, so two stored values may contribute the same selected token. -/
example :
    evaluatedValidationOf "A" categoryStar [1, 2, 3]
        .empty .empty .empty emptyCells
        ((.parsed (.enum "A")), (.parsed (.enum "B")),
          (.parsed (.enum "A\nB"))) emptyCells =
      some (.value 2 .fixed) ∧
    sourceError "C" categoryStar =
      some (.literalOutsideEnumerationDomain repeatedEnumeration.path "C") := by
  native_decide

/- `True` admits a mixed Boolean/Confirm direct list, while `False` admits only Boolean fields and every other scalar kind fails statically. -/
example :
    booleanCountError true (booleanCountSource "A" "Confirmed") = none ∧
      booleanCountError false (booleanCountSource "A" "B") = none ∧
      booleanCountError false (booleanCountSource "A" "Confirmed") =
        some (.fieldKindMismatch confirmCount.path false .confirm) ∧
      booleanCountError true (booleanCountSource "A" "Amount") =
        some (.fieldKindMismatch numberCount.path true .number) := by
  native_decide

/- The direct checked source derives canonical tokens from scalar values and delegates both constants to the established exact-token tally. -/
example :
    evaluatedBooleanCount true (booleanCountSource "A" "Confirmed")
        (.parsed (.bool true)) .empty (.parsed (.conf true)) =
      some (.value 2 .fixed) ∧
    evaluatedBooleanCount false (booleanCountSource "A" "B")
        (.parsed (.bool true)) (.parsed (.bool false)) .empty =
      some (.value 1 .fixed) := by
  native_decide

/- Empty Confirm stays an unfilled cell rather than manufacturing the comparison-only false default; the count is zero and growable. -/
example :
    evaluatedBooleanCount true (booleanCountSource "A" "Confirmed")
        .presentEmpty .empty .presentEmpty =
      some (.value 0 .growOnly) := by
  native_decide

/- The first reached canonical token failure owns the aggregate result before a later matching Confirm. -/
example :
    evaluatedBooleanCount true (booleanCountSource "A" "Confirmed")
        (classifyStoredBooleanText "TRUE") .empty
        (classifyStoredConfirmText "true") =
      some (.unknown .booleanToken) := by
  native_decide

/- Repeatable Boolean uses the common star topology, while `False` still rejects Confirm at the family gate. -/
example :
    booleanCountError true booleanCountStar = none ∧
      booleanCountError false booleanCountConfirmStar =
        some (.fieldKindMismatch repeatedConfirmCount.path false .confirm) := by
  native_decide

/- Omitted tail and per-slot `Having` provenance survive the canonical token count; reached filter poison suppresses the tally. -/
example :
    evaluatedBooleanStarCount booleanCountStar [1, 2]
        (.parsed (.bool true)) (.parsed (.bool false))
        (.parsed (.num 1)) (.parsed (.num 1)) =
      some (.value 1 .growOnly) ∧
    evaluatedBooleanStarCount booleanCountStarHaving [1, 2]
        (.parsed (.bool true)) (.parsed (.bool false))
        (.parsed (.num 1)) (.parsed (.num 1)) =
      some (.value 1 .both) ∧
    evaluatedBooleanStarCount booleanCountStarHaving [1, 2]
        (.parsed (.bool true)) (.parsed (.bool false))
        (.rejected .malformed) (.parsed (.num 1)) true =
      some (.unknown .malformed) := by
  native_decide

end A12Kernel
