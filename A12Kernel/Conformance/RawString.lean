module

public import A12Kernel.Elaboration.RawString
public meta import A12Kernel.Elaboration.RawString
public import A12Kernel.Elaboration.RepetitionNotUnique
public meta import A12Kernel.Elaboration.RepetitionNotUnique
public import A12Kernel.Elaboration.StarStringValueList
public meta import A12Kernel.Elaboration.StarStringValueList
public import A12Kernel.Elaboration.StringComputation
public meta import A12Kernel.Elaboration.StringComputation
public import A12Kernel.Elaboration.TokenEntityList
public meta import A12Kernel.Elaboration.TokenEntityList

@[expose] public section

/-! # Raw-String checked-authoring conformance locks -/

namespace A12Kernel.Conformance.RawString

open A12Kernel

private def rawNote : FlatFieldDecl :=
  { id := 1
    groupPath := ["Claim"]
    name := "IncidentNote"
    policy := { kind := .string }
    stringValueMode := .raw
    stringPolicy := { lineBreaksPermitted := true } }

private def other : FlatFieldDecl :=
  { id := 2
    groupPath := ["Claim"]
    name := "Other"
    policy := { kind := .string } }

private def rawBlob : FlatFieldDecl :=
  { id := 3
    groupPath := ["Claim", "Attachments"]
    name := "Blob"
    policy := { kind := .string }
    stringValueMode := .raw
    stringPolicy := { lineBreaksPermitted := true }
    repeatableScope := [10] }

private def model : FlatModel :=
  { fields := [rawNote, other, rawBlob]
    repeatableGroups := [{
      level := 10
      path := ["Claim", "Attachments"]
      repeatability := some 3 }] }

private def directPath (field : String) : SurfaceFieldPath :=
  { base := .absolute, groups := ["Claim"], field }

private def blobPath : SurfaceFieldPath :=
  { base := .absolute, groups := ["Claim", "Attachments"], field := "Blob" }

private def blobStar : SurfaceStarFieldPath :=
  { base := .absolute
    groups := [{ name := "Claim" }, { name := "Attachments", starred := true }]
    field := "Blob" }

private def errorOf : Except ε α → Option ε
  | .ok _ => none
  | .error error => some error

private def diagnosticOf :
    Except ElabError α → Option KernelStaticDiagnostic
  | .ok _ => none
  | .error error => error.rawStringDiagnostic?

private def lengthLiteral (value : Rat) (authoredScale : Int) :
    DecodedNumericLiteral :=
  { value, authoredScale }

private def coreOf (result : Except ElabError (CheckedFlatCondition model)) :
    Option FlatCondition :=
  match result with
  | .ok checked => some checked.core
  | .error _ => none

/- Raw mode is a String-only declaration capability. -/
example : model.validate.isOk = true := by
  native_decide

example : errorOf ({ model with fields := [{ rawNote with
      policy := { kind := .boolean } }] }).validate =
    some (.rawValueModeRequiresString ["Claim", "IncidentNote"]) := by
  native_decide

/- The declaration-owned gate closes both a reported direct comparison and the independent list
   route. The comparison's bracketed read refuses it as the read's own value gate, while the list's
   subject is a bare entity whose route refuses it after resolving. -/
example : errorOf (elaborate model ["Claim"]
    (.compare .equal (directPath "IncidentNote") (.string "x"))) =
      some (.resolve (.rawFieldValueRead ["Claim", "IncidentNote"])) := by
  native_decide

example : errorOf (elaborate model ["Claim"]
    (.stringValueMembership .included (directPath "IncidentNote") ["x"])) =
      some (.rawStringValue ["Claim", "IncidentNote"]) := by
  native_decide

example : model.admitsComparison
    (.string .equal { id := 1 } "x") = false := by
  native_decide

/- Ordinary condition lowering cannot accidentally turn the exceptional shape into runtime code. -/
example : errorOf (elaborate model ["Claim"]
    (.lengthCompare .greater (directPath "IncidentNote")
      (lengthLiteral 5 0))) =
      some (.rawStringLength ["Claim", "IncidentNote"]) := by
  native_decide

/- The exact whole-condition and mirrored forms become metadata and expose no runtime condition. -/
example :
    (elaborateFlatRuleCondition model ["Claim"]
      (.lengthCompare .greater (directPath "IncidentNote")
        (lengthLiteral 5 0))).toRawMaximum? =
        some (1, 5) ∧
    (elaborateFlatRuleCondition model ["Claim"]
      (.literalCompareLength (lengthLiteral (-1) 0) .less
        (directPath "IncidentNote"))).toRawMaximum? =
        some (1, -1) := by
  native_decide

/- Admission follows the authored decimal shape and signed-32-bit domain, not only
the exact rational value. An integer token may retain a negative scale after
trailing-zero stripping. -/
example :
    (elaborateFlatRuleCondition model ["Claim"]
      (.lengthCompare .greater (directPath "IncidentNote")
        (lengthLiteral 100 (-2)))).toRawMaximum? =
        some (1, 100) ∧
    (elaborateFlatRuleCondition model ["Claim"]
      (.lengthCompare .greater (directPath "IncidentNote")
        (lengthLiteral (-2147483648) 0))).toRawMaximum? =
        some (1, -2147483648) ∧
    (elaborateFlatRuleCondition model ["Claim"]
      (.literalCompareLength (lengthLiteral 2147483647 0) .less
        (directPath "IncidentNote"))).toRawMaximum? =
        some (1, 2147483647) := by
  native_decide

/- Decimal spellings, fractional values, and one-step overflows reach the bound
gate in either strict orientation and retain its exact diagnostic class. -/
example :
    diagnosticOf (elaborateFlatRuleCondition model ["Claim"]
      (.lengthCompare .greater (directPath "IncidentNote")
        (lengthLiteral 5 1))) = some .internalError ∧
    diagnosticOf (elaborateFlatRuleCondition model ["Claim"]
      (.literalCompareLength (lengthLiteral ((1 : Rat) / 2) 1) .less
        (directPath "IncidentNote"))) = some .internalError ∧
    diagnosticOf (elaborateFlatRuleCondition model ["Claim"]
      (.lengthCompare .greater (directPath "IncidentNote")
        (lengthLiteral 2147483648 0))) = some .internalError ∧
    diagnosticOf (elaborateFlatRuleCondition model ["Claim"]
      (.literalCompareLength (lengthLiteral (-2147483649) 0) .less
        (directPath "IncidentNote"))) = some .internalError := by
  native_decide

example : coreOf (elaborate model ["Claim"]
    (.literalCompareLength (lengthLiteral 5 0) .less
      (directPath "Other"))) =
      some (.compare (.stringLength .greater { id := 2 } 5)) := by
  native_decide

/- A non-strict or nested length use is not the exceptional whole-rule declaration.
Shape wins over an independently invalid decimal spelling. -/
example :
    errorOf (elaborateFlatRuleCondition model ["Claim"]
      (.lengthCompare .greaterEqual (directPath "IncidentNote")
        (lengthLiteral 5 0))) =
        some (.rawStringLength ["Claim", "IncidentNote"]) ∧
    errorOf (elaborateFlatRuleCondition model ["Claim"]
      (.and
        (.lengthCompare .greater (directPath "IncidentNote")
          (lengthLiteral 5 0))
        (.fieldFilled (directPath "Other")))) =
        some (.rawStringLength ["Claim", "IncidentNote"]) ∧
    diagnosticOf (elaborateFlatRuleCondition model ["Claim"]
      (.lengthCompare .greaterEqual (directPath "IncidentNote")
        (lengthLiteral 5 1))) = some .invalidLengthOfRawType := by
  native_decide

/- **`Length`'s parameter asks the group gate on both routes**
   ([checkpoint](../../docs/sources/field-value-read-probes.md#src-field-value-read-predictions)).
   Nested beside a presence, as rows `b6`, `l2` and `l1` read it, a fixed group draws the group class
   on either side of the comparison and an unstarred repeatable group the missing-star class. The
   whole-condition max-length route asks the same gate before recognizing its shape, which no row
   reads: it is this project's assumption by the parameter rule. -/
example :
    let ledgerModel : FlatModel :=
      { model with fields := model.fields ++ [{ other with id := 4, groupPath := ["Claim", "Ledger"], name := "Total" }] }
    let classOf (condition : SurfaceCondition) : Option (Option KernelStaticDiagnostic) :=
      (errorOf (elaborateFlatRuleCondition ledgerModel ["Claim"] condition)).map fun
        | .resolve error => error.diagnostic?
        | _ => none
    let nested (condition : SurfaceCondition) := classOf (.and (.fieldFilled (directPath "Other")) condition)
    [nested (.lengthCompare .greater (directPath "Ledger") (lengthLiteral 0 0)),
      nested (.literalCompareLength (lengthLiteral 0 0) .less (directPath "Ledger")),
      nested (.lengthCompare .greater (directPath "Attachments") (lengthLiteral 0 0)),
      classOf (.lengthCompare .greater (directPath "Ledger") (lengthLiteral 5 0)),
      classOf (.literalCompareLength (lengthLiteral 0 0) .less (directPath "Ledger")),
      classOf (.lengthCompare .greater (directPath "Attachments") (lengthLiteral 5 0))] =
      [some (some .noGroupsAllowed), some (some .noGroupsAllowed), some (some .noWildcard),
        some (some .noGroupsAllowed), some (some .noGroupsAllowed), some (some .noWildcard)] := by
  native_decide

/- The same non-strict decimal-bound shape remains executable for an ordinary String. -/
example : coreOf (elaborate model ["Claim"]
    (.lengthCompare .greaterEqual (directPath "Other")
      (lengthLiteral 5 1))) =
      some (.compare (.stringLength .greaterEqual { id := 2 } 5)) := by
  native_decide

example :
    KernelStaticDiagnostic.kernelCode .internalError = "MVK_INTERNAL_ERROR" ∧
      KernelStaticDiagnostic.kernelCode .invalidLengthOfRawType =
        "MVK_INVALID_LENGTH_OF_RAW_TYPE" ∧
      ElabError.rawStringDiagnostic?
        (.rawStringValue ["Claim", "IncidentNote"]) = none ∧
      ElabError.rawStringDiagnostic?
        (.lengthOperandKindMismatch ["Claim", "Other"] .number) = none := by
  native_decide

/- Presence remains an ordinary stored-cell observation over the same raw declaration. -/
example : rawNote.checkRaw (.parsed (.str "ABCDEF")) = {
    rawPresent := true
    parsed := some (.str "ABCDEF")
    findings := [] } := by
  native_decide

example : (FlatField.string { id := 1 }).evalFilled {
    read := fun id =>
      if id == 1 then rawNote.checkRaw (.parsed (.str "ABCDEF"))
      else malformedCheckedCell } = .fired .value := by
  native_decide

/- A String computation's copied field is a field-value read, which the read's raw gate refuses. The
   repeatable list, aggregate-source, and uniqueness routes read entity lists, not brackets, and share
   their own gate. -/
example : errorOf (elaborateStringExpr model ["Claim"]
    (.field (directPath "IncidentNote"))) =
      some (.resolve (.rawFieldValueRead ["Claim", "IncidentNote"])) := by
  native_decide

example : errorOf (elaborateStarStringValueListSource model ["Claim", "Attachments"] {
    quantifier := .no
    fields := blobStar
    values := ["x"] }) =
      some (.rawStringValue ["Claim", "Attachments", "Blob"]) := by
  native_decide

example : errorOf (elaborateTokenEntitySource model ["Claim"] {
    first := .star blobStar
    rest := [] }) =
      some (.rawStringValue ["Claim", "Attachments", "Blob"]) := by
  native_decide

example : errorOf (elaborateRepetitionNotUniqueSource model ["Claim"] {
    firstKey := blobPath
    restKeys := [] } ["Claim", "Attachments"]) =
      some (.rawStringValue ["Claim", "Attachments", "Blob"]) := by
  native_decide

end A12Kernel.Conformance.RawString
