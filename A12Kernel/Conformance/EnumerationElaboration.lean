module

public import A12Kernel.Elaboration.Enumeration
public meta import A12Kernel.Elaboration.Enumeration
public import A12Kernel.Elaboration.EnumerationDeclarationNotification
public meta import A12Kernel.Elaboration.EnumerationDeclarationNotification
import all A12Kernel.Elaboration.Enumeration

@[expose] public section

/-! # A12Kernel.Conformance.EnumerationElaboration — ordinary closed declaration locks -/

namespace A12Kernel.Conformance.EnumerationElaboration

open A12Kernel

private def display (locale stored text : String) : EnumerationDisplayFact :=
  { locale, stored, display := text }

private def category (name : String) (tokens : List String) : EnumerationCategoryDeclaration :=
  { name, tokens }

private def declaration (storedTokens : List String)
    (displayFacts : List EnumerationDisplayFact := [])
    (categories : List EnumerationCategoryDeclaration := []) : EnumerationDeclaration :=
  { storedTokens, displayFacts, categories }

private def rejectsWith (source : EnumerationDeclaration)
    (expected : EnumerationDeclarationError) : Bool :=
  match source.validate with
  | .error actual => actual == expected
  | .ok () => false

private def isAccepted (source : EnumerationDeclaration) : Bool :=
  match source.validate with
  | .ok () => true
  | .error _ => false

example : rejectsWith (declaration []) .emptyStoredDomain := by native_decide

example : isAccepted (declaration ["", "B"]) := by native_decide

example : rejectsWith (declaration ["A", "A"]) (.duplicateStoredToken "A") := by native_decide

example : isAccepted {
    storedTokens := ["A", "B"]
    defaultStoredToken := some "B"
  } := by
  native_decide

example : rejectsWith {
    storedTokens := ["A", "B"]
    defaultStoredToken := some "C"
  } (.unknownDefaultStoredToken "C") := by
  native_decide

/- The S-value law reads both sides after Java's `trim` and asks nothing of a blank default, while a
no-break space is no trimmed character and a case difference names nothing (spec/01 §1.3). -/
example : [" B", "B\t", " ", "\t"].all (fun token => isAccepted { storedTokens := ["A", "B"], defaultStoredToken := some token }) ∧
    isAccepted { storedTokens := [" B"], defaultStoredToken := some "B" } ∧
    rejectsWith { storedTokens := ["A", "B"], defaultStoredToken := some "b" } (.unknownDefaultStoredToken "b") ∧
    rejectsWith { storedTokens := ["A", "B"], defaultStoredToken := some "\u00A0B" }
      (.unknownDefaultStoredToken "\u00A0B") := by
  native_decide

example : rejectsWith (declaration ["A"] [display "en" "B" "Bee"])
    (.unknownDisplayStoredToken "en" "B") := by native_decide

example : rejectsWith (declaration ["A", "B"] [display "en" "A" "Ay"])
    (.incompleteDisplayLocale "en" "B") := by native_decide

example : rejectsWith (declaration ["A", "B"]
    [display "en" "A" "Same", display "en" "B" "Same"])
    (.duplicateDisplayText "en" "Same") := by native_decide

example : rejectsWith (declaration ["A"]
    [display "en" "A" "Ay", display "en" "A" "Again"])
    (.duplicateDisplayStoredToken "en" "A") := by native_decide

example : rejectsWith (declaration ["A", "B"] []
    [category "" ["X", "Y"]]) (.emptyCategoryName 0) := by native_decide

example : rejectsWith (declaration ["A", "B"] []
    [category "Kind" ["X", "Y"], category "Kind" ["P", "Q"]])
    (.duplicateCategoryName "Kind") := by native_decide

example : rejectsWith (declaration ["A", "B"] []
    [category "Kind" ["X"]]) (.categoryArityMismatch "Kind" 2 1) := by native_decide

/-- **The arity mismatch surfaces two codes, and the direction picks which.** A shortfall and a
surplus are one local validator error because the payload separates them, but the Kernel reports a
notification per element: the unclassified stored values on the shortfall side and the surplus
category tokens on the other. The surplus row is the one an account keyed on "a category is missing a
value" gets wrong. -/
example :
    (declaration ["A", "B"] [] [category "Kind" ["X"]]).validate.toOption.isNone ∧
    (declaration ["A", "B"] [] [category "Kind" ["X"]]).notifications .defaultBmp =
      [.missingCategoryValue "Kind" "B"] ∧
    (declaration ["A", "B"] [] [category "Kind" ["X", "Y", "Z", "W"]]).notifications .defaultBmp =
      [.missingInternalValue "Kind" "Z", .missingInternalValue "Kind" "W"] ∧
    (EnumerationDeclarationNotification.missingCategoryValue "Kind" "B").kernelCode? =
      some "MVK_MISSING_CATEGORY_VALUE" ∧
    (EnumerationDeclarationNotification.missingInternalValue "Kind" "Z").kernelCode? =
      some "MVK_MISSING_INTERNAL_VALUE" := by
  native_decide

/-- An empty category token list is a shortfall rather than a class of its own, so it draws the
shortfall code once per stored value, which the first-refusal validator cannot express. -/
example : rejectsWith (declaration ["A", "B"] [] [category "Kind" []])
      (.categoryArityMismatch "Kind" 2 0) ∧
    (declaration ["A", "B"] [] [category "Kind" []]).notifications .defaultBmp =
      [.missingCategoryValue "Kind" "A", .missingCategoryValue "Kind" "B"] := by
  native_decide

/-- The two classes the Kernel raises without a code carry no code here either, and an empty stored
domain raises nothing because the Kernel never builds such a model. -/
example :
    EnumerationDeclarationNotification.supplementaryCharacter.kernelCode? = none ∧
    (EnumerationDeclarationNotification.repeatedValue "A").kernelCode? = none ∧
    (declaration [] [] [category "Kind" ["X"]]).notifications .defaultBmp = [] := by
  native_decide

example : rejectsWith (declaration ["A", "B"] []
    [category "Kind" ["X", ""]]) (.emptyCategoryToken "Kind" 1) := by native_decide

private def complete : EnumerationDeclaration :=
  declaration ["A", "B"]
    [display "en" "A" "Ay", display "en" "B" "Bee",
      display "de" "A" "Ah", display "de" "B" "Bee"]
    [category "Kind" ["Shared", "Shared"]]

example : isAccepted complete := by native_decide

private def checkedComplete : CheckedEnumerationDeclaration :=
  { declaration := complete, wellFormed := by rfl }

example : checkedComplete.storedProjection.tokenFor? "B" = some "B" := by native_decide

example : checkedComplete.categoryTokenFor? "Kind" "B" = some "Shared" := by native_decide

example : (checkedComplete.categoryProjection? "kind").isNone := by native_decide

/-! ## Value entries that declare no token

Kernel 31.1.1 reads past a misspelled `value` member, so the entry keeps its position (a12-dmkits
`CheckerReaderBindingAgreementTest` at 1124b523f, KF655; the retained rows are locked through the readers in
`DeclarationShapeLocks`). Each row below is a payload the rows' class sets do not show. -/

private def withTokenless (storedTokens : List String) (tokenlessPositions : List Nat)
    (categories : List EnumerationCategoryDeclaration := []) : EnumerationDeclaration :=
  { storedTokens, tokenlessPositions, categories }

/-- The entries are the stored tokens with a hole at each token-less position. Without categories the hole is
admitted and adds no stored value: kernel 31.1.1 refuses "Beta" and "X" there, and admits "A" and "C" (derived-row
capture of 2026-11-04, `request-e.json`). Beside a category the hole is refused after every other check, since its
runtime pairing is unmeasured, and an empty domain comes first. -/
example :
    (withTokenless ["A", "B"] [1]).valueEntries = [some "A", none, some "B"] ∧
    (withTokenless [] [0, 1]).valueEntries = [none, none] ∧
    isAccepted (withTokenless ["A", "C"] [1]) ∧
    rejectsWith (withTokenless ["A", "B"] [1] [category "Band" ["x", "y"]]) (.tokenlessEntry 1) ∧
    rejectsWith (withTokenless ["A", "C"] [1, 2]) (.tokenlessEntry 1) ∧
    rejectsWith (withTokenless [] [0, 1]) .emptyStoredDomain := by
  native_decide

/-- **A hole keeps its position in the pairing.** The token at the hole is a surplus, and the value after it
is the one left without a token; a pairing over the entries that carry a token would admit this declaration. -/
example :
    (withTokenless ["OPEN", "CLOSED"] [1] [category "State" ["A", "B"]]).notifications .defaultBmp =
      [.missingCategoryValue "State" "CLOSED", .missingInternalValue "State" "B"] ∧
    (withTokenless ["OPEN"] [0] [category "State" ["A"]]).notifications .defaultBmp =
      [.missingCategoryValue "State" "OPEN", .missingInternalValue "State" "A"] := by
  native_decide

/-- **Two holes are one repeated value and no duplicate of a stored token.** The absent token repeats as written,
while the duplicate classes read trimmed tokens and never reach it; a single hole repeats nothing, and a hole
beside a repeated stored token leaves that token's own classes unchanged. -/
example :
    (withTokenless ["OPEN"] [1, 2]).notifications .defaultBmp = [.repeatedTokenless] ∧
    (withTokenless ["OPEN"] [1]).notifications .defaultBmp = [] ∧
    (withTokenless ["A", "A"] [2]).notifications .defaultBmp = [.internalValuesDuplicate "A", .repeatedValue "A"] := by
  native_decide

/-- No entry carries a token: the class is raised once however many entries there are, after the pairing's
surplus notification and before the repeated absent token (a12-dmkits `p7ng`, kernel 31.3.1), and a single hole
already raises it. -/
example :
    (withTokenless [] [0]).notifications .defaultBmp = [.internalValuesMissing] ∧
    (withTokenless [] [0, 1] [category "Band" ["STANDARD"]]).notifications .defaultBmp =
      [.missingInternalValue "Band" "STANDARD", .internalValuesMissing, .repeatedTokenless] ∧
    EnumerationDeclarationNotification.internalValuesMissing.kernelCode? = some "MVK_INTERNAL_VALUES_MISSING" ∧
    EnumerationDeclarationNotification.repeatedTokenless.kernelCode? = none := by
  native_decide

/-- **Repeats past seven in one bucket of 64 follow the tree bucket.** Ten or twelve values sharing a bucket, each
written twice, report their repeats root first, then each later value after its tree parent (a12-dmkits `cbmz`
rows `duplicates/10` and `duplicates/12`, kernel 31.3.1). -/
example :
    let colliding := ["x8", "x120", "x142", "x164", "x186", "x241", "x263", "x285", "x340", "x362", "x384", "x461"]
    let repeats (count : Nat) := (EnumerationDeclaration.repeatedEntryNotifications
      ((colliding.take count ++ colliding.take count).map some)).filterMap fun
        | .repeatedValue value => some value
        | _ => none
    repeats 10 = ["x263", "x362", "x340", "x285", "x241", "x186", "x164", "x142", "x120", "x8"] ∧
    repeats 12 = ["x263", "x362", "x384", "x461", "x340", "x285", "x241", "x186", "x164", "x142", "x120", "x8"] := by
  native_decide

end A12Kernel.Conformance.EnumerationElaboration
