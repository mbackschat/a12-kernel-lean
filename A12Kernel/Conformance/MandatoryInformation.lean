module

public import A12Kernel.Semantics.MandatoryInformation
public meta import A12Kernel.Semantics.MandatoryInformation

@[expose] public section

/-! # Mandatory-information derivation locks

These cases cover the measured flat, nonrepeatable contributing ERROR-rule fragment, the exact unfiltered singleton-field presence matrix over one direct unindexed repeatable child of a nonrepeatable root, the exact singleton WARNING/INFO severity exclusions, declaration-derived field-required modes and root closure, one model-derived optional repeatable String index requirement, one generated direct nonrepeatable scale-0 Number-copy validation, checked filtered, semantic-indexed, parallel-iterated, and cross-root whole-rule exclusions, and the bounded filled-count and distinct-count slices. The latter captures externally separate referenced-field exclusion, while the executable identities additionally contribute no roots. The cases deliberately exclude wider repetition, index internals and wider indexed shapes, filter internals, other generated rules, and contributing cross-root forms. -/

namespace A12Kernel.Conformance.MandatoryInformation

open A12Kernel

private def rootOf (_ : String) : String := "Form"
private def splitRoot (field : String) : String := if field == "A" then "First" else "Second"
private def countSplitRoot (field : String) : String := if field == "Target" then "Second" else "First"
private def crossRootOf (field : String) : String :=
  if field == "Applicant/Note" || field == "Applicant/Control" then "Applicant" else "Decision"

private def derive (rules : List (MandatoryRule String String)) :
    Option (MandatoryInformation String String) :=
  deriveCheckedMandatoryInformation rootOf rules

private def result (mandatory mandatoryForRootGroup mandatoryRootGroups :
    List String) : Option (MandatoryInformation String String) :=
  some { mandatory, mandatoryForRootGroup, mandatoryRootGroups }

private def ignoredRules : List (MandatoryRule String String) := [
  .ignored (.fieldFilled "A"),
  .ignored (.fieldsNotCollectivelyFilled ["A", "B"]),
  .ignored (.atLeastOneFieldFilled ["A", "B"]),
  .ignored (.allFieldsFilled ["A", "B"]),
  .ignored (.groupFilled "Form"),
  .ignored (.warningFieldNotFilled "A"),
  .ignored (.infoFieldNotFilled "A"),
  .ignored (.filtered ["A"])
]

private def measuredCases : List (List (MandatoryRule String String) ×
    Option (MandatoryInformation String String)) := [
  ([.fieldNotFilled "A"], result ["A"] ["A"] ["Form"]),
  ([.disjoinedFieldNotFilled ["A", "B"]], result ["A", "B"] ["A", "B"] ["Form"]),
  ([.notAllFieldsFilled ["A", "B"]], result ["A", "B"] ["A", "B"] ["Form"]),
  ([.conjoinedFieldNotFilled ["A", "B"]], result [] [] ["Form"]),
  ([.noFieldFilled ["A", "B"]], result [] [] ["Form"]),
  ([.notExactlyOneFieldFilled ["A", "B"]], result [] [] ["Form"]),
  ([.groupNotFilled "Form"], result [] [] ["Form"]),
  (ignoredRules, result [] [] []),
  ([.fieldGuardedNotFilled "A" "B"], result [] [] []),
  ([.fieldNotFilled "A", .fieldGuardedNotFilled "A" "B"], result ["A", "B"] ["A", "B"] ["Form"]),
  ([.fieldGuardedNotFilled "A" "B", .fieldNotFilled "A"], result ["A", "B"] ["A", "B"] ["Form"]),
  ([.fieldGuardedNotFilled "B" "C", .fieldGuardedNotFilled "A" "B", .fieldNotFilled "A"], result ["A", "B", "C"] ["A", "B", "C"] ["Form"]),
  ([.fieldGuardedNotFilled "C" "B", .fieldNotFilled "A"], result ["A"] ["A"] ["Form"]),
  ([.rootGuardedNotFilled "Form" "A"], result [] ["A"] []),
  ([.rootGuardedNotFilled "Form" "A", .groupNotFilled "Form"], result ["A"] ["A"] ["Form"])
]

private def declaredRequiredCases : List (List (MandatoryRule String String) ×
    Option (MandatoryInformation String String)) := [
  ([.declaredFieldRequirement .always "AlwaysRequired"],
    result ["AlwaysRequired"] ["AlwaysRequired"] ["Form"]),
  ([.declaredFieldRequirement .ifParentPresent "ParentRequired"],
    result [] ["ParentRequired"] [])
]

private def declaredRequirementClosureCases : List (List (MandatoryRule String String) ×
    Option (MandatoryInformation String String)) := [
  ([
      .declaredFieldRequirement .always "AlwaysRequired",
      .declaredFieldRequirement .ifParentPresent "ParentRequired"
    ], result
      ["AlwaysRequired", "ParentRequired"]
      ["AlwaysRequired", "ParentRequired"]
      ["Form"]),
  ([
      .groupNotFilled "Form",
      .declaredFieldRequirement .ifParentPresent "ParentRequired"
    ], result ["ParentRequired"] ["ParentRequired"] ["Form"]),
  ([
      .fieldNotFilled "Seed",
      .declaredFieldRequirement .ifParentPresent "ParentRequired"
    ], result ["Seed", "ParentRequired"] ["Seed", "ParentRequired"] ["Form"])
]

private def semanticIndexKernelBatch : List (MandatoryRule String String) := [
  .ignored (.semanticIndexed ["Note", "Rows/Value"]),
  .fieldNotFilled "Control"
]

private def parallelIterationKernelBatch : List (MandatoryRule String String) := [
  .ignored (.parallelIterated ["Demand/Note", "Capacity/Units"]),
  .fieldNotFilled "Control"
]

private def crossRootKernelBatch : List (MandatoryRule String String) := [
  .ignored (.crossRoot ["Applicant/Note", "Decision/Other"]),
  .fieldNotFilled "Applicant/Control"
]

private def repeatablePresenceKernelCases : List (List (MandatoryRule String String) ×
    Option (MandatoryInformation String String)) := [
  ([.unfilteredRepeatableFieldPresenceComposition
      .directUnindexedChildOfNonrepeatableRoot
      .disjunction .noFieldFilled
      "Note" "Rows/Value"], result ["Note"] ["Note"] ["Form"]),
  ([.unfilteredRepeatableFieldPresenceComposition
      .directUnindexedChildOfNonrepeatableRoot
      .conjunction .noFieldFilled
      "Note" "Rows/Value"], result [] [] ["Form"]),
  ([.unfilteredRepeatableFieldPresenceComposition
      .directUnindexedChildOfNonrepeatableRoot
      .disjunction .notAllFieldsFilled
      "Note" "Rows/Value"], result ["Note", "Rows/Value"] ["Note", "Rows/Value"] ["Form"]),
  ([.unfilteredRepeatableFieldPresenceComposition
      .directUnindexedChildOfNonrepeatableRoot
      .conjunction .notAllFieldsFilled
      "Note" "Rows/Value"], result [] [] ["Form"]),
  ([.unfilteredRepeatableFieldPresenceComposition
      .directUnindexedChildOfNonrepeatableRoot
      .disjunction .atLeastOneFieldFilled
      "Note" "Rows/Value"], result ["Note"] ["Note"] ["Form"]),
  ([.unfilteredRepeatableFieldPresenceComposition
      .directUnindexedChildOfNonrepeatableRoot
      .conjunction .atLeastOneFieldFilled
      "Note" "Rows/Value"], result [] [] [])
]

private def generatedIndexKernelCases : List (List (MandatoryRule String String) ×
    Option (MandatoryInformation String String)) := [
  ([.ignored (.generatedOptionalRepeatableStringIndexField "Rows/Key")], result [] [] []),
  ([
      .ignored (.generatedOptionalRepeatableStringIndexField "Rows/Key"),
      .fieldNotFilled "Control"
    ], result ["Control"] ["Control"] ["Form"]),
  ([
      .ignored (.generatedOptionalRepeatableStringIndexField "Rows/Key"),
      .declaredFieldRequirement .ifParentPresent "ParentRequired"
    ], result [] ["ParentRequired"] [])
]

private def generatedComputationValidationKernelCases :
    List (List (MandatoryRule String String) ×
      Option (MandatoryInformation String String)) := [
  ([.ignored (.generatedDirectNonrepeatableScale0NumberCopyValidation "Source" "Target")],
    result [] [] []),
  ([
      .ignored (.generatedDirectNonrepeatableScale0NumberCopyValidation "Source" "Target"),
      .fieldNotFilled "Control"
    ], result ["Control"] ["Control"] ["Form"]),
  ([
      .ignored (.generatedDirectNonrepeatableScale0NumberCopyValidation "Source" "Target"),
      .declaredFieldRequirement .ifParentPresent "ParentRequired"
    ], result [] ["ParentRequired"] [])
]

private def deriveFieldCycleKernelBatch? :
    Option (MandatoryInformation String String) :=
  derive [
    .fieldGuardedNotFilled "SeedA" "SeedB",
    .fieldGuardedNotFilled "SeedB" "SeedA",
    .fieldGuardedNotFilled "IdleA" "IdleB",
    .fieldGuardedNotFilled "IdleB" "IdleA",
    .fieldNotFilled "SeedA"
  ]

private def deriveFieldListCycleKernelBatch? :
    Option (MandatoryInformation String String) :=
  derive [
    .fieldListGuardedNotFilled ["AnyA", "AnySupport"] .atLeastOneFilled "AnyB",
    .fieldGuardedNotFilled "AnyB" "AnyA",
    .fieldListGuardedNotFilled ["AllFalseA", "AllFalseSupport"] .allFilled "AllFalseB",
    .fieldGuardedNotFilled "AllFalseB" "AllFalseA",
    .fieldListGuardedNotFilled ["AllTrueA", "AllTrueSupport"] .allFilled "AllTrueB",
    .fieldGuardedNotFilled "AllTrueB" "AllTrueA",
    .fieldListGuardedNotFilled ["IdleA", "IdleSupport"] .atLeastOneFilled "IdleB",
    .fieldGuardedNotFilled "IdleB" "IdleA",
    .fieldNotFilled "AnyA",
    .fieldNotFilled "AllFalseA",
    .fieldNotFilled "AllTrueA",
    .fieldNotFilled "AllTrueSupport"
  ]

private def deriveLongerDirectCycleKernelBatch? :
    Option (MandatoryInformation String String) :=
  derive [
    .fieldGuardedNotFilled "SeedA" "SeedB",
    .fieldGuardedNotFilled "IdleA" "SeedA",
    .fieldGuardedNotFilled "SeedB" "IdleB",
    .fieldGuardedNotFilled "IdleB" "IdleA",
    .fieldNotFilled "SeedA"
  ]

private def deriveMultiListEdgeCycleKernelBatch? :
    Option (MandatoryInformation String String) :=
  derive [
    .fieldListGuardedNotFilled ["IdleA", "AllFalseSupport"]
      .atLeastOneFilled "AnyA",
    .fieldListGuardedNotFilled ["IdleB", "AllTrueSupport"]
      .atLeastOneFilled "IdleA",
    .fieldListGuardedNotFilled ["AllFalseA", "AllFalseSupport"]
      .allFilled "AllFalseB",
    .fieldListGuardedNotFilled ["AnyB", "IdleSupport"]
      .atLeastOneFilled "IdleB",
    .fieldListGuardedNotFilled ["AllFalseB", "AllTrueSupport"]
      .allFilled "AllFalseA",
    .fieldListGuardedNotFilled ["AnyA", "AnySupport"]
      .atLeastOneFilled "AnyB",
    .fieldNotFilled "AnyA"
  ]

/- One finite decision table locks field, root-only, ignored, closure, and guard branches. -/
example : measuredCases.all (fun (rules, expected) => derive rules == expected) := by
  native_decide

/- Declaration-derived field-required modes retain their origin and separate global from root-relative contribution. -/
example : declaredRequiredCases.all (fun (rules, expected) => derive rules == expected) := by
  native_decide

/- Unconditional declaration, root, and direct-field seeds each promote a parent-present declaration through the same root closure. -/
example : declaredRequirementClosureCases.all (fun (rules, expected) =>
    derive rules == expected) := by
  native_decide

/- A semantic index excludes its entire rule rather than only the indexed leaf; the independent direct rule remains visible. -/
example :
    derive semanticIndexKernelBatch =
        result ["Control"] ["Control"] ["Form"] ∧
      derive semanticIndexKernelBatch ≠ derive [
        .disjoinedFieldNotFilled ["Note", "Rows/Value"],
        .fieldNotFilled "Control"
      ] := by
  native_decide

/- A parallel iteration excludes its entire rule rather than exposing an ordinary negative leaf; the independent direct rule remains visible. -/
example :
    derive parallelIterationKernelBatch =
        result ["Control"] ["Control"] ["Form"] ∧
      derive parallelIterationKernelBatch ≠ derive [
        .fieldNotFilled "Demand/Note",
        .fieldNotFilled "Control"
      ] := by
  native_decide

/- Cross-root references exclude their entire rule before root admission; the independent direct rule remains visible. -/
example :
    deriveCheckedMandatoryInformation crossRootOf crossRootKernelBatch =
        result ["Applicant/Control"] ["Applicant/Control"] ["Applicant"] ∧
      deriveCheckedMandatoryInformation crossRootOf crossRootKernelBatch ≠
        deriveCheckedMandatoryInformation crossRootOf [
          .fieldNotFilled "Applicant/Note",
          .fieldNotFilled "Applicant/Control"
        ] := by
  native_decide

/- The unfiltered repeatable presence matrix preserves both operator and connective identity rather than flattening every starred branch into an ordinary negative field. -/
example :
    repeatablePresenceKernelCases.all (fun (rules, expected) =>
      derive rules == expected) ∧
    derive [
      .unfilteredRepeatableFieldPresenceComposition
        .directUnindexedChildOfNonrepeatableRoot
        .disjunction .noFieldFilled
        "Note" "Rows/Value"
    ] ≠ derive [
      .disjoinedFieldNotFilled ["Note", "Rows/Value"]
    ] := by
  native_decide

/- Nested repeatable descendants remain distinguishable from the measured direct child and fail closed. -/
example :
    derive [
      .unfilteredRepeatableFieldPresenceComposition .outsideMeasuredScope
        .disjunction .notAllFieldsFilled "Note" "Rows/Subrows/Value"
    ] = none := by
  native_decide

/- The generated requirement for an optional repeatable index field contributes nothing, leaves a direct control visible, and does not promote a parent-present declaration globally. -/
example : generatedIndexKernelCases.all (fun (rules, expected) =>
    derive rules == expected) := by
  native_decide

/- The generated validation for one direct nonrepeatable scale-0 Number copy contributes nothing, leaves a direct control visible, and does not promote a parent-present declaration globally. -/
example : generatedComputationValidationKernelCases.all (fun (rules, expected) =>
    derive rules == expected) := by
  native_decide

/- Declaration-derived requirements remain isolated from wider authored guards until that interaction is measured. -/
example : derive [
    .declaredFieldRequirement .always "A",
    .fieldGuardedNotFilled "A" "B"
  ] = none := by
  native_decide

/- The retained two-node cycle batch closes the seeded component and leaves the unseeded component inert; the same direct-edge mechanism closes a three-node internal control. -/
example :
    deriveFieldCycleKernelBatch? =
        result ["SeedA", "SeedB"] ["SeedA", "SeedB"] ["Form"] ∧
      derive [
        .fieldGuardedNotFilled "A" "B",
        .fieldGuardedNotFilled "B" "C",
        .fieldGuardedNotFilled "C" "A",
        .fieldNotFilled "A"
      ] = result ["A", "B", "C"] ["A", "B", "C"] ["Form"] := by
  native_decide

/- The retained list-cycle batch preserves existential versus universal truth and leaves an unseeded component inert. -/
example :
    deriveFieldListCycleKernelBatch? = result
      ["AnyA", "AllFalseA", "AllTrueA", "AllTrueSupport", "AnyB", "AllTrueB"]
      ["AnyA", "AllFalseA", "AllTrueA", "AllTrueSupport", "AnyB", "AllTrueB"]
      ["Form"] := by
  native_decide

/- The longer Kernel batches close a four-node direct cycle and a reverse-authored four-node list-guard cycle while leaving its unseeded universal component inert. -/
example :
    deriveLongerDirectCycleKernelBatch? = result
        ["SeedA", "SeedB", "IdleB", "IdleA"]
        ["SeedA", "SeedB", "IdleB", "IdleA"] ["Form"] ∧
      deriveMultiListEdgeCycleKernelBatch? = result
        ["AnyA", "AnyB", "IdleB", "IdleA"]
        ["AnyA", "AnyB", "IdleB", "IdleA"] ["Form"] := by
  native_decide

/- Severity remains authored identity: only the ERROR negative field rule contributes. -/
example :
    derive [
      .ignored (.infoFieldNotFilled "InfoField"),
      .fieldNotFilled "ErrorField"
    ] = result ["ErrorField"] ["ErrorField"] ["Form"] := by
  native_decide

/- The two field sets are not interchangeable, even in this smallest measured fragment. -/
example :
    (derive [.rootGuardedNotFilled "Form" "A"]).map
        MandatoryInformation.mandatory ≠
      (derive [.rootGuardedNotFilled "Form" "A"]).map
        MandatoryInformation.mandatoryForRootGroup := by
  native_decide

/- A seeded two-node cycle closes, while wider root topology, cross-root guards, and unmeasured flat-list shapes fail closed. -/
example :
    deriveCheckedMandatoryInformation rootOf
        [.fieldGuardedNotFilled "A" "B", .fieldGuardedNotFilled "B" "A", .fieldNotFilled "A"] =
          result ["A", "B"] ["A", "B"] ["Form"] ∧
      deriveCheckedMandatoryInformation splitRoot
        [.fieldNotFilled "A", .fieldNotFilled "B"] = none ∧
      deriveCheckedMandatoryInformation splitRoot
        [.fieldGuardedNotFilled "A" "B"] = none ∧
      deriveCheckedMandatoryInformation (fun _ : String => "Second") [.rootGuardedNotFilled "First" "A"] = none ∧
      derive [.notAllFieldsFilled []] = none ∧
      derive [.disjoinedFieldNotFilled ["A", "B", "C", "D"]] = none ∧
      derive [.disjoinedFieldNotFilled ["A", "A", "B"]] = none ∧
      derive [.disjoinedFieldNotFilled ["A", "A"]] = none ∧
      derive [.conjoinedFieldNotFilled ["A"]] = none ∧
      derive [.notAllFieldsFilled ["A", "B", "C"]] = none ∧
      derive [.noFieldFilled ["A", "A"]] = none ∧
      derive [.notExactlyOneFieldFilled ["A", "B", "C"]] = none := by
  native_decide

private def fieldListGuardCases : List (List (MandatoryRule String String) ×
    Option (MandatoryInformation String String)) := [
  ([
      .fieldListGuardedNotFilled ["A", "B"] .atLeastOneFilled "Target",
      .fieldNotFilled "A"
    ], result ["A", "Target"] ["A", "Target"] ["Form"]),
  ([
      .fieldListGuardedNotFilled ["A", "B"] .allFilled "Target",
      .fieldNotFilled "A",
      .fieldNotFilled "B"
    ], result ["A", "B", "Target"] ["A", "B", "Target"] ["Form"]),
  ([
      .fieldNotFilled "A",
      .fieldListGuardedNotFilled ["A", "B"] .atLeastOneFilled "Target"
    ], result ["A", "Target"] ["A", "Target"] ["Form"]),
  ([
      .fieldNotFilled "A",
      .fieldListGuardedNotFilled ["A", "B"] .allFilled "Target"
    ], result ["A"] ["A"] ["Form"]),
  ([
      .fieldNotFilled "C",
      .fieldListGuardedNotFilled ["A", "B"] .atLeastOneFilled "Target"
    ], result ["C"] ["C"] ["Form"])
]

/- The flat existential and universal list guards close in either authored order and remain distinct when only one premise is mandatory. -/
example :
    fieldListGuardCases.all (fun (rules, expected) => derive rules == expected) ∧
      derive [
        .fieldNotFilled "A",
        .fieldListGuardedNotFilled ["A", "B"] .atLeastOneFilled "Target"
      ] ≠ derive [
        .fieldNotFilled "A",
        .fieldListGuardedNotFilled ["A", "B"] .allFilled "Target"
      ] := by
  native_decide

/- The retained Kernel batch keeps both guard identities and both truth values in one reverse-authored ruleset. -/
example :
    derive [
      .fieldListGuardedNotFilled ["A1", "B1"] .atLeastOneFilled "TAnyTrue",
      .fieldListGuardedNotFilled ["A3", "B3"] .allFilled "TAllTrue",
      .fieldListGuardedNotFilled ["A4", "B4"] .allFilled "TAllFalse",
      .fieldListGuardedNotFilled ["A2", "B2"] .atLeastOneFilled "TAnyFalse",
      .fieldNotFilled "A1",
      .fieldNotFilled "A3",
      .fieldNotFilled "B3",
      .fieldNotFilled "A4"
    ] = result
      ["A1", "A3", "B3", "A4", "TAnyTrue", "TAllTrue"]
      ["A1", "A3", "B3", "A4", "TAnyTrue", "TAllTrue"]
      ["Form"] := by
  native_decide

/- Empty or duplicate lists and cross-root targets remain outside the checked flat slice; an unseeded field-list cycle is accepted but inert. -/
example :
    derive [.fieldListGuardedNotFilled [] .atLeastOneFilled "Target"] = none ∧
      derive [.fieldListGuardedNotFilled ["A", "A"] .allFilled "Target"] = none ∧
      derive [
        .fieldListGuardedNotFilled ["B"] .atLeastOneFilled "A",
        .fieldGuardedNotFilled "A" "B"
      ] = result [] [] [] ∧
      deriveCheckedMandatoryInformation splitRoot [
        .fieldNotFilled "A",
        .fieldListGuardedNotFilled ["A"] .atLeastOneFilled "B"
      ] = none := by
  native_decide

private def checkedThreshold? (value : Rat) (authoredScale : Int := 0) :
    Option CheckedMandatoryCountThreshold :=
  checkMandatoryCountThreshold { value, authoredScale }

private def deriveGeneratedIndexCountIsolation? :
    Option (MandatoryInformation String String) := do
  let threshold ← checkedThreshold? 1
  derive [
    .ignored (.generatedOptionalRepeatableStringIndexField "A"),
    .countGuardedNotFilled ["A", "B"] .countGreaterEqual
      (some threshold) "GuardTarget"
  ]

private def deriveGeneratedCopyCountIsolation? :
    Option (MandatoryInformation String String) := do
  let threshold ← checkedThreshold? 1
  derive [
    .ignored (.generatedDirectNonrepeatableScale0NumberCopyValidation "A" "GeneratedTarget"),
    .countGuardedNotFilled ["A", "B"] .countGreaterEqual
      (some threshold) "GuardTarget"
  ]

/- Generated explanation references do not turn an otherwise isolated count operand into a reused field. -/
example :
    deriveGeneratedIndexCountIsolation? = result [] [] [] ∧
      deriveGeneratedCopyCountIsolation? = result [] [] [] := by
  native_decide

private def deriveCountLess? (value : Rat) (authoredScale : Int := 0) :
    Option (MandatoryInformation String String) := do
  let threshold ← checkedThreshold? value authoredScale
  derive [.countLessThan ["A", "B"] (some threshold)]

private def deriveCountGuard? (comparison : MandatoryCountGuardComparison)
    (value : Rat) (target : String) :
    Option (MandatoryInformation String String) := do
  let threshold ← checkedThreshold? value
  derive [
    .fieldNotFilled "A",
    .fieldNotFilled "B",
    .countGuardedNotFilled ["A", "B"] comparison (some threshold) target
  ]

private def deriveDifferentValuesLess? (value : Rat) :
    Option (MandatoryInformation String String) := do
  let threshold ← checkedThreshold? value
  derive [.differentValuesLessThan ["A", "B"] (some threshold)]

private def deriveDifferentValuesGuard? (value : Rat) (target : String) :
    Option (MandatoryInformation String String) := do
  let threshold ← checkedThreshold? value
  derive [
    .fieldNotFilled "A",
    .fieldNotFilled "B",
    .differentValuesGuardedNotFilled ["A", "B"] .countGreaterEqual
      (some threshold) target
  ]

private def deriveDistinctCountKernelBatch? :
    Option (MandatoryInformation String String) := do
  let rootThreshold ← checkedThreshold? 1
  let guardThreshold ← checkedThreshold? 2
  derive [
    .differentValuesGuardedNotFilled ["A", "B"] .countGreaterEqual
      (some guardThreshold) "DistinctTarget",
    .countGuardedNotFilled ["A", "B"] .countGreaterEqual
      (some guardThreshold) "FilledTarget",
    .differentValuesLessThan ["A", "B"] (some rootThreshold),
    .countLessThan ["A", "B"] (some rootThreshold),
    .fieldNotFilled "A",
    .fieldNotFilled "B"
  ]

private def deriveFalseCountKernelBatch? :
    Option (MandatoryInformation String String) := do
  let two ← checkedThreshold? 2
  let three ← checkedThreshold? 3
  let one ← checkedThreshold? 1
  derive [
    .countGuardedNotFilled ["A", "B"] .countGreaterEqual (some two) "GeTrue",
    .countGuardedNotFilled ["A", "B"] .countGreaterEqual (some three) "GeFalse",
    .countGuardedNotFilled ["A", "B"] .countGreater (some one) "GtTrue",
    .countGuardedNotFilled ["A", "B"] .countGreater (some two) "GtFalse",
    .countGuardedNotFilled ["A", "B"] .literalLessEqualCount (some two) "ReverseLeTrue",
    .countGuardedNotFilled ["A", "B"] .literalLessEqualCount (some three) "ReverseLeFalse",
    .countGuardedNotFilled ["A", "B"] .literalLessThanCount (some one) "ReverseLtTrue",
    .countGuardedNotFilled ["A", "B"] .literalLessThanCount (some two) "ReverseLtFalse",
    .fieldNotFilled "A",
    .fieldNotFilled "B"
  ]

private def deriveCountSeedCardinalityKernelBatch? :
    Option (MandatoryInformation String String) := do
  let two ← checkedThreshold? 2
  derive [
    .countGuardedNotFilled ["ZeroA", "ZeroB"] .countGreaterEqual
      (some two) "ZeroTarget",
    .countGuardedNotFilled ["OneA", "OneB"] .countGreaterEqual
      (some two) "OneTarget",
    .countGuardedNotFilled ["TwoA", "TwoB"] .countGreaterEqual
      (some two) "TwoTarget",
    .fieldNotFilled "OneA",
    .fieldNotFilled "TwoA",
    .fieldNotFilled "TwoB"
  ]

private def deriveCrossRootDifferentValuesGuard? :
    Option (MandatoryInformation String String) := do
  let threshold ← checkedThreshold? 2
  deriveCheckedMandatoryInformation countSplitRoot [
    .fieldNotFilled "A",
    .fieldNotFilled "B",
    .differentValuesGuardedNotFilled ["A", "B"] .countGreaterEqual
      (some threshold) "Target"
  ]

private def deriveWithThreshold? (value : Rat)
    (rules : CheckedMandatoryCountThreshold →
      List (MandatoryRule String String)) :
    Option (MandatoryInformation String String) := do
  let threshold ← checkedThreshold? value
  derive (rules threshold)

/- The checked threshold retains the authored literal even when host narrowing produces the same `-1` used for no numeric bound. -/
example :
    (checkedThreshold? 4294967295).map (fun threshold =>
      (threshold.authored, threshold.narrowed)) =
        some ({ value := 4294967295, authoredScale := 0 }, -1) := by
  native_decide

/- Standalone count-root contribution follows the narrowed host value's positive partition, not exact mathematical magnitude. -/
example :
    deriveCountLess? 1 = result [] [] ["Form"] ∧
      deriveCountLess? 3 = result [] [] ["Form"] ∧
      deriveCountLess? 0 = result [] [] [] ∧
      deriveCountLess? (-1) = result [] [] [] ∧
      deriveCountLess? 4294967295 = result [] [] [] ∧
      deriveCountLess? 4294967296 = result [] [] [] ∧
      deriveCountLess? 4294967297 = result [] [] ["Form"] ∧
      deriveCountLess? 4294967299 = result [] [] ["Form"] ∧
      deriveCountLess? (-6 / 10) 1 = result [] [] [] := by
  native_decide

/- Filled-count and distinct-count rules share standalone root contribution, but only the filled-count comparison can enable a mandatory target in this checked slice. -/
example :
    deriveCountLess? 1 = deriveDifferentValuesLess? 1 ∧
      deriveCountGuard? .countGreaterEqual 2 "FilledTarget" =
        result ["A", "B", "FilledTarget"] ["A", "B", "FilledTarget"] ["Form"] ∧
      deriveDifferentValuesGuard? 2 "DistinctTarget" =
        result ["A", "B"] ["A", "B"] ["Form"] ∧
      deriveDistinctCountKernelBatch? =
        result ["A", "B", "FilledTarget"] ["A", "B", "FilledTarget"] ["Form"] := by
  native_decide

/- The distinct-count guard admits only the exact two-operand authored-scale-zero direct-seed `>= 2` shape and isolated target-only `>= 0`/`>= 1` pair. -/
example :
      derive [.differentValuesLessThan ["A", "A"] none] = none ∧
      derive [.differentValuesLessThan [] none] = none ∧
      deriveDifferentValuesGuard? (-1) "SentinelTarget" = none ∧
      deriveDifferentValuesGuard? 0 "ZeroTarget" = none ∧
      deriveDifferentValuesGuard? 3 "FalseTarget" = none ∧
      derive [
        .fieldNotFilled "A",
        .fieldNotFilled "B",
        .differentValuesGuardedNotFilled ["A", "B"] .countGreaterEqual
          none "AbsentTarget"
      ] = none ∧
      deriveWithThreshold? 2 (fun threshold => [
        .differentValuesGuardedNotFilled ["A", "B"] .countGreaterEqual
          (some threshold) "Target"
      ]) = none ∧
      deriveWithThreshold? 2 (fun threshold => [
        .fieldNotFilled "A",
        .fieldNotFilled "B",
        .differentValuesGuardedNotFilled ["A", "A"] .countGreaterEqual
          (some threshold) "Target"
      ]) = none ∧
      deriveWithThreshold? 2 (fun threshold => [
        .fieldNotFilled "Seed",
        .fieldGuardedNotFilled "Seed" "A",
        .fieldNotFilled "B",
        .differentValuesGuardedNotFilled ["A", "B"] .countGreaterEqual
          (some threshold) "Target"
      ]) = none ∧
      deriveWithThreshold? 2 (fun threshold => [
        .fieldNotFilled "A",
        .fieldNotFilled "B",
        .fieldGuardedNotFilled "A" "Other",
        .differentValuesGuardedNotFilled ["A", "B"] .countGreaterEqual
          (some threshold) "Target"
      ]) = none ∧
      deriveWithThreshold? 2 (fun threshold => [
        .fieldNotFilled "A",
        .fieldNotFilled "B",
        .differentValuesGuardedNotFilled ["A", "B"] .countGreaterEqual
          (some threshold) "Target",
        .ignored (.fieldFilled "Target")
      ]) = none ∧
      deriveCrossRootDifferentValuesGuard? = none := by
  native_decide

/- Every measured count-guard spelling admits a true guard except when the checked threshold carries the `-1` sentinel. -/
example :
    deriveCountGuard? .countGreaterEqual 0 "GeZero" =
        result ["A", "B", "GeZero"] ["A", "B", "GeZero"] ["Form"] ∧
      deriveCountGuard? .countGreater (-2) "GtMinusTwo" =
        result ["A", "B", "GtMinusTwo"] ["A", "B", "GtMinusTwo"] ["Form"] ∧
      deriveCountGuard? .literalLessEqualCount 0 "ReverseZero" =
        result ["A", "B", "ReverseZero"] ["A", "B", "ReverseZero"] ["Form"] ∧
      deriveCountGuard? .literalLessThanCount (-2) "ReverseStrictTrue" =
        result ["A", "B", "ReverseStrictTrue"] ["A", "B", "ReverseStrictTrue"] ["Form"] ∧
      deriveCountGuard? .countGreaterEqual (-1) "GeMinusOne" =
        result ["A", "B"] ["A", "B"] ["Form"] ∧
      deriveCountGuard? .countGreater (-1) "GtMinusOne" =
        result ["A", "B"] ["A", "B"] ["Form"] ∧
      deriveCountGuard? .literalLessEqualCount (-1) "ReverseMinusOne" =
        result ["A", "B"] ["A", "B"] ["Form"] ∧
      deriveCountGuard? .literalLessThanCount (-1) "ReverseStrictMinusOne" =
        result ["A", "B"] ["A", "B"] ["Form"] ∧
      deriveCountGuard? .countGreaterEqual 4294967297 "NarrowOne" =
        result ["A", "B", "NarrowOne"] ["A", "B", "NarrowOne"] ["Form"] ∧
      deriveCountGuard? .literalLessThanCount 4294967297 "ReverseStrictNarrowOne" =
        result ["A", "B", "ReverseStrictNarrowOne"] ["A", "B", "ReverseStrictNarrowOne"] ["Form"] ∧
      deriveCountGuard? .countGreaterEqual 4294967295 "NarrowMinusOne" =
        result ["A", "B"] ["A", "B"] ["Form"] ∧
      deriveCountGuard? .literalLessThanCount 4294967295 "ReverseStrictNarrowMinusOne" =
        result ["A", "B"] ["A", "B"] ["Form"] := by
  native_decide

/- No bound shares the evaluator sentinel outcome without sharing the checked authored-literal identity; isolated unseeded operands remain admissible while malformed or reused operands fail closed. -/
example :
    derive [.countLessThan ["A", "B"] none] = result [] [] [] ∧
      derive [
        .fieldNotFilled "A",
        .fieldNotFilled "B",
        .countGuardedNotFilled ["A", "B"] .countGreaterEqual none "Target"
      ] = result ["A", "B"] ["A", "B"] ["Form"] ∧
      deriveCheckedMandatoryInformation rootOf [
        .countGuardedNotFilled ["A", "B"] .countGreaterEqual none "Target"
      ] = result [] [] [] ∧
      deriveCountGuard? .countGreater 2 "FalseGuard" =
        result ["A", "B"] ["A", "B"] ["Form"] ∧
      deriveCountGuard? .countGreaterEqual 3 "FalseInclusive" =
        result ["A", "B"] ["A", "B"] ["Form"] ∧
      deriveCountGuard? .literalLessEqualCount 3 "FalseReverse" =
        result ["A", "B"] ["A", "B"] ["Form"] ∧
      deriveCountGuard? .literalLessThanCount 2 "FalseReverseStrict" =
        result ["A", "B"] ["A", "B"] ["Form"] ∧
      derive [.countLessThan ["A", "A"] none] = none ∧
      derive [.countLessThan [] none] = none ∧
      derive [
        .fieldNotFilled "A",
        .fieldNotFilled "B",
        .countGuardedNotFilled ["A", "A"] .countGreaterEqual none "Target"
      ] = none ∧
      derive [
        .countGuardedNotFilled [] .countGreaterEqual none "Target"
      ] = none ∧
      derive [
        .fieldNotFilled "A",
        .countGuardedNotFilled ["A", "B"] .countGreaterEqual none "Target"
      ] = result ["A"] ["A"] ["Form"] ∧
      derive [
        .fieldNotFilled "A",
        .fieldNotFilled "B",
        .countGuardedNotFilled ["A", "B"] .countGreaterEqual none "A"
      ] = none ∧
      deriveCheckedMandatoryInformation splitRoot [
        .countLessThan ["A", "B"] none
      ] = none ∧
      deriveCheckedMandatoryInformation countSplitRoot [
        .fieldNotFilled "A",
        .fieldNotFilled "B",
        .countGuardedNotFilled ["A", "B"] .countGreaterEqual none "Target"
      ] = none ∧
      checkedThreshold? (2 / 5) 0 = none := by
  native_decide

/- All four measured comparison spellings admit their false arm without manufacturing a target, even when every guard is authored before its direct seeds. -/
example :
    deriveFalseCountKernelBatch? = result
      ["A", "B", "GeTrue", "GtTrue", "ReverseLeTrue", "ReverseLtTrue"]
      ["A", "B", "GeTrue", "GtTrue", "ReverseLeTrue", "ReverseLtTrue"]
      ["Form"] := by
  native_decide

/- The retained seed-cardinality batch admits isolated zero- and one-seed guards without manufacturing their unmet targets, while the two-seed control entails its target. -/
example :
    deriveCountSeedCardinalityKernelBatch? = result
      ["OneA", "TwoA", "TwoB", "TwoTarget"]
      ["OneA", "TwoA", "TwoB", "TwoTarget"]
      ["Form"] := by
  native_decide

/- The Kernel count-dependency pair entails the count target and both downstream fields only when the dependency-derived operand and direct operand are both available. -/
example :
    deriveWithThreshold? 2 (fun threshold => [
      .countGuardedNotFilled ["OneA", "TwoB"] .countGreaterEqual
        (some threshold) "ZeroTarget",
      .fieldGuardedNotFilled "ZeroTarget" "OneTarget",
      .fieldGuardedNotFilled "ZeroTarget" "TwoTarget",
      .fieldGuardedNotFilled "TwoA" "OneA",
      .fieldNotFilled "TwoA",
      .fieldNotFilled "TwoB"
    ]) = result
      ["TwoA", "TwoB", "OneA", "ZeroTarget", "OneTarget", "TwoTarget"]
      ["TwoA", "TwoB", "OneA", "ZeroTarget", "OneTarget", "TwoTarget"]
      ["Form"] ∧
    deriveWithThreshold? 2 (fun threshold => [
      .countGuardedNotFilled ["OneA", "TwoB"] .countGreaterEqual
        (some threshold) "ZeroTarget",
      .fieldGuardedNotFilled "ZeroTarget" "OneTarget",
      .fieldGuardedNotFilled "ZeroTarget" "TwoTarget",
      .fieldGuardedNotFilled "TwoA" "OneA",
      .fieldNotFilled "TwoA"
    ]) = result ["TwoA", "OneA"] ["TwoA", "OneA"] ["Form"] := by
  native_decide

/- The target-only Kernel pair separates an entailed zero threshold from the adjacent false threshold without making either isolated operand mandatory. -/
example :
    deriveWithThreshold? 0 (fun threshold => [
      .countGuardedNotFilled ["A", "B"] .countGreaterEqual
        (some threshold) "Target"
    ]) = result ["Target"] ["Target"] ["Form"] ∧
    deriveWithThreshold? 1 (fun threshold => [
      .countGuardedNotFilled ["A", "B"] .countGreaterEqual
        (some threshold) "Target"
    ]) = result [] [] [] := by
  native_decide

/- The exact two-operand distinct-count target-only pair contributes nothing; a narrowed alias and wider operand-list sizes remain outside it. -/
example :
    deriveWithThreshold? 0 (fun threshold => [
      .differentValuesGuardedNotFilled ["A", "B"] .countGreaterEqual
        (some threshold) "Target"
    ]) = result [] [] [] ∧
    deriveWithThreshold? 1 (fun threshold => [
      .differentValuesGuardedNotFilled ["A", "B"] .countGreaterEqual
        (some threshold) "Target"
    ]) = result [] [] [] ∧
    deriveWithThreshold? 4294967296 (fun threshold => [
      .differentValuesGuardedNotFilled ["A", "B"] .countGreaterEqual
        (some threshold) "Target"
    ]) = none ∧
    deriveWithThreshold? 0 (fun threshold => [
      .differentValuesGuardedNotFilled ["A"] .countGreaterEqual
        (some threshold) "Target"
    ]) = none ∧
    deriveWithThreshold? 0 (fun threshold => [
      .differentValuesGuardedNotFilled ["A", "B", "C"] .countGreaterEqual
        (some threshold) "Target"
    ]) = none := by
  native_decide

/- The remaining isolated distinct-count comparison spellings retain their exact adjacent threshold pairs while contributing nothing. -/
example :
    deriveWithThreshold? (-2) (fun threshold => [
      .differentValuesGuardedNotFilled ["A", "B"] .countGreater
        (some threshold) "Target"
    ]) = result [] [] [] ∧
    deriveWithThreshold? 0 (fun threshold => [
      .differentValuesGuardedNotFilled ["A", "B"] .countGreater
        (some threshold) "Target"
    ]) = result [] [] [] ∧
    deriveWithThreshold? 0 (fun threshold => [
      .differentValuesGuardedNotFilled ["A", "B"] .literalLessEqualCount
        (some threshold) "Target"
    ]) = result [] [] [] ∧
    deriveWithThreshold? 1 (fun threshold => [
      .differentValuesGuardedNotFilled ["A", "B"] .literalLessEqualCount
        (some threshold) "Target"
    ]) = result [] [] [] ∧
    deriveWithThreshold? (-2) (fun threshold => [
      .differentValuesGuardedNotFilled ["A", "B"] .literalLessThanCount
        (some threshold) "Target"
    ]) = result [] [] [] ∧
    deriveWithThreshold? 0 (fun threshold => [
      .differentValuesGuardedNotFilled ["A", "B"] .literalLessThanCount
        (some threshold) "Target"
    ]) = result [] [] [] ∧
    deriveWithThreshold? (-1) (fun threshold => [
      .differentValuesGuardedNotFilled ["A", "B"] .countGreater
        (some threshold) "Target"
    ]) = none ∧
    deriveWithThreshold? (-3) (fun threshold => [
      .differentValuesGuardedNotFilled ["A", "B"] .literalLessThanCount
        (some threshold) "Target"
    ]) = none ∧
    deriveWithThreshold? 4294967296 (fun threshold => [
      .differentValuesGuardedNotFilled ["A", "B"] .literalLessEqualCount
        (some threshold) "Target"
    ]) = none := by
  native_decide

/- The true filled-count controls separate every newly retained distinct-count spelling from operator collapse. -/
example :
    deriveWithThreshold? (-2) (fun threshold => [
      .countGuardedNotFilled ["A", "B"] .countGreater
        (some threshold) "Target"
    ]) = result ["Target"] ["Target"] ["Form"] ∧
    deriveWithThreshold? 0 (fun threshold => [
      .countGuardedNotFilled ["A", "B"] .literalLessEqualCount
        (some threshold) "Target"
    ]) = result ["Target"] ["Target"] ["Form"] ∧
    deriveWithThreshold? (-2) (fun threshold => [
      .countGuardedNotFilled ["A", "B"] .literalLessThanCount
        (some threshold) "Target"
    ]) = result ["Target"] ["Target"] ["Form"] := by
  native_decide

/- A count target reused by a disjunction and a count operand reached through a deeper dependency stay outside the measured shape, while ordinary downstream field guards consume the admitted count result. -/
example :
    deriveWithThreshold? (-1) (fun threshold => [
      .fieldNotFilled "A",
      .fieldNotFilled "B",
      .disjoinedFieldNotFilled ["Target", "C"],
      .countGuardedNotFilled ["A", "B"] .countGreaterEqual
        (some threshold) "Target"
    ]) = none ∧
      deriveWithThreshold? 2 (fun threshold => [
        .countGuardedNotFilled ["A", "B"] .countGreaterEqual
          (some threshold) "Target",
        .fieldGuardedNotFilled "Seed" "A",
        .fieldGuardedNotFilled "PreSeed" "Seed",
        .fieldNotFilled "PreSeed",
        .fieldNotFilled "B"
      ]) = none ∧
      deriveWithThreshold? 0 (fun threshold => [
        .fieldNotFilled "A",
        .fieldNotFilled "B",
        .fieldGuardedNotFilled "Target" "Dependent",
        .countGuardedNotFilled ["A", "B"] .countGreaterEqual
          (some threshold) "Target"
      ]) = result ["A", "B", "Target", "Dependent"]
        ["A", "B", "Target", "Dependent"] ["Form"] := by
  native_decide

end A12Kernel.Conformance.MandatoryInformation
