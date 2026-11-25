module

public import A12Kernel.Reference.Dm.ParallelValidation
public meta import A12Kernel.Reference.Dm.ParallelValidation

@[expose] public section

/-! # A parallel iteration over an index naming no field

Kernel 30.8.1 built no model whose group nominated an index field naming none of its children. Kernel 31.1.1
builds it, the declaration drawing `MVK_INVALID_INDEX_FIELD`, and a rule joining that group with a keyed
partner settles the walk on the declared index and fails its name stage with `MVK_INDEX_FIELD_INVALID`,
whichever side declares it and on a value read as on a presence read. The same rule with the name resolved
is admitted. The [capture](../../../evidence/kernel-31.1.1/captures/unresolved-parallel-index-2026-11-05/)
measures every row below; each Kernel row also carries the declaration's own class, which the rule check
does not judge.
-/

namespace A12Kernel.Dm.UnresolvedParallelIndexLocks

open Lean A12Kernel

/-- `Et` holding the repeatable `Rows`, nominating `rowsIndex` as its index beside its Number `Key` and String
`Note`, and the repeatable `Side`, nominating `sideIndex` beside its own Number `Key` and String `Val`. -/
private def model (sideIndex : String) (rowsIndex : String := "Key") : Except String Json :=
  Json.parse (r#"{"header":{"id":"U_DM","modelType":"document","modelVersion":"29.4.0","locales":[{"code":"en_US"}]},
"content":{"modelInfo":{"name":"U_DM"},"modelConfig":{"timeZone":"Europe/Berlin","conditionLanguage":{"code":"en_US"}},
"modelRoot":{"rootGroups":[{"type":"Group","id":"/Et","name":"Et","Group":{"repeatability":5,"elements":[
{"type":"Group","id":"/Et/Rows","name":"Rows","Group":{"repeatability":5,"indexFieldName":""# ++ rowsIndex ++ r#"","elements":[
{"type":"Field","id":"/Et/Rows/Key","name":"Key","Field":{"fieldType":{"type":"NumberType","NumberType":{"maxFractionalDigits":0}}}},
{"type":"Field","id":"/Et/Rows/Note","name":"Note","Field":{"fieldType":{"type":"StringType"}}}]}},
{"type":"Group","id":"/Et/Side","name":"Side","Group":{"repeatability":5,"indexFieldName":""# ++ sideIndex ++ r#"","elements":[
{"type":"Field","id":"/Et/Side/Key","name":"Key","Field":{"fieldType":{"type":"NumberType","NumberType":{"maxFractionalDigits":0}}}},
{"type":"Field","id":"/Et/Side/Val","name":"Val","Field":{"fieldType":{"type":"StringType"}}}]}}]}}]}}}"#)

/-- The rule's admission: `none` when admitted, else its class, or `"unclassed"` for a refusal naming none. -/
private def ruleClass (sideIndex : String) (group : List String) (errorPath condition : String)
    (rowsIndex : String := "Key") : Option String :=
  match model sideIndex rowsIndex >>= readModel with
  | .error _ => some "no model"
  | .ok dm =>
      let rule : DmRule := { group, name := "R", severity := "ERROR", errorCode := "R", condition
                             errorEntityRelPath := errorPath }
      match checkValidationRule dm .english rule with
      | .ok _ => none
      | .error refusal => some (refusal.kernelClass?.getD "unclassed")

example :
    ruleClass "Nokey" ["Et", "Rows"] "../Note" "FieldFilled(/Et/Rows/Note) And FieldFilled(/Et/Side/Val)" =
      some "MVK_INDEX_FIELD_INVALID" ∧
    ruleClass "Key" ["Et", "Rows"] "../Note" "FieldFilled(/Et/Rows/Note) And FieldFilled(/Et/Side/Val)" = none ∧
    ruleClass "Nokey" ["Et", "Rows"] "../Note" "FieldFilled(/Et/Rows/Note)" = none ∧
    ruleClass "Nokey" ["Et", "Side"] "../Val" "FieldFilled(/Et/Side/Val) And FieldFilled(/Et/Rows/Note)" =
      some "MVK_INDEX_FIELD_INVALID" ∧
    ruleClass "Nokey" ["Et", "Rows"] "../Note" "FieldFilled(/Et/Rows/Note) And [/Et/Side/Key] > 0" =
      some "MVK_INDEX_FIELD_INVALID" := by
  native_decide

/-- Two groups nominating the same undeclared name still draw the class, so it follows the name's resolution and
not a disagreement between the names; `RepetitionNotUnique` over both groups draws it too, where its resolved twin
draws `MVK_NOT_IN_SAME_PATH` (a12-dmkits `CheckerUnresolvedParallelIndexAgreementTest` at `3f7f68878`, kernel
31.1.1, [inbound record](../../../docs/sources/inbound-handbacks.md#src-inbound-2026-11-05b)). -/
example :
    ruleClass "Nokey" ["Et", "Rows"] "../Note" "FieldFilled(/Et/Rows/Note) And FieldFilled(/Et/Side/Val)"
        (rowsIndex := "Nokey") = some "MVK_INDEX_FIELD_INVALID" ∧
    ruleClass "Nokey" ["Et"] "../Rows/Note" "RepetitionNotUnique(Rows/Key, Side/Key)" (rowsIndex := "Nokey") =
      some "MVK_INDEX_FIELD_INVALID" ∧
    ruleClass "Key" ["Et"] "../Rows/Note" "RepetitionNotUnique(Rows/Key, Side/Key)" = some "MVK_NOT_IN_SAME_PATH" := by
  native_decide

/-- The admission of a rule over one of the [shared-index capture](../../../evidence/kernel-31.3.1/captures/fc13-dangling-shared-index-2026-11-25/)'s
models, `none` when admitted, else its class or `"unclassed"`. -/
private def sharedClass (json : String) (group : List String) (errorPath condition : String) : Option String :=
  match Json.parse json >>= readModel with
  | .error _ => some "no model"
  | .ok dm =>
      let rule : DmRule := { group, name := "R", severity := "ERROR", errorCode := "R", condition
                             errorEntityRelPath := errorPath }
      match checkValidationRule dm .english rule with
      | .ok _ => none
      | .error refusal => some (refusal.kernelClass?.getD "unclassed")

/-- A repeatable `Et` above the keyed `Rows` and `Side` nominating `Nokey`, which names none of its children
(`D_DM`), counts as a second index group above either joined side as its resolved twin nominating `Id`
(`R_DM`) does, so the join draws the two-groups class on kernel 31.3.1; with no nomination (`N_DM`) it is
admitted, and a rule reading `Rows` alone joins nothing. -/
example :
    let d := include_str "../../../evidence/kernel-31.3.1/captures/fc13-dangling-shared-index-2026-11-25/D_DM.json"
    let r := include_str "../../../evidence/kernel-31.3.1/captures/fc13-dangling-shared-index-2026-11-25/R_DM.json"
    let n := include_str "../../../evidence/kernel-31.3.1/captures/fc13-dangling-shared-index-2026-11-25/N_DM.json"
    let join := "FieldFilled(/Et/Rows/Note) And FieldFilled(/Et/Side/Val)"
    [d, r, n].map (fun m =>
      [sharedClass m ["Et", "Rows"] "../Note" join,
       sharedClass m ["Et", "Rows"] "../Note" "FieldFilled(/Et/Rows/Note) And [/Et/Side/Key] > 0",
       sharedClass m ["Et", "Side"] "../Val" "FieldFilled(/Et/Side/Val) And FieldFilled(/Et/Rows/Note)",
       sharedClass m ["Et", "Rows"] "../Note" "FieldFilled(/Et/Rows/Note)"]) =
      [List.replicate 3 (some "MVK_MULTIPLE_INDEX_FIELDS") ++ [none],
       List.replicate 3 (some "MVK_MULTIPLE_INDEX_FIELDS") ++ [none],
       List.replicate 4 none] := by
  native_decide

/-- A dangling `Rows` below an `Et` resolved on `Id` (`E_DM`) draws the class too, and so does a group target
`Rows/Sub` below the dangling `Et` of `D_DM` (`G_DM`), whose presence alone joins nothing; the resolved group
target's twin is outside `rule check`, which takes a field only. -/
example :
    let e := include_str "../../../evidence/kernel-31.3.1/captures/fc13-dangling-shared-index-2026-11-25/E_DM.json"
    let g := include_str "../../../evidence/kernel-31.3.1/captures/fc13-dangling-shared-index-2026-11-25/G_DM.json"
    [sharedClass e ["Et", "Rows"] "../Note" "FieldFilled(/Et/Rows/Note) And FieldFilled(/Et/Side/Val)",
     sharedClass g ["Et", "Rows"] "../Sub" "GroupFilled(/Et/Rows/Sub) And FieldFilled(/Et/Side/Val)",
     sharedClass g ["Et", "Rows"] "../Sub" "GroupFilled(/Et/Rows/Sub)"] =
      [some "MVK_MULTIPLE_INDEX_FIELDS", some "MVK_MULTIPLE_INDEX_FIELDS", none] := by
  native_decide

end A12Kernel.Dm.UnresolvedParallelIndexLocks
