module

public import A12Kernel.Elaboration.NumericSource
public meta import A12Kernel.Elaboration.NumericSource

@[expose] public section

namespace A12Kernel.Conformance.FieldValueAsNumberSource

open A12Kernel

private def textSource : FlatFieldDecl :=
  { id := 0, groupPath := ["Root"], name := "Code"
    policy := { kind := .string }
    stringPatternSource := some "[0-9]+"
    stringPolicy := { maxLength := some 15 } }

private def enumSource (tokens : List String) : FlatFieldDecl :=
  { id := 1, groupPath := ["Root"], name := "Choice"
    policy := { kind := .enumeration }
    enumeration := some {
      storedTokens := ["A", "B"]
      categories := [{ name := "Numeric", tokens }] } }

private def diagnostic (source : FlatFieldDecl)
    (projection : EnumerationProjectionRef := .stored) : Option (Option String) :=
  match source.resolveFieldValueAsNumberSource projection with
  | .ok _ => none
  | .error error => some (error.diagnostic?.map (·.kernelCode))

example :
    diagnostic textSource = none ∧
    diagnostic { textSource with stringPatternSource := some "[0-9]*" } =
      some (some "MVK_NO_CONVERT_IN_NUMBER") ∧
    diagnostic { textSource with stringPolicy := { maxLength := some 16 } } =
      some (some "MVK_NO_CONVERT_IN_NUMBER") ∧
    diagnostic { textSource with stringPolicy := {} } =
      some (some "MVK_NO_CONVERT_IN_NUMBER") ∧
    diagnostic (enumSource [".5", "-1.25"]) (.category "Numeric") = none ∧
    diagnostic (enumSource [".5", "1."]) (.category "Numeric") =
      some (some "MVK_NO_CONVERT_IN_NUMBER") ∧
    diagnostic (enumSource ["1", "1234567890123456"]) (.category "Numeric") =
      some (some "MVK_NO_CONVERT_IN_NUMBER") := by
  native_decide

example :
    diagnostic textSource (.category "Numeric") = some none ∧
    diagnostic { textSource with customType := some { name := "Custom" } } =
      some none ∧
    diagnostic { textSource with stringValueMode := .raw } = some none ∧
    diagnostic { textSource with policy := { kind := .boolean } } = some none ∧
    diagnostic (enumSource [".5", "2"]) (.category "Missing") = some none ∧
    diagnostic (enumSource [".5"]) (.category "Numeric") = some none := by
  native_decide

private def storedSource (tokens : List String) (holes : List Nat := []) : FlatFieldDecl :=
  { id := 2, groupPath := ["Root"], name := "Code"
    policy := { kind := .enumeration }
    enumeration := some { storedTokens := tokens, tokenlessPositions := holes } }

private def upTo (count : Nat) : List String := (List.range count).map (toString <| · + 1)

/- The stored check stops at the first failing value in the set's order, a token-less entry failing inside it
(a12-dmkits `0bim` rows `list/omit/1/num`, `numeric/s0-1`, `numeric/s0-2`, `numeric/s1-1`, `numeric/s1-2`,
`numeric/s2-2`, `numeric/s3-1`, `numeric/s18-0`, `numeric/s9-0`, `numeric/r80-10` and `numeric/r80-11`,
kernel 31.3.1). `null` and `P` share bucket 0, the first added leading, while `A` falls in bucket 1; thirteen
entries take the table past its threshold and move `P` to bucket 16, behind `null`. Arabic-Indic digits parse. -/
example :
    let internal := some (some "MVK_INTERNAL_ERROR")
    let noConvert := some (some "MVK_NO_CONVERT_IN_NUMBER")
    diagnostic (storedSource ["1"] [1]) = internal ∧
    diagnostic (storedSource ["A", "1"] [0]) = internal ∧
    diagnostic (storedSource ["A", "1"] [1]) = internal ∧
    diagnostic (storedSource ["P", "1"] [0]) = internal ∧
    diagnostic (storedSource ["P", "1"] [1]) = noConvert ∧
    diagnostic (storedSource [" ", "1"] [1]) = noConvert ∧
    diagnostic (storedSource ["-2", "1"] [0]) = internal ∧
    diagnostic (storedSource ["١", "1"]) = none ∧
    diagnostic (storedSource ["+", "1"]) = noConvert ∧
    diagnostic (storedSource ("P" :: upTo 10) [1]) = noConvert ∧
    diagnostic (storedSource ("P" :: upTo 11) [1]) = internal := by
  native_decide

/-- `Name` over `A` and `B` with a `Lane` category of `tokens`, `null` at `absent`, a declaration the consistency
check reports. -/
private def laneSource (tokens : List String) (absent : List Nat) : FlatFieldDecl :=
  { id := 3, groupPath := ["Root"], name := "Name"
    policy := { kind := .enumeration }
    enumeration := some {
      storedTokens := ["A", "B"], consistencyFindings := true
      categories := [{ name := "Lane", tokens, absentPositions := absent }] } }

/- A category conversion walks the category's declared values in the same set order, a declaration the
consistency check reports included: a `null` position fails as an internal error and an empty one as a
conversion, and `P` and `null`, sharing bucket 0, fail by which comes first (a12-dmkits `wd6i` rows
`t3/2/num/direct`, `t4/2/num/direct`, `t8/2/num/direct` and `t9/2/num/direct`, kernel 31.3.1). -/
example :
    let internal := some (some "MVK_INTERNAL_ERROR")
    let noConvert := some (some "MVK_NO_CONVERT_IN_NUMBER")
    diagnostic (laneSource ["", "1"] [0]) (.category "Lane") = internal ∧
    diagnostic (laneSource ["", "1"] []) (.category "Lane") = noConvert ∧
    diagnostic (laneSource ["P", ""] [1]) (.category "Lane") = noConvert ∧
    diagnostic (laneSource ["", "P"] [0]) (.category "Lane") = internal := by
  native_decide

/- Values sharing `null`'s bucket in a table of 64 form a tree bucket past eight, whose root leads the order
(a12-dmkits `cbmz` rows `o10-0`, `o11-0`, `o32-4` and `o49-4`, kernel 31.3.1): a hole before nine `x` values
fails first, one more `x` value moves `x142` ahead of it, and thirty or forty-seven numeric values between `x8`
and a final hole decide between the two failures by where the tree's root lands. -/
private def colliding : List String := ["x8", "x120", "x142", "x164", "x186", "x241", "x263", "x285", "x340"]

private def collidingNumbers : List String :=
  ["22", "44", "66", "88", "709", "808", "907", "929", "1080", "2070", "2092", "2191", "2290", "3060", "3082",
    "3181", "3280", "4051", "4073", "4095", "4150", "4172", "4194", "4271", "4293", "4370", "4392", "4491",
    "4590", "5041", "5063", "5085", "5140", "5162", "5184", "5261", "5283", "5360", "5382", "5481", "5580",
    "6010", "6032", "6054", "6076", "6098", "6131"]

example :
    let internal := some (some "MVK_INTERNAL_ERROR")
    let noConvert := some (some "MVK_NO_CONVERT_IN_NUMBER")
    diagnostic (storedSource colliding [0]) = internal ∧
    diagnostic (storedSource (colliding ++ ["x362"]) [0]) = noConvert ∧
    diagnostic (storedSource ("x8" :: collidingNumbers.take 30) [31]) = noConvert ∧
    diagnostic (storedSource ("x8" :: collidingNumbers) [48]) = internal := by
  native_decide

end A12Kernel.Conformance.FieldValueAsNumberSource
