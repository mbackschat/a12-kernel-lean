module

public import A12Kernel.Elaboration.StringPattern
public meta import A12Kernel.Elaboration.StringPattern
import all A12Kernel.Semantics.StringPattern

@[expose] public section

/-! # A12Kernel.Conformance.PatternAdmission — two-stage pattern admission locks

These examples inject only the Java-compilation decision. They lock the independently implemented finite kernel source gate, rejection precedence, and delegation to the existing normalized whole-value matcher consumer.
-/

namespace A12Kernel.Conformance.PatternAdmission

open A12Kernel

private def exactA (value : String) : Bool := value == "A"

private def compilePattern (source : String) : PatternCompilation :=
  if source == "(" || source == "[" then .rejected else .compiled exactA

private def compileExactSource (source : String) : PatternCompilation :=
  .compiled fun value => value == source

private def admittedVerdict? :
    Except (Sum PatternAdmissionError StringPatternRuntimeFault) Verdict → Option Verdict
  | .error _ => none
  | .ok verdict => some verdict

example : classifyStringPattern compilePattern "(" =
    .rejected .javaSyntax := by native_decide

example : classifyStringPattern compilePattern "a++" =
    .rejected .kernelRestriction := by native_decide

example : ["a?+", "a++", "a}+", "a*+"].all
    (fun source => classifyStringPattern compilePattern source ==
      .rejected .kernelRestriction) = true := by native_decide

example : classifyStringPattern compilePattern "(?<=a)b" =
    .rejected .kernelRestriction := by native_decide

example : classifyStringPattern compilePattern "(?<name>a)" =
    .rejected .kernelRestriction := by native_decide

example : classifyStringPattern compilePattern "(?>a)" =
    .rejected .kernelRestriction := by native_decide

example : ["\\A", "\\G", "\\Z", "\\z", "\\a", "\\e", "\\p{L}", "\\Q", "\\E"].all
    (fun source => !kernelPatternSourceAllowed source) = true := by native_decide

/- The escape set holds `p` and not `P`: bare `\P{L}` is admitted while `\P{L}+` is refused for its
   `}+` adjacency, not for the escape ([inbound](../../docs/sources/inbound-handbacks.md#inbound-2026-09-21-corrections)). -/
example : classifyStringPattern compilePattern "\\P{L}" = .admitted ∧
    classifyStringPattern compilePattern "\\P{L}+" = .rejected .kernelRestriction := by
  native_decide

example : classifyStringPattern compilePattern "[a[b]c]" =
    .rejected .kernelRestriction := by native_decide

example : ["a+", "(?=a)a", "(?!a)b", "(?i)abc", "\\R", "\\h", "[a\\[b]", "[a][b]"].all
    (fun source => classifyStringPattern compilePattern source == .admitted) = true := by native_decide

/- Any `]` ends the scan for a nested opener, escaped or not, so an escaped delimiter followed by a
   class opener is admitted although Java reads the second `[` as nested. Measured by the peer on a
   declared index-field pattern ([inbound](../../docs/sources/inbound-handbacks.md#inbound-2026-09-30a-regex-operands)). -/
example : classifyStringPattern compilePattern "[a\\][b]]" = .admitted := by native_decide

/- Admission of an empty authored source is distinct from its runtime failure. -/
example : classifyStringPattern compilePattern "" = .admitted := by native_decide

example : [StringPatternOp.matched, .violated].all (fun op =>
    [SimpleComparisonOperand.value "A" true, .notEvaluated, .unknown .malformed].all
      (fun operand => (evalAdmittedStringPattern compilePattern "" op operand).toOption.isNone)) = true := by
  native_decide

example : classifyStringPattern (fun _ => .rejected) "a++" =
    .rejected .javaSyntax := by native_decide

/- The matcher is the exact capability returned for this source; evaluation cannot substitute a function compiled from another pattern. -/
example : evalAdmittedStringPattern compilePattern "A" .matched
    (.value "A" true) = .ok (.fired .value) := by rfl

example : evalAdmittedStringPattern compilePattern "a++" .matched
    (.value "A" true) = .error (.inl .kernelRestriction) := by rfl

/- A second source predicts the old caller-supplied-matcher failure class: each admitted value retains its own compiler result. -/
example :
    admittedVerdict? (evalAdmittedStringPattern compileExactSource "A" .matched
        (.value "A" true)) = some (.fired .value) ∧
      admittedVerdict? (evalAdmittedStringPattern compileExactSource "B" .matched
        (.value "A" true)) = some .notFired := by
  native_decide

end A12Kernel.Conformance.PatternAdmission
