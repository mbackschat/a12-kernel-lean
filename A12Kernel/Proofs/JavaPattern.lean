module

public import A12Kernel.Semantics.JavaPattern
import all A12Kernel.Semantics.JavaPattern

@[expose] public section

/-! # A12Kernel.Proofs.JavaPattern — the default-flag classes of the regular Java-pattern fragment

Java compiles a declared pattern or a pattern condition without `UNICODE_CHARACTER_CLASS` or `DOTALL`, so
its predefined classes stay ASCII and its dot stops at a line terminator. These laws state that over every
code point, where the [review capture](../../docs/sources/kernel-31-calibration-probes.md#src-fc8-pattern-review)
separates only the code points it ran: Arabic-Indic digits, the no-break space, `é` and the five
terminators. -/

namespace A12Kernel

private theorem char_le_toNat {a b : Char} : a ≤ b ↔ a.toNat ≤ b.toNat := Iff.rfl

/-- `\d`, `\s` and `\w`, and so their negations' complements, hold only for ASCII code points. -/
theorem javaPredefinedClass_contains_ascii (cls : JavaPredefinedClass) (c : Char)
    (member : cls.contains c = true) : c.toNat < 128 := by
  cases cls <;> simp [JavaPredefinedClass.contains, char_le_toNat] at member
  · omega
  · rcases member with ((((h | h) | h) | h) | h) | h <;> first | omega | (subst h; decide)
  · rcases member with ((h | h) | h) | h <;> first | omega | (subst h; decide)

/-- The dot matches exactly the one-code-point values that are not one of Java's five line terminators. -/
theorem javaPattern_matchesWhole_dot_singleton (c : Char) :
    JavaPattern.dot.matchesWhole (String.singleton c) = !javaLineTerminator c := by
  cases h : javaLineTerminator c <;> simp [JavaPattern.matchesWhole, JavaPattern.ends, h]

/-- The mutual union reader is `List.any` over its members. -/
theorem javaClassItem_anyContains_eq_any (items : List JavaClassItem) (c : Char) :
    JavaClassItem.anyContains items c = items.any (·.contains c) := by
  induction items with
  | nil => simp [JavaClassItem.anyContains]
  | cons item rest ih => simp [JavaClassItem.anyContains, ih]

/-- A class matches a one-code-point value exactly when some item contains it, unless the class is
negated. -/
theorem javaPattern_matchesWhole_charClass_singleton (negated : Bool) (items : List JavaClassItem)
    (c : Char) :
    (JavaPattern.charClass negated items).matchesWhole (String.singleton c) =
      (items.any (·.contains c) != negated) := by
  cases h : (items.any (·.contains c) != negated) <;>
    simp_all [JavaPattern.matchesWhole, JavaPattern.ends, javaClassItem_anyContains_eq_any]

end A12Kernel
