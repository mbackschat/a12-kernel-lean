module

public import A12Kernel.Semantics.JavaPattern
import all A12Kernel.Semantics.JavaPattern

@[expose] public section

/-! # A12Kernel.Proofs.JavaPattern — the default-flag classes of the Java-pattern fragment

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
  cases h : javaLineTerminator c <;> simp [JavaPattern.matchesWhole, JavaPattern.run, JavaPattern.ends, h]

/-- The mutual union reader is `List.any` over its members. -/
theorem javaClassItem_anyContains_eq_any (items : List JavaClassItem) (c : Char) :
    JavaClassItem.anyContains items c = items.any (·.contains c) := by
  induction items with
  | nil => simp [JavaClassItem.anyContains]
  | cons item rest ih => simp [JavaClassItem.anyContains, ih]

/-- The `i` flag folds only ASCII: beyond it a caseless range holds exactly its own code points. -/
theorem javaClassItem_caselessRange_beyond_ascii (lower upper c : Char) (beyond : 128 ≤ c.toNat) :
    (JavaClassItem.caselessRange lower upper).contains c = (JavaClassItem.range lower upper).contains c := by
  change 128 ≤ c.val.toNat at beyond
  have upperSame : c.toUpper = c := by
    simp only [Char.toUpper]; split
    · rename_i h
      have below := UInt32.le_iff_toNat_le.1 h.2
      have z : 'z'.val.toNat = 122 := rfl
      omega
    · rfl
  have lowerSame : c.toLower = c := by
    simp only [Char.toLower]; split
    · rename_i h
      have below := UInt32.le_iff_toNat_le.1 h.2
      have z : 'Z'.val.toNat = 90 := rfl
      omega
    · rfl
  simp [JavaClassItem.contains, upperSame, lowerSame]

/-- An anchor and a lookahead consume nothing: every position they reach is one they started from. -/
theorem javaPattern_assertion_zeroWidth (input : Array Char) (captures : JavaCaptures) (starts : List Nat) (i : Nat)
    (pattern : JavaPattern) (assertion : (∃ a, pattern = .anchor a) ∨ ∃ negated body, pattern = .lookahead negated body)
    (reached : i ∈ pattern.ends input captures starts) : i ∈ starts := by
  rcases assertion with ⟨a, rfl⟩ | ⟨negated, body, rfl⟩ <;>
    simp only [JavaPattern.ends, List.mem_filter] at reached <;> exact reached.1

/-- A class matches a one-code-point value exactly when some item contains it, unless the class is
negated. -/
theorem javaPattern_matchesWhole_charClass_singleton (negated : Bool) (items : List JavaClassItem)
    (c : Char) :
    (JavaPattern.charClass negated items).matchesWhole (String.singleton c) =
      (items.any (·.contains c) != negated) := by
  cases h : (items.any (·.contains c) != negated) <;>
    simp_all [JavaPattern.matchesWhole, JavaPattern.run, JavaPattern.ends, javaClassItem_anyContains_eq_any]

/-- Whether no capture is reachable through sequence and alternation, the only nodes `run` descends besides a
capture itself. -/
def JavaPattern.captureFree : JavaPattern → Bool
  | .capture _ _ => false
  | .seq first second | .alt first second => first.captureFree && second.captureFree
  | _ => true

/-- Without a capture, the grouped matcher keeps one group with no captures and reaches exactly the positions
`ends` reaches from all starts at once; the reader erases every group no backreference reads, so such a
pattern runs as `ends` does. -/
theorem javaPattern_run_captureFree (input : Array Char) (pattern : JavaPattern)
    (free : pattern.captureFree = true) (starts : List Nat) :
    pattern.run input [([], starts)] = [([], pattern.ends input [] starts)] := by
  induction pattern generalizing starts with
  | seq first second ihFirst ihSecond =>
      simp only [JavaPattern.captureFree, Bool.and_eq_true] at free
      simp [JavaPattern.run, JavaPattern.ends, ihFirst free.1, ihSecond free.2]
  | alt left right ihLeft ihRight =>
      simp only [JavaPattern.captureFree, Bool.and_eq_true] at free
      simp [JavaPattern.run, JavaPattern.ends, ihLeft free.1, ihRight free.2, JavaPattern.merge,
        List.eraseDups_cons, List.eraseDups_nil]
  | capture => simp [JavaPattern.captureFree] at free
  | _ => simp [JavaPattern.run]

end A12Kernel
