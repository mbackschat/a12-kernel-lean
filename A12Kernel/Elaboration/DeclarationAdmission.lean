module

public import A12Kernel.Elaboration.StaticDiagnostic
public import A12Kernel.Semantics.LegalCharset
public import A12Kernel.Semantics.String

@[expose] public section

/-! # Executable declaration metadata admission

An importer or Explain consumer must distinguish unreadable members, failed model construction,
and actual notifications, including notifications without a class key. These checks cover rule and
computation names, a rule's error code and a computation's code, declared or its name; they do not claim a
complete model consistency report.
The phase and competing-slot evidence is owned by the C17 declaration checkpoint in
[model declarations](../../docs/sources/model-structure-and-declaration-probes.md).
-/

namespace A12Kernel

inductive DeclarationStringValue where
  | text (value : String)
  | unreadable
  deriving Repr, BEq, DecidableEq

inductive ExecutableDeclarationKind where
  /-- A container is unreadable. An absent or `null` code leaves no model on kernel 31.1.1 before this stage,
  where 30.8.1 decoded absence as the empty string and `null` as unreadable. -/
  | rule (errorCode : DeclarationStringValue)
  /-- The declared code, read as a scalar's text; absent or `null`, the name stands in for it (kernel 31.3.1,
  format 29.5.0; a12-dmkits KF678). A container leaves no model before this stage. -/
  | computation (errorCode : Option String)
  deriving Repr, BEq, DecidableEq

structure ExecutableDeclaration where
  group : List String
  name : String
  kind : ExecutableDeclarationKind
  deriving Repr, BEq, DecidableEq

inductive DeclarationNotificationKind where
  | reservedName
  | missingCode
  | nameContent
  | codeContent
  | emptyCode
  /-- A supplementary scalar in a judged name or code, in place of that slot's classes. -/
  | supplementaryCharacter
  deriving Repr, BEq, DecidableEq

def DeclarationNotificationKind.diagnostic? : DeclarationNotificationKind → Option KernelStaticDiagnostic
  | .reservedName => some .ruleNameInvalid
  | .missingCode => some .errorCodeMissing
  | .nameContent | .codeContent | .emptyCode | .supplementaryCharacter => none

structure DeclarationNotification where
  declaration : List String
  kind : DeclarationNotificationKind
  deriving Repr, BEq, DecidableEq

inductive DeclarationAdmissionFailure where
  | unreadable (declaration : List String) (member : String)
  | buildFailure (declaration : List String)
  | notifications (findings : List DeclarationNotification)
  deriving Repr, BEq, DecidableEq

namespace ExecutableDeclaration

/-- Java blankness differs from both DSL whitespace and no-break-space trimming (spec/01 §3.2). -/
def blank (text : String) : Bool := text.toList.all fun char =>
  let n := char.toNat
  (9 ≤ n && n ≤ 13) || (28 ≤ n && n ≤ 32) || n == 0x1680 ||
    (0x2000 ≤ n && n ≤ 0x2006) || (0x2008 ≤ n && n ≤ 0x200A) ||
    n == 0x2028 || n == 0x2029 || n == 0x205F || n == 0x3000

private def asciiLetter (char : Char) : Bool :=
  ('a' ≤ char && char ≤ 'z') || ('A' ≤ char && char ≤ 'Z')

private def asciiDigit (char : Char) : Bool := '0' ≤ char && char ≤ '9'

/-- The rule-name field admits an ASCII letter followed by ASCII letters, digits or underscores,
up to 100 characters. The metamodel's formal check precedes its reserved-namespace rule. -/
@[no_expose] def nameAdmitted (name : String) : Bool :=
  name.length ≤ 100 && match name.toList with
    | [] => false
    | first :: rest => asciiLetter first && rest.all (fun c => asciiLetter c || asciiDigit c || c == '_')

private def codeAdmitted (code : String) : Bool :=
  code.length ≤ 100 && code.toList.all (fun c =>
    asciiLetter c || asciiDigit c || c == '_' || c == ' ' || "ÄÖÜäöüß".contains c)

def path (declaration : ExecutableDeclaration) : List String := declaration.group ++ [declaration.name]

/-- Notifications from independent slots coexist. A computation without a declared code has its name judged
by the error-code content law as well as the name law: `C-x` draws both classes, `Cä` and `1C` the name class
alone (capture rows `cpn-dash`, `cpn-umlaut`, `cpn-digit`), while a rule's name meets the name law only. A
declared code takes the name's place in the code slot, and an empty one draws the missing-code class without
the rule's empty-code notification, which belongs to the rule element (a12-dmkits KF678).
Both alphabets judge the text after Java's `trim`, and a slot holding a supplementary scalar draws the
repertoire notification instead of its own classes, once per declaration. The sequence is a stable
local projection, not a claim about Kernel notification order or unrelated consistency checks. -/
@[no_expose] def notifications (declaration : ExecutableDeclaration) : List DeclarationNotification := Id.run do
  let mut findings := []
  let add := fun kind => ({ declaration := declaration.path, kind } : DeclarationNotification)
  let code? := match declaration.kind with
    | .rule (.text code) | .computation (some code) => some code
    | _ => none
  let name := javaTrim declaration.name
  let nameSupplementary := hasSupplementaryScalar name
  if !nameSupplementary then
    if !nameAdmitted name then
      findings := findings ++ [add .nameContent]
    else if name.toLower.startsWith "vk_vk" then
      findings := findings ++ [add .reservedName]
  if declaration.kind == .computation none && !nameSupplementary && !codeAdmitted name then
    findings := findings ++ [add .codeContent]
  let mut codeSupplementary := false
  if let some code := code? then
    codeSupplementary := hasSupplementaryScalar code
    if blank code then findings := findings ++ [add .missingCode]
    else if !codeSupplementary && !codeAdmitted (javaTrim code) then findings := findings ++ [add .codeContent]
    if code.isEmpty && declaration.kind matches .rule _ then findings := findings ++ [add .emptyCode]
  if nameSupplementary || codeSupplementary then findings := findings ++ [add .supplementaryCharacter]
  return findings

/-- Read failures and construction failures suppress all declaration verdicts. Check the complete
batch before projecting any notifications, so a later unreadable declaration cannot leave an
earlier declaration's apparent verdict behind (peer KF420 and rule-slot competing-defect laws). -/
def admitAll (declarations : List ExecutableDeclaration) : Except DeclarationAdmissionFailure Unit := do
  if let some declaration := declarations.find? (fun d => match d.kind with
      | .rule .unreadable => true | _ => false) then
    throw (.unreadable declaration.path "errorCode")
  if let some declaration := declarations.find? (fun d => blank d.name) then
    throw (.buildFailure declaration.path)
  let findings := declarations.flatMap notifications
  if !findings.isEmpty then throw (.notifications findings)

end ExecutableDeclaration
end A12Kernel
