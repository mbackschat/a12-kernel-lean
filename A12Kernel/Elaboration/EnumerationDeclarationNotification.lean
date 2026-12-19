module

public import A12Kernel.Elaboration.DeclarationAdmission
public import A12Kernel.FieldBuckets
public import A12Kernel.Elaboration.Enumeration
public import A12Kernel.Semantics.CheckedEnumeration
public import A12Kernel.Elaboration.JavaHashMapOrder
public import A12Kernel.Elaboration.StaticDiagnostic
public import A12Kernel.Semantics.LegalCharset

@[expose] public section

/-! # A12Kernel.Elaboration.EnumerationDeclarationNotification — notifications an ordinary Enumeration declaration raises

The Kernel checks an ordinary Enumeration declaration by collecting notifications, not by stopping at the first refusal, so the multiplicity of each class is observable. `EnumerationDeclaration.validate` answers with its first refusal; this module is the collection the Kernel reports, measured against kernel 30.8.1 over a retained capture (`evidence/kernel-30.8.1/captures/enumeration-declaration-findings-2026-10-13/`).

`EnumerationDeclaration.notifications` concatenates eight blocks in this order, then keeps only the first occurrence of each notification. A field interleaves the label and text classes of its own owner between them ([`FieldTypeDeclarationNotification`](FieldTypeDeclarationNotification.lean)), and reports block 8 only for its own field type:

1. A rejected character of a stored token, one notification per rejected UTF-16 code unit, in declaration order. Only a restricted model charset produces this block; the default charset admits any BMP text.
2. One codeless supplementary-plane notification for the whole field when a stored token or a display text holds a supplementary-plane scalar, whatever the charset.
3. One `MVK_NAME_MISSING` for the whole field when a category's name is empty or Java-blank, which kernel 31.1.1 states once at the field (peer `CheckerEmptyMemberAgreementTest` at `1124b523f`, KF367 and KF658). Such a category is paired with nothing, so it takes no part in the next two blocks nor in block 5. That a surplus or a duplicate is also withheld for it is the peer checker's reading, not a measured row: the measured row is its shortfall.
4. Category arity, paired with the value entries by position: every named category's shortfall notifications (a stored value whose position holds no token, past the end of the list or an empty, blank or `null` token), then every named category's surplus notifications (a filled token at a position no stored value holds, past the last entry or at an entry that declares no token, where a blank one is no token and is admitted; peer KF660, `CheckerCategoryTokenAgreementTest`). A value holding a supplementary scalar draws no shortfall notification, though its position still counts toward the arity. An entry that declares no token keeps its position, so the values after it still pair by position (kernel 31.1.1, a12-dmkits `CheckerReaderBindingAgreementTest` at 1124b523f, KF655), and it is named by no shortfall notification, there being no value to name; whether one at a position with no category token is judged is unmeasured.
5. One category-value duplicate per duplicated stored value and named category, value-major. The retained rows observe class codes only, so value-major versus category-major is a choice the evidence does not separate.
6. One internal-values duplicate per duplicated stored value.
7. One `MVK_INTERNAL_VALUES_MISSING` when entries exist and none declares a token. It follows the surplus half of block 4 (a12-dmkits `EnumCategoryWireShapeLawsTest` at 1124b523f) and precedes block 8 (a12-dmkits `p7ng` and this project's controls on kernel 31.3.1); it never meets blocks 5 and 6, which need a stored token.
8. One codeless repeated-value notification per duplicated stored value, and one more when two or more entries declare no token: the absent token repeats as a stored token does, while blocks 5 and 6 read trimmed tokens and never reach it (a12-dmkits `CheckerReaderBindingAgreementTest` at 1124b523f: two token-less entries draw this class and neither duplicate class).

Blocks 4 to 6 read values and tokens after Java's `trim`, so `BASIC` beside `BASIC ` is a duplicate and `HI` beside `HI ` one surplus notification, while block 8 compares them as written and the restricted scan of block 1 judges every written unit ([October 21 letter](../../docs/sources/inbound-handbacks.md#src-inbound-2026-10-21), §2.4). The supplementary carriers of block 2 include category tokens and the default value (§2.3). Blocks 5 and 6 skip a duplicated value holding a supplementary scalar; block 8 does not. Collapsing identical notifications is what makes a repeated unclassified value, a repeated surplus token or a repeated rejected character count once. Rows that mix surplus and shortfall categories in either order, including three-category alternations, place every shortfall before every surplus, which neither a category-by-category nor a reverse-category walk gives. The order of categories inside one half is not observable through class codes and stays a choice.

A declaration with no value entry at all yields no notifications because the Kernel never builds such a model; the validator's refusal stays the answer there. So does a declaration whose categories collide on one name, the empty name and an absent one reading as the one key `null`: the readers leave no model there, before any notification is drawn.

Not claimed: categories whose names hold supplementary scalars, defects of display facts other than the supplementary scalar, extensible-Enumeration hint lists, and table-backed Enumerations.
-/

namespace A12Kernel

/-- One notification an ordinary Enumeration declaration raises. Every class is an ERROR. The two without a Kernel code are distinguished by constructor, not by a placeholder code. -/
inductive EnumerationDeclarationNotification where
  /-- One rejected UTF-16 code unit of a stored token under a restricted model charset. -/
  | invalidCharacter (value : String) (unit : Nat)
  /-- A supplementary-plane scalar in a stored token or a display text; raised once per field. -/
  | supplementaryCharacter
  /-- Entries exist and none declares a token; raised once per field. -/
  | internalValuesMissing
  /-- A category named by nothing, the empty text or Java-blank text; raised once per field. -/
  | categoryNameMissing
  /-- A stored value the category assigns no token to. -/
  | missingCategoryValue (category value : String)
  /-- A category token no stored value corresponds to. -/
  | missingInternalValue (category token : String)
  /-- A duplicated stored value, once per category. -/
  | categoryValueDuplicate (value category : String)
  | internalValuesDuplicate (value : String)
  /-- A duplicated stored value, the codeless companion of the two duplicate classes. -/
  | repeatedValue (value : String)
  /-- The absent token repeating, as two or more entries declaring none: the codeless class of `repeatedValue`. -/
  | repeatedTokenless
  deriving Repr, DecidableEq

namespace EnumerationDeclarationNotification

/-- The Kernel code of the notification, absent for the two classes the Kernel raises without one. -/
def kernelCode? : EnumerationDeclarationNotification → Option String
  | .invalidCharacter _ _ => some KernelStaticDiagnostic.enumValueWithInvalidCharacter.kernelCode
  | .supplementaryCharacter => none
  | .internalValuesMissing => some "MVK_INTERNAL_VALUES_MISSING"
  | .categoryNameMissing => some "MVK_NAME_MISSING"
  | .missingCategoryValue _ _ => some "MVK_MISSING_CATEGORY_VALUE"
  | .missingInternalValue _ _ => some "MVK_MISSING_INTERNAL_VALUE"
  | .categoryValueDuplicate _ _ => some "MVK_CATEGORY_VALUE_DUPLICATE"
  | .internalValuesDuplicate _ => some "MVK_INTERNAL_VALUES_DUPLICATE"
  | .repeatedValue _ => none
  | .repeatedTokenless => none

end EnumerationDeclarationNotification

namespace EnumerationDeclaration

/-- Whether a stored token, a display text, a category token or the default value holds a
supplementary-plane scalar. Category names are outside the measured scope. -/
def containsSupplementaryScalar (declaration : EnumerationDeclaration) : Bool :=
  declaration.storedTokens.any hasSupplementaryScalar ||
    declaration.displayFacts.any (hasSupplementaryScalar ·.display) ||
    declaration.categories.any (·.tokens.any hasSupplementaryScalar) ||
    declaration.defaultStoredToken.any hasSupplementaryScalar

/-- The distinct values occurring more than once, in first-occurrence order. -/
def duplicated (tokens : List String) : List String :=
  tokens.eraseDups.filter fun token => 1 < tokens.count token

/-- `duplicated` with the tokens filed by hash once: `eraseDups` and a `count` per distinct token each
scanned every token, a declaration's tokens squared (P4 review, 2026-11-17). -/
def duplicatedFast (tokens : List String) : List String :=
  let slots := tokens.length + 1
  let table := slotted slots (fun token => (hash token).toNat) tokens
  (eraseDupsSlotted (fun token => (hash token).toNat) tokens).filter fun token =>
    1 < ((table.getD ((hash token).toNat % slots) []).filter (· == token)).length

@[csimp] theorem duplicated_eq_fast : @duplicated = @duplicatedFast := by
  funext tokens
  unfold duplicated duplicatedFast
  rw [eraseDupsSlotted_eq]
  apply List.filter_congr
  intro token _
  rw [slotted_filter _ _ _ (Nat.succ_pos _) (fun _ same => by rw [beq_iff_eq.mp same]),
    List.count_eq_length_filter]

/-- The distinct stored values occurring more than once as written. -/
def duplicatedStoredTokens (declaration : EnumerationDeclaration) : List String :=
  duplicated declaration.storedTokens

/-- The distinct stored values occurring more than once after Java's `trim`. -/
def duplicatedTrimmedTokens (declaration : EnumerationDeclaration) : List String :=
  duplicated (declaration.storedTokens.map javaTrim)

/-- Block 1 over the given tokens: a restricted scan reports every rejected unit of every token, duplicates
included. The declaration check scans the tokens as written, a nonempty Java-blank one included, which the
other blocks read as no token (a12-dmkits `071o` rows `build/space-none-restricted` and
`build/nbsp-none-restricted`, kernel 31.3.1). -/
def invalidCharacterNotificationsOf (charset : LegalCharset) (tokens : List String) :
    List EnumerationDeclarationNotification :=
  match charset with
  | .defaultBmp => []
  | .restricted ranges atoms =>
      tokens.flatMap fun value => (restrictedRejectedUnits ranges atoms value).map (.invalidCharacter value)

/-- Block 1 over the declaration's stored tokens. -/
def invalidCharacterNotifications (charset : LegalCharset) (declaration : EnumerationDeclaration) :
    List EnumerationDeclarationNotification :=
  invalidCharacterNotificationsOf charset declaration.storedTokens

/-- Block 2. -/
def supplementaryNotifications (declaration : EnumerationDeclaration) :
    List EnumerationDeclarationNotification :=
  if declaration.containsSupplementaryScalar then [.supplementaryCharacter] else []

/-- The positions of the entries that declare no token, the inverse of `valueEntries` over the tokens kept. -/
def tokenlessPositionsOf (entries : List (Option String)) : List Nat :=
  (entries.mapIdx fun index entry => (index, entry)).filterMap fun (index, entry) =>
    if entry.isNone then some index else none

/-- The value entries in declaration order, `none` for an entry that declares no token. The entries are the
stored tokens with a hole at each of `tokenlessPositions`. -/
def valueEntries (declaration : EnumerationDeclaration) : List (Option String) :=
  (List.range (declaration.storedTokens.length + declaration.tokenlessPositions.length)).map fun position =>
    if declaration.tokenlessPositions.contains position then none
    else declaration.storedTokens[position - (declaration.tokenlessPositions.filter (· < position)).length]?

/-- The values a rule's checks read through `projection` without validating the declaration: the entries' values,
`none` for one with no token, or the named category's, `none` at a position written as `null`; `none` for an
unknown category. Kernel 31.3.1 reads these on a declaration its consistency check reports too (a12-dmkits
`wd6i`). -/
def declaredValues? (declaration : EnumerationDeclaration) :
    EnumerationProjectionRef → Option (List (Option String))
  | .stored => some declaration.valueEntries
  | .category name => (declaration.categories.find? fun category : EnumerationCategoryDeclaration =>
      category.name == name).map EnumerationCategoryDeclaration.declaredValues

/-- `valueEntries` reading the stored tokens from an array: a list read at each position made reading a
declaration grow with its stored tokens squared (scaling guard `domain`, 2026-12-01). -/
def valueEntriesFast (declaration : EnumerationDeclaration) : List (Option String) :=
  let tokens := declaration.storedTokens.toArray
  (List.range (declaration.storedTokens.length + declaration.tokenlessPositions.length)).map fun position =>
    if declaration.tokenlessPositions.contains position then none
    else tokens[position - (declaration.tokenlessPositions.filter (· < position)).length]?

@[csimp] theorem valueEntries_eq_fast : @valueEntries = @valueEntriesFast := by
  funext declaration
  simp [valueEntries, valueEntriesFast]

/-- The categories that pair with the stored values: those with a name. -/
def namedCategories (declaration : EnumerationDeclaration) : List EnumerationCategoryDeclaration :=
  declaration.categories.filter fun category => !ExecutableDeclaration.blank category.name

/-- Block 3. -/
def categoryNameNotifications (declaration : EnumerationDeclaration) :
    List EnumerationDeclarationNotification :=
  if declaration.categories.any fun category => ExecutableDeclaration.blank category.name then
    [.categoryNameMissing]
  else []

/-- Block 4, shortfall half: each named category lacks a token for the stored value at a position its list
leaves empty, blank or `null` or does not reach, except values holding a supplementary scalar. -/
def shortfallNotifications (declaration : EnumerationDeclaration) :
    List EnumerationDeclarationNotification :=
  declaration.namedCategories.flatMap fun category =>
    ((declaration.valueEntries.mapIdx fun index entry => (entry, category.tokens[index]?)).filterMap
      fun (entry, token) => entry.bind fun value =>
        if token.all ExecutableDeclaration.blank && !hasSupplementaryScalar value then
          some (.missingCategoryValue category.name (javaTrim value))
        else none)

/-- Block 4, surplus half: each filled category token at a position no stored value holds, past the last entry
or at an entry that declares no token. -/
def surplusNotifications (declaration : EnumerationDeclaration) :
    List EnumerationDeclarationNotification :=
  declaration.namedCategories.flatMap fun category =>
    ((category.tokens.mapIdx fun index token => ((declaration.valueEntries[index]?).bind id, token)).filterMap
      fun (entry, token) =>
        if entry.isNone && !ExecutableDeclaration.blank token then
          some (.missingInternalValue category.name (javaTrim token))
        else none)

/-- `shortfallNotifications` with the value entries read once and each category's tokens from an array, which a
list read at each position made grow with the stored tokens squared. -/
def shortfallNotificationsFast (declaration : EnumerationDeclaration) :
    List EnumerationDeclarationNotification :=
  let entries := declaration.valueEntries
  declaration.namedCategories.flatMap fun category =>
    let tokens := category.tokens.toArray
    ((entries.mapIdx fun index entry => (entry, tokens[index]?)).filterMap
      fun (entry, token) => entry.bind fun value =>
        if token.all ExecutableDeclaration.blank && !hasSupplementaryScalar value then
          some (.missingCategoryValue category.name (javaTrim value))
        else none)

@[csimp] theorem shortfallNotifications_eq_fast : @shortfallNotifications = @shortfallNotificationsFast := by
  funext declaration
  simp [shortfallNotifications, shortfallNotificationsFast]

/-- `surplusNotifications` with the value entries read from an array, for the same reason. -/
def surplusNotificationsFast (declaration : EnumerationDeclaration) :
    List EnumerationDeclarationNotification :=
  let entries := declaration.valueEntries.toArray
  declaration.namedCategories.flatMap fun category =>
    ((category.tokens.mapIdx fun index token => ((entries[index]?).bind id, token)).filterMap
      fun (entry, token) =>
        if entry.isNone && !ExecutableDeclaration.blank token then
          some (.missingInternalValue category.name (javaTrim token))
        else none)

@[csimp] theorem surplusNotifications_eq_fast : @surplusNotifications = @surplusNotificationsFast := by
  funext declaration
  simp [surplusNotifications, surplusNotificationsFast]

/-- Block 5, value-major. -/
def categoryDuplicateNotifications (declaration : EnumerationDeclaration) :
    List EnumerationDeclarationNotification :=
  (declaration.duplicatedTrimmedTokens.filter fun value => !hasSupplementaryScalar value).flatMap
    fun value => declaration.namedCategories.map fun category =>
      .categoryValueDuplicate value category.name

/-- Block 6. -/
def internalDuplicateNotifications (declaration : EnumerationDeclaration) :
    List EnumerationDeclarationNotification :=
  (declaration.duplicatedTrimmedTokens.filter fun value => !hasSupplementaryScalar value).map
    .internalValuesDuplicate

/-- One repeated-value notification per entry repeating an earlier one, `none` the absent token, in the iteration
order of the map the Kernel fills with one call per occurrence after the first, as written (a12-dmkits
`CheckerBasicSentenceOrderAgreementTest` at `c7afca597`: four Enumeration rows, a shared bucket and a resize on a third
occurrence among them). Where the absent token falls among the stored values is the map's, unmeasured. -/
def repeatedEntryNotifications (entries : List (Option String)) : List EnumerationDeclarationNotification :=
  -- Collecting the later occurrences compares each entry with all before it; the hashed duplicate test skips
  -- that scan for a declaration without repeats, which is what the scaling guard's `domain` model grows
  -- (2026-12-19: 3.7x per doubling once the model reader called this on every field).
  if (duplicated (entries.filterMap id)).isEmpty && entries.count none < 2 then [] else
  let later := (entries.zipIdx.filter fun (entry, index) => (entries.take index).contains entry).map (·.1)
  (JavaHashMap.iterationOrder later).map fun
    | some value => .repeatedValue value
    | none => .repeatedTokenless

/-- Block 8 over the stored tokens and their holes. -/
def repeatedValueNotifications (declaration : EnumerationDeclaration) :
    List EnumerationDeclarationNotification :=
  -- The map receives no call when no value repeats; the guard states that through the two repeat counts the
  -- valid-declaration law already holds.
  if declaration.duplicatedStoredTokens.isEmpty && declaration.tokenlessPositions.length < 2 then [] else
  repeatedEntryNotifications declaration.valueEntries

/-- Block 7. -/
def valuesMissingNotifications (declaration : EnumerationDeclaration) :
    List EnumerationDeclarationNotification :=
  if declaration.storedTokens.isEmpty && !declaration.tokenlessPositions.isEmpty then [.internalValuesMissing]
  else []

/-- The ordered notifications the Kernel raises for the declaration under the model's charset. The module documentation states the block order and the collapse of identical notifications. -/
def notifications (charset : LegalCharset) (declaration : EnumerationDeclaration) :
    List EnumerationDeclarationNotification :=
  if declaration.valueEntries.isEmpty then []
  else
    (declaration.invalidCharacterNotifications charset ++
      declaration.supplementaryNotifications ++
      declaration.categoryNameNotifications ++
      declaration.shortfallNotifications ++
      declaration.surplusNotifications ++
      declaration.categoryDuplicateNotifications ++
      declaration.internalDuplicateNotifications ++
      declaration.valuesMissingNotifications ++
      declaration.repeatedValueNotifications).eraseDups

end EnumerationDeclaration

/-- Whether two categories share a name as the Kernel keys them: the empty name and an absent one are the one
key `null`, so two categories that each carry neither collide, while two blank names that differ as text do
not. The Kernel builds no model from such a declaration. -/
def categoryNamesCollide (categories : List EnumerationCategoryDeclaration) : Bool :=
  let names := categories.map (·.name)
  names.eraseDups.length < names.length

end A12Kernel
