module

public import A12Kernel.Reference.Dm.FieldTypeDeclarationRead
public meta import A12Kernel.Reference.Dm.FieldTypeDeclarationRead

@[expose] public section

/-! # A declared locale reads its own hint list when it holds a value, otherwise its language's

The [capture](../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/MANIFEST.sha256) holds 166 models a12-dmkits authored, each with a fixed root `Office` and
a String field `Tag` (two fields in `case-164`), checked again on this project's measurement route by
`dmtool model check` on kernel 31.3.1, which agreed with a12-dmkits' own run on every model. A declared locale
reads its nonempty entry at its parsed identity, otherwise the entry of its language alone, never a sibling
region nor an intermediate country key; only a selected nonempty list meets `noValueValidation`, and each
offending value draws its class once per field however many selected lists hold it. Lean's field-type
declaration codes agree with the model check on every model. -/

namespace A12Kernel.Dm.HintSelectionLocks

open Lean

private def models : List (String × String) := [
  ("case-000", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-000.json"),
  ("case-001", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-001.json"),
  ("case-002", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-002.json"),
  ("case-003", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-003.json"),
  ("case-004", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-004.json"),
  ("case-005", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-005.json"),
  ("case-006", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-006.json"),
  ("case-007", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-007.json"),
  ("case-008", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-008.json"),
  ("case-009", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-009.json"),
  ("case-010", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-010.json"),
  ("case-011", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-011.json"),
  ("case-012", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-012.json"),
  ("case-013", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-013.json"),
  ("case-014", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-014.json"),
  ("case-015", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-015.json"),
  ("case-016", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-016.json"),
  ("case-017", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-017.json"),
  ("case-018", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-018.json"),
  ("case-019", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-019.json"),
  ("case-020", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-020.json"),
  ("case-021", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-021.json"),
  ("case-022", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-022.json"),
  ("case-023", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-023.json"),
  ("case-024", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-024.json"),
  ("case-025", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-025.json"),
  ("case-026", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-026.json"),
  ("case-027", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-027.json"),
  ("case-028", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-028.json"),
  ("case-029", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-029.json"),
  ("case-030", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-030.json"),
  ("case-031", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-031.json"),
  ("case-032", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-032.json"),
  ("case-033", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-033.json"),
  ("case-034", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-034.json"),
  ("case-035", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-035.json"),
  ("case-036", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-036.json"),
  ("case-037", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-037.json"),
  ("case-038", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-038.json"),
  ("case-039", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-039.json"),
  ("case-040", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-040.json"),
  ("case-041", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-041.json"),
  ("case-042", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-042.json"),
  ("case-043", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-043.json"),
  ("case-044", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-044.json"),
  ("case-045", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-045.json"),
  ("case-046", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-046.json"),
  ("case-047", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-047.json"),
  ("case-048", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-048.json"),
  ("case-049", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-049.json"),
  ("case-050", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-050.json"),
  ("case-051", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-051.json"),
  ("case-052", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-052.json"),
  ("case-053", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-053.json"),
  ("case-054", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-054.json"),
  ("case-055", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-055.json"),
  ("case-056", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-056.json"),
  ("case-057", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-057.json"),
  ("case-058", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-058.json"),
  ("case-059", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-059.json"),
  ("case-060", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-060.json"),
  ("case-061", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-061.json"),
  ("case-062", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-062.json"),
  ("case-063", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-063.json"),
  ("case-064", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-064.json"),
  ("case-065", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-065.json"),
  ("case-066", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-066.json"),
  ("case-067", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-067.json"),
  ("case-068", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-068.json"),
  ("case-069", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-069.json"),
  ("case-070", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-070.json"),
  ("case-071", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-071.json"),
  ("case-072", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-072.json"),
  ("case-073", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-073.json"),
  ("case-074", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-074.json"),
  ("case-075", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-075.json"),
  ("case-076", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-076.json"),
  ("case-077", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-077.json"),
  ("case-078", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-078.json"),
  ("case-079", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-079.json"),
  ("case-080", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-080.json"),
  ("case-081", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-081.json"),
  ("case-082", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-082.json"),
  ("case-083", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-083.json"),
  ("case-084", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-084.json"),
  ("case-085", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-085.json"),
  ("case-086", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-086.json"),
  ("case-087", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-087.json"),
  ("case-088", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-088.json"),
  ("case-089", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-089.json"),
  ("case-090", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-090.json"),
  ("case-091", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-091.json"),
  ("case-092", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-092.json"),
  ("case-093", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-093.json"),
  ("case-094", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-094.json"),
  ("case-095", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-095.json"),
  ("case-096", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-096.json"),
  ("case-097", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-097.json"),
  ("case-098", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-098.json"),
  ("case-099", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-099.json"),
  ("case-100", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-100.json"),
  ("case-101", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-101.json"),
  ("case-102", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-102.json"),
  ("case-103", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-103.json"),
  ("case-104", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-104.json"),
  ("case-105", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-105.json"),
  ("case-106", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-106.json"),
  ("case-107", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-107.json"),
  ("case-108", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-108.json"),
  ("case-109", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-109.json"),
  ("case-110", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-110.json"),
  ("case-111", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-111.json"),
  ("case-112", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-112.json"),
  ("case-113", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-113.json"),
  ("case-114", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-114.json"),
  ("case-115", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-115.json"),
  ("case-116", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-116.json"),
  ("case-117", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-117.json"),
  ("case-118", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-118.json"),
  ("case-119", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-119.json"),
  ("case-120", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-120.json"),
  ("case-121", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-121.json"),
  ("case-122", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-122.json"),
  ("case-123", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-123.json"),
  ("case-124", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-124.json"),
  ("case-125", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-125.json"),
  ("case-126", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-126.json"),
  ("case-127", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-127.json"),
  ("case-128", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-128.json"),
  ("case-129", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-129.json"),
  ("case-130", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-130.json"),
  ("case-131", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-131.json"),
  ("case-132", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-132.json"),
  ("case-133", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-133.json"),
  ("case-134", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-134.json"),
  ("case-135", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-135.json"),
  ("case-136", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-136.json"),
  ("case-137", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-137.json"),
  ("case-138", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-138.json"),
  ("case-139", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-139.json"),
  ("case-140", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-140.json"),
  ("case-141", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-141.json"),
  ("case-142", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-142.json"),
  ("case-143", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-143.json"),
  ("case-144", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-144.json"),
  ("case-145", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-145.json"),
  ("case-146", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-146.json"),
  ("case-147", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-147.json"),
  ("case-148", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-148.json"),
  ("case-149", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-149.json"),
  ("case-150", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-150.json"),
  ("case-151", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-151.json"),
  ("case-152", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-152.json"),
  ("case-153", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-153.json"),
  ("case-154", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-154.json"),
  ("case-155", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-155.json"),
  ("case-156", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-156.json"),
  ("case-157", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-157.json"),
  ("case-158", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-158.json"),
  ("case-159", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-159.json"),
  ("case-160", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-160.json"),
  ("case-161", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-161.json"),
  ("case-162", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-162.json"),
  ("case-163", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-163.json"),
  ("case-164", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-164.json"),
  ("case-165", include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/case-165.json")]

private def modelCheck : String := include_str "../../../evidence/kernel-31.3.1/captures/hint-selection-2026-12-18/model-check.json"

/-- The [follow-up capture](../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/MANIFEST.sha256)'s 55 models: empty entries sharing a locale key with
another entry, filled or empty, and supplementary characters in a list a fallback selects. A codeless
Kernel sentence is named by its class label, its text matched on this route and not retained. -/
private def emptyModels : List (String × String) := [
  ("case-000", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-000.json"),
  ("case-001", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-001.json"),
  ("case-002", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-002.json"),
  ("case-003", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-003.json"),
  ("case-004", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-004.json"),
  ("case-005", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-005.json"),
  ("case-006", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-006.json"),
  ("case-007", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-007.json"),
  ("case-008", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-008.json"),
  ("case-009", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-009.json"),
  ("case-010", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-010.json"),
  ("case-011", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-011.json"),
  ("case-012", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-012.json"),
  ("case-013", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-013.json"),
  ("case-014", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-014.json"),
  ("case-015", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-015.json"),
  ("case-016", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-016.json"),
  ("case-017", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-017.json"),
  ("case-018", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-018.json"),
  ("case-019", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-019.json"),
  ("case-020", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-020.json"),
  ("case-021", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-021.json"),
  ("case-022", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-022.json"),
  ("case-023", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-023.json"),
  ("case-024", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-024.json"),
  ("case-025", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-025.json"),
  ("case-026", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-026.json"),
  ("case-027", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-027.json"),
  ("case-028", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-028.json"),
  ("case-029", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-029.json"),
  ("case-030", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-030.json"),
  ("case-031", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-031.json"),
  ("case-032", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-032.json"),
  ("case-033", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-033.json"),
  ("case-034", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-034.json"),
  ("case-035", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-035.json"),
  ("case-036", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-036.json"),
  ("case-037", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-037.json"),
  ("case-038", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-038.json"),
  ("case-039", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-039.json"),
  ("case-040", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-040.json"),
  ("case-041", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-041.json"),
  ("case-042", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-042.json"),
  ("case-043", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-043.json"),
  ("case-044", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-044.json"),
  ("case-045", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-045.json"),
  ("case-046", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-046.json"),
  ("case-047", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-047.json"),
  ("case-048", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-048.json"),
  ("case-049", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-049.json"),
  ("case-050", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-050.json"),
  ("case-051", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-051.json"),
  ("case-052", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-052.json"),
  ("case-053", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-053.json"),
  ("case-054", include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/case-054.json")]

private def emptyModelCheck : String := include_str "../../../evidence/kernel-31.3.1/captures/hint-empty-2026-12-18/model-check.json"

/-- A model check record's labels per model, sorted. -/
private def kernelCodes (record : String) : Option (List (String × List String)) := do
  let checks ← ((Json.parse record).toOption >>= (·.getObjValAs? (Array Json) "checks" |>.toOption))
  checks.toList.mapM fun check => do
    let model ← (check.getObjValAs? String "model").toOption
    let codes ← (check.getObjValAs? (Array String) "codes").toOption
    pure ((model.dropEnd 5).toString, codes.toList.mergeSort)

/-- Lean's field-type declaration labels per model, sorted; a model Lean cannot read keeps its error. -/
private def leanCodes (models : List (String × String)) : List (String × List String) :=
  models.map fun (name, text) => (name, match Json.parse text with
    | .ok json => match fieldTypeDeclarationNotifications json fun _ => .compiled fun _ => true with
      | .ok notifications => (notifications.map Prod.fst).mergeSort
      | .error error => [error]
    | .error error => [error])

/-- The models of a capture whose Lean labels differ from the model check's, with the count checked. -/
private def disagreeing (models : List (String × String)) (record : String) : Option (Nat × List String) := do
  let kernel ← kernelCodes record
  let lean := leanCodes models
  pure (kernel.length, (kernel.filter (!lean.contains ·)).map (·.1))

/-- Every model of the selection capture has the model check's codes. -/
example : disagreeing models modelCheck = some (166, []) := by native_decide

/-- Every model of the follow-up capture has the model check's labels: an empty entry is set aside before
a repeated locale is sought and before a list is selected. -/
example : disagreeing emptyModels emptyModelCheck = some (55, []) := by native_decide

end A12Kernel.Dm.HintSelectionLocks
