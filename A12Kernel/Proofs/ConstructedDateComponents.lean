module

public import A12Kernel.Elaboration.ConstructedDateComponents
import all A12Kernel.Elaboration.ConstructedDateComponents

@[expose] public section

/-! # Checked direct constructed-Date laws -/

namespace A12Kernel

/-- The checked boundary cannot silently select another model-zone account. -/
theorem checkedConstructedDateComponents_profile
    (checked : CheckedConstructedDateComponents model) :
    ModelZone.ConcreteProfile.ofId? model.timeZoneId =
      some checked.profile :=
  checked.profileSelected

end A12Kernel
