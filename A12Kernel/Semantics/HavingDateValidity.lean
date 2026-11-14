module

public import A12Kernel.Semantics.CorrelationContext
public import A12Kernel.Semantics.ConstructedDateInputs

@[expose] public section

namespace A12Kernel

/-- Map a Date construction's host fault at the correlated-read boundary: a component's failed
conversion and a label past the millisecond `Date` are runtime failures (spec/05 §3). -/
def ResolvingCorrelationContext.constructedDateFault (context : ResolvingCorrelationContext Error) :
    ConstructedDateComponentFault → Error
  | .stringNotConvertible _ _ | .dateOutOfRange _ => context.temporalValueFailure
  | .dateYearStoredMissing field => context.storedTextUnavailable field
  | .todayWorldRequired | .nowWorldRequired => context.worldUnavailable
  | _ => context.unsupportedDateCalendar

/-- A direct Date component retains its own capture origin and maps host failures at the
correlated-read boundary (spec/05 §3 and spec/07 §3). -/
def readHavingDateComponent (origin : HavingOrigin) (source : ResolvedConstructedDateSource)
    (phase : Phase) (context : ResolvingCorrelationContext Error) (frame : CorrelationFrame) :
    Except Error CheckedConstructedDateComponent :=
  source.readWith phase (context.read (frame.envAt origin))
    (context.storedText (frame.envAt origin)) context.world (·.mapError context.constructedDateFault)

end A12Kernel
