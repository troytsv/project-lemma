import TraceShape
import TraceCounts

/- Keep the numerical application separate from the two characterizations.
   The constructions call the sufficient directions without Repeated. -/
namespace ShortTrace
set_option autoImplicit false

theorem firstMaximum : FirstMaximum :=
  Counts.firstMaximum firstShape firstSuff

theorem secondMaximum : SecondMaximum :=
  Counts.secondMaximum secondShape secondSuff

theorem noConstantMaximum : NoConstantMaximum :=
  Counts.noConstantMaximum secondShape secondSuff

end ShortTrace
