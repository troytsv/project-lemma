import SevenExamples

namespace Seven
open Finset Reflection019
set_option maxRecDepth 60000
set_option maxHeartbeats 0

/-- Another progression-free subset of the same interval. -/
theorem sameDiameter : Profile [0,1,3,4,9,11,12] 35 [29,29,30,29,30,28,27] 27 := by
  unfold Profile ProgressionFree Best
  decide +kernel

/-- Neither endpoint achieves the bound of 28 at input score 35. -/
theorem endpointFailure : Profile [0,3,4,10,12,13,18] 35 [30,27,29,30,29,27,30] 27 := by
  unfold Profile ProgressionFree Best
  decide +kernel

end Seven
