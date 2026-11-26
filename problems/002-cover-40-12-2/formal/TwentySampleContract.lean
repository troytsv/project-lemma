import TwentySampleOrbit
import TwentyColumnLoads
import PublicationSpec

namespace CoverForty.TwentySample

theorem sample_contract : PublicationSpec.twentyLowSelection := unrestricted_sample

theorem forbidden_contract : PublicationSpec.firstFourForbidden := by
  intro M sample m hm
  have eq : [46,58,106,172,178,180,202,204,210,387,424,464,649,674,708,1162,
      1172,1185,338,588,1076] = badExtras ++ [338,588,1076] := by decide +kernel
  rw [eq,List.mem_append] at hm
  exact hm.elim (excluded_extra sample m) (Cube338.three_excluded sample m)

#print axioms sample_contract
#print axioms forbidden_contract
end CoverForty.TwentySample
