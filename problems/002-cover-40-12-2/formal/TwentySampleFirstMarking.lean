import TwentySampleFiveRoots
import TwentySample1920
import TwentySampleExclude6273
import TwentySampleExclude2092
import TwentySampleExclude2352
import TwentySampleThreeClean

namespace CoverForty.TwentySample
open SmallCore BranchPrice

theorem no_first_marking : PublicationSpec.firstMarkedSampleImpossible := by
  intro M model
  exact firstFour_impossible_of_three_roots exclude_6273 exclude_2092 exclude_2352 model

theorem fifteen_layout_samples : PublicationSpec.fifteenSampleLayouts := by
  intro cover
  obtain ⟨d,ds,R,mem,M,model⟩ := unrestricted_sample cover
  refine ⟨d,ds,R,?_,M,model⟩
  by_cases four : d = 4
  · subst d
    change R ∈ PublicationSpec.fourMarkedLayouts.drop 3
    have cons : layouts 4 = firstFour :: PublicationSpec.fourMarkedLayouts.drop 3 := rfl
    rw [cons,List.mem_cons] at mem
    apply mem.resolve_left
    rintro rfl
    exact no_first_marking M model
  · simpa [layouts,four] using mem

#print axioms no_first_marking
#print axioms fifteen_layout_samples
end CoverForty.TwentySample
