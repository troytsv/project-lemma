import ExactCountNormalize
import EightBound
import GradedSevenOne
import GradedSevenThree
import GradedSevenFour

namespace CoverForty.CoreExtend
open Incidence

/-- No covering, including a family of undersized or repeated blocks, can have
seven distinct doubled rank-four types. -/
theorem doubled_types_le_six {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) : (ElevenCore.doubledTypes B).card ≤ 6 := by
  have upper := doubled_types_le_seven cap cov
  by_contra! h
  have seven : (ElevenCore.doubledTypes B).card = 7 := by omega
  obtain ⟨R,mem,D,hcap,hcov,n,slots,align⟩ := exact_count_normalizes seven_complete cap cov seven
  simp only [sevenRepresentatives,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl
  · exact GradedSeven.CaseOne.exclude_core_one hcap hcov slots align n
  · exact GradedSeven.exclude_core_two hcap hcov slots align n
  · exact GradedSeven.CaseThree.exclude_core_three hcap hcov slots align n
  · exact GradedSeven.CaseFour.exclude_core_four hcap hcov slots align n
  · exact GradedSeven.exclude_core_five hcap hcov slots align

#print axioms doubled_types_le_six
end CoverForty.CoreExtend
