import NineBound
import BranchPriceEight
import EightAffine

namespace CoverForty.CoreExtend
open Finset Incidence

/-- No covering contains eight distinct doubled rank-four patterns. -/
theorem doubled_types_le_seven {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) : (ElevenCore.doubledTypes B).card ≤ 7 := by
  apply Nat.le_of_lt_succ
  apply bound_of_catalogue eight_complete _ cap cov
  intro R mem B hcap hcov slots align
  simp only [eightRepresentatives,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · apply PriceCertificate.exclude_eight1 hcap hcov slots
    exact fun j c => (align j c).trans ((by decide +kernel : ∀ k : Fin 8,
      decode ![15,113,897,1172,1314,2242,4626,7169] k = (PriceCertificate.eight1Lines k).toFinset) j)
  · apply BranchPrice.exclude_eight2 hcap hcov slots
    exact fun j c => (align j c).trans ((by decide +kernel : ∀ k : Fin 8,
      decode ![15,113,897,1188,1554,2324,4386,7169] k = BranchPrice.eight2Core k) j)
  · exact EightAffine.exclude hcap hcov slots align

#print axioms doubled_types_le_seven
end CoverForty.CoreExtend
