import ExactCountNormalize
import SevenBound
import SixThird
import SixFirst
import SixSecond
import GradedSixFour

namespace CoverForty.CoreExtend
open Incidence

/-- The six-type catalogue and four physical exclusion proofs bound the number
of distinct doubled rank-four types in every full fifteen-block covering. -/
theorem full_doubled_types_le_five {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) : (ElevenCore.doubledTypes B).card ≤ 5 := by
  have bound := doubled_types_le_six (fun i => (full i).le) cov
  by_contra! bigger
  have count : (ElevenCore.doubledTypes B).card = 6 := by omega
  obtain ⟨R,mem,τ,slots,align⟩ := full_exact_count_normalizes six_complete full cov count
  have hfull (i : Block) : ((relabel B τ) i).card = 12 := full (τ.symm i)
  have hcov := relabel_cov cov τ
  have exactSix := (relabel_doubled_card B τ).trans count
  simp only [sixRepresentatives,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact SixFirst.exclude hfull hcov slots align exactSix
  · exact SixSecond.exclude hfull hcov slots align exactSix
  · exact SixThird.exclude hfull hcov slots align exactSix
  · exact GradedSix.CaseFour.exclude_core_four (fun i => (hfull i).le) hcov slots align exactSix

#print axioms full_doubled_types_le_five
end CoverForty.CoreExtend
