import SixBound
import FiveSurvivors
import FiveThird
import FiveFourth

namespace CoverForty.CoreExtend
open Incidence

/-- None of the four possible five-type configurations extends to a full cover. -/
theorem full_doubled_types_le_four {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) : (ElevenCore.doubledTypes B).card ≤ 4 := by
  have upper := full_doubled_types_le_five full cov
  by_contra! bigger
  have count : (ElevenCore.doubledTypes B).card = 5 := by omega
  obtain ⟨R,mem,τ,slots,align⟩ := exact_five_survivors full cov count
  have hfull (i : Block) : ((relabel B τ) i).card = 12 := full (τ.symm i)
  have hcov := relabel_cov cov τ
  have exactFive := (relabel_doubled_card B τ).trans count
  simp only [survivingFive,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact FiveThird.exclude hfull hcov slots align exactFive
  · exact FiveFourth.exclude hfull hcov slots align exactFive

#print axioms full_doubled_types_le_four
end CoverForty.CoreExtend
