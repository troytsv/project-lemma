import AllDirs
import Scale

namespace ChartSound
open Finset ChartDirs

private theorem agree (r : W) : ChartProof.proj r = project r := by
  funext a
  by_cases h : r.2.1 = 0
  · simp [ChartProof.proj, project, h, PrimeChart.projectY, PrimeChart.sub, PrimeChart.scale, mul_comm]
  · simp [ChartProof.proj, project, h, PrimeChart.projectX, PrimeChart.sub, PrimeChart.scale, mul_comm]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem bad_link : badList.toFinset = ChartPhys.forbidden := by decide +kernel

theorem ends (hout : outList.toFinset = ChartPhys.forms) {r : W} (hr : r ∈ dirs) :
    ChartScale.End r := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
  have good := List.all_eq_true.mp all_checked e he
  unfold ChartScale.End
  rw [agree]
  by_cases hw : e % 128 = 0
  · have hsize : 21 < (outList.map (project (dir e))).dedup.length := by
      simpa only [check,hw,↓reduceIte,decide_eq_true_eq] using good
    have heq : (outList.map (project (dir e))).toFinset = ChartPhys.forms.image (project (dir e)) := by
      rw [← hout]
      ext z
      simp only [List.mem_toFinset, List.mem_map, mem_image]
    exact Or.inr (Or.inr (by rwa [← List.card_toFinset, heq] at hsize))
  · have hc : e%128-1 < badList.length ∧ project (dir e) badList[e%128-1]! = (0,0,0) := by
      simpa only [check, hw, ↓reduceIte, decide_eq_true_eq] using good
    refine Or.inr (Or.inl ⟨_, ?_, hc.2⟩)
    rw [← bad_link, List.mem_toFinset, getElem!_pos badList (e%128-1) hc.1]
    exact List.getElem_mem hc.1

end ChartSound
