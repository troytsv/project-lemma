module

public import Lemma039.Selection
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Choose

@[expose] public section

open Filter LatinRectangle
open scoped Topology
noncomputable section
namespace LatinSelect

/-- Diagonal choice is made after the fixed-modulus estimate has been
    applied. Each term is an actual rectangle at its own dimensions. -/
theorem diagonal (h : Estimate14) :
    ∃ (n k : ℕ → ℕ) (L : ∀ i, Rectangle (k i) (n i)),
      Tendsto n atTop atTop ∧ Tendsto k atTop atTop ∧
      (∀ i, 2 ≤ k i ∧ k i < n i ∧ (k i:ℝ)/n i < cutoff) ∧
      Tendsto (fun i => (k i:ℝ)/n i) atTop (𝓝 cutoff) ∧
      Tendsto (fun i => score (L i)) atTop (𝓝 0) := by
  let δ := fun i : ℕ => 1 / ((i:ℝ)+1)
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose n k hnk using fun i : ℕ => endpoint h (δ i) (by unfold δ; positivity) i
  choose L hL using fun i => (hnk i).2.2.2.2.2
  refine ⟨n,k,L,?_,?_,?_,?_,?_⟩
  · exact tendsto_atTop_mono (fun i => (hnk i).1.trans (hnk i).2.2.1.le) tendsto_id
  · exact tendsto_atTop_mono (fun i => (hnk i).1) tendsto_id
  · exact fun i => ⟨(hnk i).2.1,(hnk i).2.2.1,(hnk i).2.2.2.2.1⟩
  · have hlo : Tendsto (fun i => cutoff - δ i) atTop (𝓝 cutoff) := by
      simpa using (tendsto_const_nhds (x := cutoff)).sub hd
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
      (fun i => (hnk i).2.2.2.1.le) (fun i => (hnk i).2.2.2.2.1.le)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
      (fun i => score_nonneg (L i)) (fun i => (hL i).le)

end LatinSelect
end
