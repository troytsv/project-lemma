module

public import Lemma039.LatinSCExpand
public import Lemma039.LatinSCShift

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinStrict

variable {p : ℕ} [Fact p.Prime]

theorem in_cover {x u : ℝ} {A : Finset ℝ} {s : ZMod p} :
    s ∈ cover p x A u ↔ ∃ a ∈ A, |score x s - a| ≤ u := by simp [cover]

theorem strip_mem {x u : ℝ} {s : ZMod p} :
    s ∈ cover p x {0} u ↔ score x s ≤ u := by
  have h : 0 ≤ score x s := (folded_bounds _).1
  simp [in_cover, abs_of_nonneg h]

theorem cover_card (p : ℕ) [Fact p.Prime] (x : ℝ) (A : Finset ℝ) {u : ℝ}
    (h : 0 ≤ u) : ((cover p x A u).card:ℝ) ≤ A.card * (4*((p:ℝ)*u + 1)) := by
  let F (a : ℝ) (s : ZMod p) := if |score x s - a| ≤ u then (1:ℝ) else 0
  have hf (a : ℝ) (s : ZMod p) : 0 ≤ F a s := by unfold F; split <;> norm_num
  calc
    _ = ∑ _s ∈ cover p x A u, (1:ℝ) := by simp
    _ ≤ ∑ s ∈ cover p x A u, ∑ a ∈ A, F a s := by
      refine sum_le_sum fun s hs => ?_
      obtain ⟨a,ha,hsa⟩ := in_cover.mp hs
      refine le_trans (b := F a s) ?_ (single_le_sum (fun b _ => hf b s) ha)
      simp [F,hsa]
    _ ≤ ∑ s : ZMod p, ∑ a ∈ A, F a s :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun s _ _ => sum_nonneg fun a _ => hf a s)
    _ = ∑ a ∈ A, ∑ s : ZMod p, F a s := sum_comm
    _ ≤ ∑ _a ∈ A, 4*((p:ℝ)*u + 1) := sum_le_sum fun a _ => LatinDisc.strip_count x a h
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem band_card (p : ℕ) [Fact p.Prime] (x : ℝ) {u : ℝ} (h : 0 ≤ u) :
    ((cover p x {0} u).card:ℝ) ≤ 4*((p:ℝ)*u + 1) := by
  simpa using cover_card p x {0} h

end LatinStrict
end
