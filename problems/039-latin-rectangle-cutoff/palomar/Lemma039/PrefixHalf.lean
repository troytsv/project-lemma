module

public import Lemma039.RealCuts

@[expose] public section

open Finset
namespace LatinFloor
noncomputable section

theorem sum_over_positions {n : ℕ} (f : ℕ → ℝ) (p : Equiv.Perm (Fin n)) :
    (∑ i, f (p i).val) = ∑ j ∈ range n, f j := by
  apply sum_bij (fun i _ => (p i).val)
  · exact fun i _ => mem_range.mpr (p i).isLt
  · exact fun _ _ _ _ h => p.injective (Fin.ext h)
  · intro j hj
    refine ⟨p.symm ⟨j, mem_range.mp hj⟩, mem_univ _, ?_⟩
    simp
  · exact fun _ _ => rfl

theorem prefix_reindex {n : ℕ} (f : ℕ → ℝ) (p : Equiv.Perm (Fin n))
    (j : ℕ) (hj : j ≤ n) :
    (∑ i, if (p i).val < j then f (p i).val else 0) = ∑ i ∈ range j, f i := by
  have h : (range n).filter (fun i => i < j) = range j := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [sum_over_positions (fun i => if i < j then f i else 0) p, ← sum_filter, h]

/-- The successive differences of the row prefixes are the weights in row order.
Both endpoint prefixes vanish, so the shifted and unshifted square sums agree. -/
theorem prefix_half {n : ℕ} (x : Fin n → ℝ) (p : Equiv.Perm (Fin n))
    (hz : ∑ i, x i = 0) : (∑ i, (x i)^2) / 2 ≤ energy x p := by
  let S (j : ℕ) := ∑ i, if (p i).val < j then x i else 0
  have s0 : S 0 = 0 := by simp [S]
  have sn : S n = 0 := by
    unfold S
    refine Eq.trans ?_ hz
    apply sum_congr rfl
    intro i _
    exact ite_eq_left (p i).isLt
  have jump (i : Fin n) : S ((p i).val + 1) - S (p i).val = x i := by
    unfold S
    rw [← sum_sub_distrib, sum_eq_single i]
    · simp
    · intro j _ hji
      have v : (p j).val ≠ (p i).val := fun h => hji (p.injective (Fin.ext h))
      have h : (p j).val < (p i).val + 1 ↔ (p j).val < (p i).val := by omega
      simp only [h, sub_self]
    · simp
  have step (i : Fin n) :
      (x i)^2 ≤ 2 * (S ((p i).val + 1)^2 + S (p i).val^2) := by
    rw [← jump i]
    nlinarith only [sq_nonneg (S ((p i).val + 1) + S (p i).val)]
  have shift : (∑ j ∈ range n, S (j + 1)^2) = ∑ j ∈ range n, S j^2 := by
    have h := sum_range_succ' (fun j => S j^2) n
    rw [sum_range_succ] at h
    simpa [s0, sn] using h.symm
  have bound := sum_le_sum (s := univ) (fun i _ => step i)
  rw [← mul_sum, sum_add_distrib, sum_over_positions (fun j => S (j + 1)^2) p,
    sum_over_positions (fun j => S j^2) p, shift] at bound
  rw [energy_eq_cut_sum x p hz]
  change (∑ i, (x i)^2) / 2 ≤ 2 * ∑ j ∈ range n, S j^2
  linarith only [bound]

end
end LatinFloor
