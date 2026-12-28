module

public import Lemma039.PrimeWidths
public import Lemma039.EulerDensity

@[expose] public section

open LatinPhase LatinRectangle Finset
noncomputable section
namespace LatinSelect

/-- For every individual modulus, the full set of classes is strictly
    on the wrong side for an endpoint witness. Removing classes can only
    increase the ratio. -/
theorem no_restriction_at_cutoff {m C : ℕ} (hm : 0 < m) (hc : 0 < C)
    (hr : C ≤ m^2) : cutoff < (B m:ℝ)/C := by
  have hsub : m.primeFactors ⊆ (m+1).primesBelow := by
    intro p hp
    obtain ⟨hpr,hpm,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hm hpm),hpr⟩
  have hprod : density (m+1) ≤ ∏ p ∈ m.primeFactors, (1 - 1/(p:ℝ)^2) := by
    refine prod_le_prod_of_subset_of_le_one₀ hsub ?_ ?_
    · intro p hp
      have h : (2:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.two_le
      have h₁ : (1:ℝ) ≤ (p:ℝ)^2 := by nlinarith
      exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < (p:ℝ)^2)).mpr h₁)
    · intro p _ _
      exact sub_le_self 1 (by positivity)
  have h : cutoff < (B m:ℝ)/((m^2:ℕ):ℝ) := by
    rw [Nat.cast_pow,B_product hm,mul_div_cancel_left₀ _ (by positivity)]
    exact (above_cutoff _).trans_le hprod
  exact h.trans_le (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hr))

/-- The D=0 part of (14) suffices for all full-class rays separately.
No conclusion about the subcubic rate away from these widths. -/
theorem full_ray (h : Estimate14) {m : ℕ} (hm : 2 ≤ m)
    (ε : ℝ) (he : 0 < ε) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧
      let k := B m * ((p-1)/2)
      let n := m^2 * ((p-1)/2)
      N ≤ k ∧ 2 ≤ k ∧ k < n ∧ cutoff < (k:ℝ)/n ∧
      (k:ℝ)/n = (B m:ℝ)/((m^2:ℕ):ℝ) ∧ ∃ L : Rectangle k n, score L < ε := by
  obtain ⟨P,hP⟩ := copy_width h hm (C:=m^2) le_rfl (by omega) (half_pos he)
  obtain ⟨p,hp,hpr,hp5,hN⟩ := late_prime P N
  obtain ⟨_,hk,hn,ht,heq,L,hL⟩ := hP p hp hpr
  have hm' : 0 < m := by omega
  refine ⟨p,hpr,hp5,hN.trans ht,hk,hn,?_,heq,L,?_⟩
  · rw [heq]
    exact no_restriction_at_cutoff hm' (by positivity) le_rfl
  · apply lt_of_le_of_lt hL
    simp only [Nat.sub_self,Nat.cast_zero,mul_zero,zero_div,zero_add]
    exact half_lt_self he

end LatinSelect
end
