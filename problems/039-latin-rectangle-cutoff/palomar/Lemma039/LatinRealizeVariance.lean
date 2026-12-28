module

public import Lemma039.LatinRealizeBase

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinRealize

variable {I : Type*} [Fintype I]

def avg (μ : Law I) (f : I → ℝ) : ℝ := ∑ i, μ.w i * f i

theorem centered (μ : Law I) (f : I → ℝ) :
    ∑ i, μ.w i * (f i - avg μ f) = 0 := by
  simp only [mul_sub, sum_sub_distrib]
  rw [← sum_mul, μ.sum_one, one_mul]
  exact sub_self _

theorem variance (μ : Law I) (f : I → ℝ) {D z : ℝ} (h : ∀ i, |f i - z| ≤ D) :
    ∑ i, μ.w i * (f i - avg μ f)^2 ≤ D^2 := by
  have decomp :
      (∑ i, μ.w i * (f i - z)^2) =
        (∑ i, μ.w i * (f i - avg μ f)^2) +
        (∑ i, μ.w i * (f i - avg μ f)) * (2 * (avg μ f - z)) +
        (∑ i, μ.w i) * (avg μ f - z)^2 := by
    rw [sum_mul, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [centered, μ.sum_one, zero_mul, add_zero, one_mul] at decomp
  calc
    _ ≤ (∑ i, μ.w i * (f i - z)^2) := by
      rw [decomp]
      exact le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ ∑ i, μ.w i * D^2 := by
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (μ.nonneg i)
      rw [← sq_abs (f i - z)]
      exact pow_le_pow_left₀ (abs_nonneg _) (h i) _
    _ = D^2 := by rw [← sum_mul, μ.sum_one, one_mul]

theorem dist_ref {n : ℕ} (P : Equiv.Perm (Fin n)) (Z : Fin n → ℝ) {D : ℝ}
    (h : ∀ x, |pos P x - Z x| ≤ D) (x y : Fin n) :
    |gap P x y - (|Z x - Z y|)| ≤ 2 * D := by
  unfold gap
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_comm, two_mul]
  exact (abs_sub _ _).trans (add_le_add (h x) (h y))

end LatinRealize
