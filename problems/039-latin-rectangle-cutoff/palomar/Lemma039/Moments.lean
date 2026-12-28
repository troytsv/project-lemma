module

public import Lemma039.Resample

@[expose] public section

open Finset
namespace LatinGrid
variable {α : Type} [Fintype α] [Nonempty α] {n : ℕ}

theorem mean_abs_sum (f : Fin n → α → ℚ) (t : ℚ)
    (hv : ∀ x, variance (f x) ≤ 32*t) (hn : 0 < n) :
    avg (fun g : Fin n → α => |(∑ x, f x (g x)) - ∑ x, avg (f x)|)
      ≤ 3*n+3*t := by
  let d (g : Fin n → α) := ∑ x, (f x (g x) - avg (f x))
  have v : avg (fun g => (d g)^2) ≤ n*(32*t) := by
    unfold d
    rw [indep_var]
    exact (sum_le_sum (s := univ) fun i _ => hv i).trans_eq
      (by simp [nsmul_eq_mul])
  have h := abs_from_sq d (6*n)
  simp only [d,sum_sub_distrib] at h v
  apply (mul_le_mul_iff_right₀ (show 0 < (12:ℚ)*n by positivity)).mp
  have ht : 0 ≤ t := by
    have h0 : 0 ≤ avg (fun g => (d g)^2) := by
      unfold avg
      exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have h1 : 0 ≤ (n:ℚ)*(32*t) := h0.trans (by simpa only [d,sum_sub_distrib] using v)
    exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h1 (by positivity))
      (by decide)
  linarith only [h,v,show 0 ≤ (n:ℚ)*t by positivity]

theorem abs_triangle (r s t : ℚ) : |r - t| ≤ |r - s| + |s - t| := by
  simpa using (abs_add_le (r-s) (s-t))

theorem avg_triangle (f : α → ℚ) (s t : ℚ) :
    avg (fun g => |f g - t|) ≤ avg (fun g => |f g - s|) + |s - t| := by
  refine (ave_mono (fun g => abs_triangle (f g) s t)).trans_eq ?_
  rw [ave_add, ave_const]

theorem var_le_sq (f : α → ℚ) {b : ℚ} (hf : ∀ a, |f a| ≤ b) :
    variance f ≤ b^2 := by
  have v : variance f = avg (fun a => f a ^2) - (avg f)^2 := by
    unfold variance
    simp only [sub_sq, mul_right_comm 2 _ (avg f), ave_add, ave_sub, ave_mul, ave_const]
    ring
  rw [v]
  refine (sub_le_self _ (sq_nonneg _)).trans (ave_le fun a => ?_)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hf a) _

end LatinGrid
