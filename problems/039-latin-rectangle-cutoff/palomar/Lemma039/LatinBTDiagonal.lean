module

public import Lemma039.LatinBTAngles

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinBetween

variable {m p : ℕ} [NeZero m] [Fact p.Prime]

theorem spoke_square (hp : m < p) (b : H m) {X : G m p} (hx : X.2 ≠ 0) :
    (∑ j ∈ LatinPhase.star p, signal (b,j) X * signal (b,j) X) =
      width p*(1/3) + 4*(beta (theta b (times p X.1))/p - beta (theta b X.1)) := by
  have term (j : ZMod p) (hj : j ∈ LatinPhase.star p) :
      signal (b,j) X * signal (b,j) X =
        (1:ℝ)/3 + 4 * beta (theta b X.1 + arg (j*X.2)) := by
    have h : Int.fract (theta b X.1 + arg (j*X.2)) ≠ 0 :=
      no_jump hp _ (mul_ne_zero (mem_star.mp hj) hx)
    simp only [signal, saw, ite_eq_right h, beta]
    ring
  rw [sum_congr rfl term, sum_add_distrib, star_const, ← mul_sum,
    sum_star_mul hx (fun s => beta (theta b X.1 + arg s)), sum_star,
    beta_mod, arg_zero, add_zero, (theta_times p b X.1).beta_eq]

/-- The exceptional diagonal survives even on a prime field when the H-phase is zero. -/
theorem diagonal (hp : m < p) {X : G m p} (hx : X.2 ≠ 0) :
    prodMean X X = 1/3 - (if X.1 = 0 then 2/(3*(p:ℝ)) else 0) := by
  have hw := width_pos (Fact.out : p.Prime).one_lt
  have hb : 0 < (B m:ℝ) := by exact_mod_cast B_pos (NeZero.pos m)
  have hpp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hcop : p.Coprime m :=
    (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
      (fun h => hp.not_ge (Nat.le_of_dvd (NeZero.pos m) h))
  have hz : times p X.1 = 0 ↔ X.1 = 0 := by
    exact (iff_of_eq (congrArg (times p X.1 = ·) (show (0:H m) = times p (0 : H m) by ext <;> simp [times]))).trans (times_inj hcop).eq_iff
  have hh : prodMean X X = rowMean m (fun b =>
        width p*(1/3) + 4*(beta (theta b (times p X.1))/p - beta (theta b X.1))) / width p := by
    simp only [prodMean, gridRows, sum_product, spoke_square hp _ hx, rowMean, div_div]
  rw [hh,rowMean_add,rowMean_const,rowMean_mul,rowMean_sub,rowMean_div,primitive_mean,
    primitive_mean,if_congr hz rfl rfl]
  split
  · field_simp
    unfold width
    ring
  · field_simp
    ring

theorem diagonal_small (hp : m < p) {X : G m p} (hx : X.2 ≠ 0) :
    (prodMean X X - 1/3)^2 ≤ 1/(p:ℝ)^2 := by
  have hpp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [diagonal hp hx,sub_right_comm, sub_self,zero_sub,neg_sq]
  split
  · field_simp
    norm_num
  · rw [zero_pow (by decide : 2 ≠ 0)]
    positivity

end LatinBetween
end
