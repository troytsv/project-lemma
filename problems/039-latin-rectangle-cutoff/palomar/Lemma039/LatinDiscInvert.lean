module

public import Lemma039.LatinDiscBase

@[expose] public section

open Finset
noncomputable section
namespace LatinDisc
variable {p : ℕ} [Fact p.Prime]

theorem p_ne (p : ℕ) [Fact p.Prime] : (p : ℂ) ≠ 0 := by
  exact_mod_cast (Fact.out : p.Prime).ne_zero

theorem inversion (z : ZMod p → ℂ) (s : ZMod p) : (∑ i, hat z i * chi p (i*s)) = z s := by
  have aux (i t : ZMod p) :
      z t * chi p (-(i*t)) * chi p (i*s) = z t * chi p (i*(s-t)) := by
    rw [mul_assoc, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp only [hat, div_mul_eq_mul_div, sum_mul, aux]
  rw [← sum_div, sum_comm]
  simp only [← mul_sum, orth, sub_eq_zero, mul_ite, mul_zero, sum_ite_eq, mem_univ,
    ite_true, mul_div_cancel_right₀ _ (p_ne p)]

theorem parseval (z : ZMod p → ℂ) :
    (∑ i, ‖hat z i‖^2) = (∑ s, ‖z s‖^2) / (p:ℝ) := by
  have aux (i : ZMod p) : (starRingEnd ℂ) (hat z i) =
      (∑ s, chi p (i*s) * (starRingEnd ℂ) (z s)) / (p:ℂ) := by
    simp only [hat, map_div₀, map_natCast, map_sum, map_mul, chi_conj, neg_neg, mul_comm]
  have sqc (x : ℂ) : ((‖x‖^2 : ℝ) : ℂ) = x * (starRingEnd ℂ) x := by
    rw [Complex.sq_norm]
    exact (Complex.mul_conj x).symm
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_natCast,
    sqc, aux, ← mul_div_assoc, mul_sum, ← mul_assoc]
  rw [← sum_div, sum_comm]
  simp only [← sum_mul, inversion]

theorem expansion (g : ZMod p → ZMod p → ℂ) (s t : ZMod p) :
    (∑ i, ∑ j, coeff g i j * mode i j s t) = g s t := by
  have aux (i j : ZMod p) :
      coeff g i j * mode i j s t = coeff g i j * chi p (j*t) * chi p (i*s) := by
    rw [mode, AddChar.map_add_eq_mul, mul_assoc, mul_comm (chi p (j*t))]
  simp only [aux, ← sum_mul]
  simp only [coeff, inversion]

end LatinDisc
