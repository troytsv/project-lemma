module

public import Lemma039.LatinDiscBase

@[expose] public section

open Finset
noncomputable section
namespace LatinDisc

def window (p : ℕ) [Fact p.Prime] (k : ℕ) (i : ZMod p) : ℂ :=
  (∑ a ∈ range k, chi p (-(i*(a : ZMod p)))) / (k : ℂ)

variable {p : ℕ} [Fact p.Prime]

theorem window_one (i : ZMod p) : window p 1 i = 1 := by
  simp [window]

theorem window_step (k : ℕ) (hk : 0 < k) (i : ZMod p) :
    window p (k+k) i = window p k i * (1 + chi p (-(i*(k : ZMod p)))) / 2 := by
  have shift (a : ℕ) :
      chi p (-(i*((k+a : ℕ) : ZMod p))) =
      chi p (-(i*(a : ZMod p))) * chi p (-(i*(k : ZMod p))) := by
    rw [Nat.cast_add, mul_add, neg_add_rev, AddChar.map_add_eq_mul]
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [window, window, sum_range_add]
  simp only [shift, ← sum_mul]
  rw [Nat.cast_add, ← mul_two, div_mul_eq_mul_div, div_div,
    div_left_inj₀ (mul_ne_zero hk' two_ne_zero), mul_add, mul_one]

theorem window_sq (k : ℕ) (hk : 0 < k) (hkp : k ≤ p) :
    (∑ i : ZMod p, ‖window p k i‖^2) = (p : ℝ)/k := by
  have sqc (x : ℂ) : ((‖x‖^2 : ℝ) : ℂ) = x * (starRingEnd ℂ) x := by
    rw [Complex.sq_norm]
    exact (Complex.mul_conj x).symm
  have cross (i : ZMod p) (a b : ℕ) :
      chi p (-(i*(a : ZMod p))) * chi p (i*(b : ZMod p)) =
      chi p (i*((b : ZMod p)-a)) := by
    rw [← AddChar.map_add_eq_mul, mul_sub, sub_eq_add_neg, add_comm]
  have row (a : ℕ) (ha : a ∈ range k) :
      (∑ i : ZMod p, ∑ b ∈ range k, chi p (i*((b : ZMod p)-a))) = (p : ℂ) := by
    rw [sum_comm, sum_eq_single_of_mem a ha]
    · rw [orth, sub_self, ite_eq_left rfl]
    · intro b hb hba
      rw [orth, ite_eq_right]
      refine sub_ne_zero.mpr ?_
      intro h
      apply hba
      simpa only [ZMod.val_natCast_of_lt ((mem_range.mp ha).trans_le hkp),
        ZMod.val_natCast_of_lt ((mem_range.mp hb).trans_le hkp)] using congrArg ZMod.val h
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_natCast,
    sqc, window, map_div₀, map_natCast, map_sum, chi_conj, neg_neg, div_mul_div_comm, sum_mul]
  simp only [mul_sum, cross]
  rw [← sum_div, sum_comm, sum_congr rfl row, sum_const, card_range, nsmul_eq_mul,
    mul_div_mul_left _ _ hk']

end LatinDisc
