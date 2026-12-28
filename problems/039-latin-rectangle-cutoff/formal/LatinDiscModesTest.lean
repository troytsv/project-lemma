import LatinDiscReal

open Finset
noncomputable section
namespace LatinDisc
variable {p : ℕ} [Fact p.Prime]

namespace Counter

def flipW (p : ℕ) [Fact p.Prime] (s : ZMod p) : ℂ :=
  1 - if s = 0 then 2 else 0

theorem flip_unit (s : ZMod p) : ‖flipW p s‖ = 1 := by
  unfold flipW
  split <;> norm_num

theorem weight_exact (r : ZMod p) (hr : r ≠ 0) :
    err r (fun s t => flipW p s * mode 0 1 s t) = -2/(p:ℂ) := by
  rw [first_mode r 0 1 (flipW p), ite_eq_right one_ne_zero, mul_one, zero_add, hat]
  simp only [flipW, sub_mul, one_mul, neg_mul, neg_neg, sum_sub_distrib, ite_mul, zero_mul,
    sum_ite_eq', mem_univ, ite_true, mul_zero, AddChar.map_zero_eq_one, mul_one]
  simp_rw [mul_comm r, orth, ite_eq_right hr]
  rw [zero_sub]

theorem weight_average (p : ℕ) [Fact p.Prime] :
    meanErr (LatinPhase.star p) (fun s t => flipW p s * mode 0 1 s t) = 2 / (p:ℝ) := by
  have h (r : ZMod p) (hr : r ∈ LatinPhase.star p) :
      ‖err r (fun s t => flipW p s * mode 0 1 s t)‖ = 2/(p:ℝ) := by
    rw [weight_exact r (LatinPhase.mem_star.mp hr)]
    simp only [norm_div, norm_neg, Complex.norm_ofNat, Complex.norm_natCast]
  have hs : (0:ℝ) < (LatinPhase.star p).card := by
    rw [LatinPhase.card_star, ← LatinPhase.width_nat]
    exact LatinPhase.width_pos (Fact.out : p.Prime).one_lt
  rw [meanErr,packet,sum_congr rfl h,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ hs.ne']

theorem fails_pure_rate (p : ℕ) [Fact p.Prime] (hp : 3 ≤ p) :
    mass (mode (0 : ZMod p) 1) / LatinPhase.width p <
      meanErr (LatinPhase.star p) (fun s t => flipW p s * mode 0 1 s t) := by
  have hc : (0:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hx : (3:ℝ) ≤ p := by exact_mod_cast hp
  rw [weight_average, mass_atom, div_lt_div_iff₀
    (LatinPhase.width_pos (Fact.out : p.Prime).one_lt) hc, LatinPhase.width]
  linarith

theorem pure_exact (R : Finset (ZMod p)) (a : ZMod p) (ha : a ∈ R) :
    meanErr R (mode (-a) 1) = 1/(R.card:ℝ) := by
  have h (r : ZMod p) : ‖err r (mode (-a) 1)‖ = if a = r then 1 else 0 := by
    rw [pure_mode, ite_eq_right one_ne_zero, mul_one]
    by_cases e : a = r
    · simp [e]
    · have hv : -a+r ≠ 0 := by
        rw [add_comm, ← sub_eq_add_neg]; exact sub_ne_zero.mpr (Ne.symm e)
      simp [e,hv]
  rw [meanErr,packet,sum_congr rfl (fun r _ => h r),sum_ite_eq,ite_eq_left ha]

theorem sharp (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p)
    (a : ZMod p) (ha : a ∈ regular p) :
    meanErr (LatinPhase.star p) (mode (-a) 1) = 1/LatinPhase.width p ∧
    meanErr (regular p) (mode (-a) 1) = 1/((p-3:ℕ):ℝ) ∧
    meanErr (LatinPhase.star p) (mode (-a) 1) < meanErr (regular p) (mode (-a) 1) := by
  rw [pure_exact _ a (LatinPhase.mem_star.mpr ((regular_mem _).mp ha).1),
    pure_exact _ a ha, LatinPhase.card_star, LatinPhase.width_nat, regular_card hp]
  refine ⟨rfl,rfl,?_⟩
  apply one_div_lt_one_div_of_lt <;> exact_mod_cast (by omega)

theorem zero_test (r i : ZMod p) (z : ZMod p → ℂ) :
    err r (fun s t => z s * mode i 0 s t) = 0 := by
  rw [first_mode r i 0 z, ite_eq_left rfl]

end Counter

end LatinDisc
