module

public import Lemma039.LatinShortPhysical
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-! The unordered energy uses a third label for each increasing pair.
Only on distinct endpoints does its coefficient agree with the ordered one. -/
open Finset LatinGrid LatinShort
noncomputable section
namespace LatinQuick
variable {k N : ℕ}

def c3 (P : Layout k N) (x y z : Fin N) : ℝ :=
  if z = x ∨ z = y then 0 else
    3 * ((univ.filter (fun i : Fin k =>
      (P i x < P i z ∧ P i z < P i y) ∨
      (P i y < P i z ∧ P i z < P i x))).card : ℝ) - (k : ℝ)

def pairEnergy (P : Layout k N) : ℝ :=
  ∑ x : Fin N, ∑ y : Fin N, if x < y then
    ∑ z : Fin N, c3 P x y z ^ 2 else 0

theorem coeff_eq_c3 (P : Layout k N) {x y : Fin N} (h : x ≠ y) (z : Fin N) :
    (coeff P x y z : ℝ) = c3 P x y z := by
  by_cases a : z = x
  · subst z
    simp [c3, (coeff_zero P x y).2.1]
  by_cases b : z = y
  · subst z
    simp [c3, (coeff_zero P x y).2.2]
  rw [coeff_third P h a b, c3, ite_eq_right (not_or_intro a b)]
  simp only [hit, sum_boole, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]

theorem double_energy (P : Layout k N) :
    LatinShort.energy P = 2 * pairEnergy P := by
  let f (x y : Fin N) := ∑ z : Fin N, c3 P x y z ^ 2
  have hs (x y : Fin N) : f x y = f y x := by
    refine sum_congr rfl fun z _ => ?_
    simp only [c3, or_comm]
  have splitPair (x y : Fin N) :
      (∑ z : Fin N, (coeff P x y z : ℝ)^2) =
        (if x < y then f x y else 0) + (if y < x then f y x else 0) := by
    rcases lt_trichotomy x y with h | h | h
    · rw [ite_eq_left h, ite_eq_right (not_lt_of_ge h.le), add_zero]
      exact sum_congr rfl fun z _ => congrArg (fun u : ℝ => u^2) (coeff_eq_c3 P h.ne z)
    · subst y
      simp [fun z => (coeff_zero P x z).1]
    · rw [ite_eq_right (not_lt_of_ge h.le), ite_eq_left h, zero_add, hs y x]
      exact sum_congr rfl fun z _ => congrArg (fun u : ℝ => u^2) (coeff_eq_c3 P h.ne' z)
  change (∑ x, ∑ y, ∑ z, (coeff P x y z : ℝ)^2) =
    2 * (∑ x, ∑ y, if x < y then f x y else 0)
  simp_rw [splitPair, sum_add_distrib]
  rw [sum_comm (f := fun u v : Fin N => if v < u then f v u else 0), two_mul]

theorem cleared (P : Layout k N) (hk : 0 < k) (hN : 3 ≤ N) {m p : ℕ} {K : ℝ}
    (h : (m:ℝ)*p*pairEnergy P ≤ 9*(k:ℝ)^2*(N.choose 2:ℝ)*((N:ℝ)-2)*K) :
    (m:ℝ)*p*LatinShort.moment P ≤ K*N*((N-1:ℕ):ℝ)*((N-2:ℕ):ℝ) := by
  have count : (N:ℝ)*((N-1:ℕ):ℝ) = (N.choose 2:ℝ)*2 := by
    have hc := Nat.add_one_mul_choose_eq (N-1) 1
    rw [Nat.choose_one_right, Nat.sub_add_cancel (show 1 ≤ N by omega)] at hc
    exact_mod_cast hc
  have ht : ((N-2:ℕ):ℝ) = (N:ℝ)-2 := by
    norm_num [Nat.cast_sub (show 2 ≤ N by omega)]
  apply (mul_le_mul_iff_right₀ (show 0 < 9*(k:ℝ)^2 by positivity)).mp
  calc
    _ = (m:ℝ)*p*(9*(k:ℝ)^2*moment P) := by ring
    _ = 2*((m:ℝ)*p*pairEnergy P) := by rw [← energy_eq P hk, double_energy]; ring
    _ ≤ 2*(9*(k:ℝ)^2*(N.choose 2:ℝ)*((N:ℝ)-2)*K) :=
      mul_le_mul_of_nonneg_left h (by norm_num)
    _ = 9*(k:ℝ)^2*(K*((N.choose 2:ℝ)*2)*((N:ℝ)-2)) := by ring
    _ = _ := by rw [← count, ht]; ring

end LatinQuick
end
