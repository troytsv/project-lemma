module

public import Lemma039.Correlation
public import Lemma039.Mass

@[expose] public section

open Finset
namespace LatinGrid
variable {m : ℕ} [NeZero m]


variable (S : ZMod m → Finset (ZMod m)) (c : ZMod m → ℚ)

def fluct (p : ZMod m × ZMod m) := ∑ j, c j * centered (S j) (atRow j p)

theorem quad_expand :
    ∑ p, (fluct S c p)^2 =
      ∑ j, ∑ l, c j * c l * moment j l (centered (S j)) (centered (S l)) := by
  unfold fluct moment
  simp_rw [pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro p _
  ring

theorem quad_mass :
    ∑ j, ∑ l, (lag j l : ℚ)^2 * (c j ^2 + c l ^2) =
      2 * ((m:ℚ)^2 * weight m * ∑ j, c j ^2) := by
  have H :
      (∑ j, ∑ l, (lag j l : ℚ)^2 * c j ^2) =
        (m:ℚ)^2 * weight m * ∑ j, c j ^2 := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [← sum_mul, row_mass]
  simp_rw [mul_add, sum_add_distrib]
  rw [H, two_mul]
  congr 1
  rw [sum_comm]
  refine Eq.trans ?_ H
  apply sum_congr rfl
  intro j _
  exact sum_congr rfl fun l _ => by rw [lag_comm]

theorem raw_energy (hs : ∀ j, TwoBands (S j)) :
    ∑ p, (fluct S c p)^2 ≤ (m:ℚ)^2 * weight m * ∑ j, c j ^2 := by
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < 2 by norm_num)
  rw [quad_expand, ← quad_mass]
  simp_rw [mul_sum]
  exact sum_le_sum fun j _ =>
    sum_le_sum fun l _ => pair_energy j l (hs j) (hs l) (c j) (c l)

/-- All slopes. The finite average uses the original product sample space. -/
theorem all_slopes (hs : ∀ j, TwoBands (S j)) :
    (∑ p, (fluct S c p)^2) / (m:ℚ)^2 ≤ sigma m * ∑ j, c j ^2 := by
  have hm := NeZero.pos m
  rw [div_le_iff₀ (by positivity)]
  refine (raw_energy S c hs).trans ?_
  rw [mul_assoc, mul_comm ((m:ℚ)^2)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right weight_le_sigma
    (sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)

end LatinGrid

