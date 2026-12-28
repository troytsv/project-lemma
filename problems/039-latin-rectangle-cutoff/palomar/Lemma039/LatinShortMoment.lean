module

public import Lemma039.LatinShortIdentity
public import Lemma039.LatinRepairReference

@[expose] public section

/-! The three-symbol moment sums over ordered triples of distinct labels.
The deletion coefficients vanish on the omitted diagonals. -/
open Finset LatinGrid
noncomputable section
namespace LatinShort
variable {k N : ℕ}

def energy (P : Layout k N) : ℝ :=
  ∑ x, ∑ y, ∑ z, (coeff P x y z : ℝ)^2

def triple (P : Layout k N) (x y z : Fin N) : ℝ :=
  (∑ i, (hit (P i) x y z : ℝ)) / k

def moment (P : Layout k N) : ℝ :=
  ∑ x, ∑ y, ∑ z, if x = y ∨ z = x ∨ z = y then 0 else (triple P x y z - 1/3)^2

theorem energy_eq (P : Layout k N) (hk : 0 < k) :
    energy P = 9 * (k:ℝ)^2 * moment P := by
  have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [energy, moment, mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  by_cases h : x = y ∨ z = x ∨ z = y
  · have hc : coeff P x y z = 0 := by
      rcases h with h | h | h
      · subst y
        exact (coeff_zero P x z).1
      · subst z
        exact (coeff_zero P x y).2.1
      · subst z
        exact (coeff_zero P x y).2.2
    simp [h, hc]
  rw [ite_eq_right h]
  have a : x ≠ y := fun e => h (Or.inl e)
  have b : z ≠ x := fun e => h (Or.inr (Or.inl e))
  have c : z ≠ y := fun e => h (Or.inr (Or.inr e))
  have ht : triple P x y z * k = ∑ i, (hit (P i) x y z : ℝ) :=
    div_mul_cancel₀ _ hk'
  rw [coeff_third P a b c, Rat.cast_sub, Rat.cast_mul, Rat.cast_sum, ← ht]
  push_cast
  ring

theorem energy_A (P : Layout k N) (hk : 0 < k) {m p : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (h : (m:ℝ)*p*moment P ≤ K*N*((N-1:ℕ):ℝ)*((N-2:ℕ):ℝ)) :
    (m:ℝ)*p*energy P ≤ 9*(k:ℝ)^2*(N:ℝ)^3*K := by
  have h₁ : ((N-1:ℕ):ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
  have h₂ : ((N-2:ℕ):ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 2
  have hn : 0 ≤ (N:ℝ) := Nat.cast_nonneg N
  have hprod : K*N*((N-1:ℕ):ℝ)*((N-2:ℕ):ℝ) ≤ K*N*N*N :=
    mul_le_mul (mul_le_mul_of_nonneg_left h₁ (mul_nonneg hK hn)) h₂
      (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hK hn) hn)
  rw [energy_eq P hk]
  calc
    _ = 9 * (k:ℝ)^2 * ((m:ℝ)*p*moment P) := by ring
    _ ≤ 9 * (k:ℝ)^2 * (K*N*N*N) :=
      mul_le_mul_of_nonneg_left (h.trans hprod) (mul_nonneg (by norm_num) (sq_nonneg _))
    _ = _ := by ring

end LatinShort
end
