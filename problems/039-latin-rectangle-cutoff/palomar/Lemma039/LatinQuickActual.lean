module

public import Lemma039.LatinQuickUnordered
public import Lemma039.LatinQuickPairs

@[expose] public section

/-! The exact statement for the original increasing pairs. -/
open Finset LatinGrid LatinShort
noncomputable section
namespace LatinQuick
variable {k N s j n : ℕ}

def centered (P : Layout k N) (D : Finset (Fin N)) (x y : Fin N) : ℝ :=
  (∑ z ∈ D, c3 P x y z) - (D.card:ℝ)/N * ∑ z, c3 P x y z

def pairLoss (P : Layout k N) (D : Finset (Fin N)) : ℝ :=
  ∑ x, ∑ y, if x < y then (centered P D x y)^2 else 0

theorem double_loss (P : Layout k N) (D : Finset (Fin N)) :
    loss P D = 2 * pairLoss P D := by
  have score (x y : Fin N) (h : x ≠ y) : (residual P D x y:ℝ) = centered P D x y := by
    simp only [residual, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_sum, coeff_eq_c3 P h, centered]
  have hs (x y : Fin N) : centered P D x y = centered P D y x := by
    simp only [centered, c3, or_comm]
  have splitPair (x y : Fin N) : (residual P D x y:ℝ)^2 =
      (if x < y then (centered P D x y)^2 else 0) +
        (if y < x then (centered P D y x)^2 else 0) := by
    rcases lt_trichotomy x y with h | h | h
    · rw [ite_eq_left h, ite_eq_right (not_lt_of_ge h.le), add_zero, score x y h.ne]
    · subst y
      simp [residual,fun z => (coeff_zero P x z).1]
    · rw [ite_eq_right (not_lt_of_ge h.le), ite_eq_left h, zero_add, hs y x, score x y h.ne']
  unfold loss pairLoss
  simp_rw [splitPair, sum_add_distrib]
  rw [sum_comm (f := fun u v : Fin N => if v < u then (centered P D v u)^2 else 0), two_mul]

theorem loss_equiv (P : Layout k N) (D : Finset (Fin N)) (s : ℕ) :
    (N:ℝ)*loss P D ≤ 20*s*energy P ↔ (N:ℝ)*pairLoss P D ≤ 20*s*pairEnergy P := by
  rw [double_energy P, double_loss P D]
  constructor <;> intro h <;> linarith only [h]

theorem original (P : Layout k N) (hn : n+s = N) (hs : s ≤ n)
    (hj : 16*k*(N+1) ≤ 2^j) :
    ∃ D : Finset (Fin N), D.card = s ∧ Nonempty (LatinShort.Enum D n) ∧
      Prefix P D ((ceilRoot s:ℝ)*(22+j)) ∧ (N:ℝ)*pairLoss P D ≤ 20*s*pairEnergy P := by
  obtain ⟨D,c,a,b,f⟩ := exact_size P hn hs hj
  exact ⟨D,c,a,b,(loss_equiv P D s).mp f⟩

end LatinQuick
end
