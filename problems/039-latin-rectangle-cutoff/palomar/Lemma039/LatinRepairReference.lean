module

public import Lemma039.LatinRepairBoard
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Lemmas

@[expose] public section

/-! Deterministic transfer of a real cumulative count bound to the actual columns.
The reference arrays can have atoms at the cuts. -/
open Finset LatinGrid LatinRectangle
noncomputable section
namespace LatinRepair
variable {k n q s t : ℕ}

/-- A count, not a probability. The cut includes equality. -/
def count (Z : Fin k → Fin n → ℝ) (x : Fin n) (u : ℝ) : ℝ :=
  ∑ i, if Z i x ≤ u then 1 else 0

/-- Use two real cuts with opposite inclusion conventions. A cell at the
lower integer endpoint has its midpoint strictly above the lower cut. -/
theorem count_window (P : Layout k n) (Z : Fin k → Fin n → ℝ)
    {D : ℝ} (hD : 0 ≤ D)
    (nearby : ∀ i x, |((P i x).val:ℝ) + 1/2 - Z i x| ≤ D)
    (x : Fin n) (a b : ℕ) (hab : a ≤ b) :
    (window P x a b : ℝ) ≤ count Z x (b+D) - count Z x (a-D) := by
  have h : (a:ℝ)-D ≤ b+D := by linarith only [hD, show (a:ℝ) ≤ b by exact_mod_cast hab]
  unfold count window
  rw [← sum_sub_distrib, Rat.cast_sum]
  refine sum_le_sum ?_
  intro i _
  by_cases hp : a ≤ (P i x).val ∧ (P i x).val < b
  · have hp₁ : (a:ℝ) ≤ (P i x).val := by exact_mod_cast hp.1
    have hp₂ : ((P i x).val:ℝ) + 1 ≤ b := by exact_mod_cast hp.2
    have hl : ¬Z i x ≤ a-D := by linarith only [hp₁, (abs_le.mp (nearby i x)).2]
    have hr : Z i x ≤ b+D := by linarith only [hp₂, (abs_le.mp (nearby i x)).1]
    simp [hp.1,hp.2,hl,hr]
  · rw [ite_eq_right hp, Rat.cast_zero]
    by_cases hl : Z i x ≤ a-D
    · simp [hl, hl.trans h]
    simp [hl]
    split <;> norm_num

/-- F and δ are in numbers of rows. The slope is measured per column.
One may extend the reference CDF constantly on either side of the board. -/
theorem window_from_counts (P : Layout k n) (Z : Fin k → Fin n → ℝ) (F : Fin n → ℝ → ℝ)
    {ρ D δ : ℝ} (hD : 0 ≤ D)
    (nearby : ∀ i x, |((P i x).val:ℝ) + 1/2 - Z i x| ≤ D)
    (edge : ∀ x u, |count Z x u - F x u| ≤ δ)
    (slope : ∀ x a b, a ≤ b → F x b - F x a ≤ ρ*(b-a))
    (x : Fin n) (a b : ℕ) (hab : a ≤ b) :
    (window P x a b : ℝ) ≤ ρ*((b:ℝ)-a) + 2*δ + 2*ρ*D := by
  have h : (a:ℝ)-D ≤ b+D := by linarith only [hD, show (a:ℝ) ≤ b by exact_mod_cast hab]
  linarith only [count_window P Z hD nearby x a b hab, slope x _ _ h,
    (abs_le.mp (edge x (b+D))).2,(abs_le.mp (edge x (a-D))).1]

theorem of_real (P : Layout k n) {ρ E : ℝ}
    (h : ∀ (x : Fin n) (a b : ℕ), a ≤ b → b ≤ n →
      (window P x a b : ℝ) ≤ ρ*((b:ℝ)-a) + E)
    (hd : (q:ℝ)*ρ ≤ q-1) (he : 3*E ≤ 131072*(q:ℝ)*s) :
    Capacity P q s := by
  intro x a b hab hn
  apply (Rat.cast_le (K:=ℝ)).mp
  push_cast
  have hp : 0 ≤ (b:ℝ)-a := sub_nonneg.mpr (by exact_mod_cast hab)
  linarith only [mul_le_mul_of_nonneg_left (h x a b hab hn) (Nat.cast_nonneg (α:=ℝ) q),
    mul_le_mul_of_nonneg_right hd hp, mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) q)]

theorem repair_counts (P : Layout k n) (Z : Fin k → Fin n → ℝ) (F : Fin n → ℝ → ℝ)
    {ρ D δ : ℝ} (hD : 0 ≤ D)
    (nearby : ∀ i x, |((P i x).val:ℝ) + 1/2 - Z i x| ≤ D)
    (edge : ∀ x u, |count Z x u - F x u| ≤ δ)
    (slope : ∀ x a b, a ≤ b → F x b - F x a ≤ ρ*(b-a))
    (hd : (q:ℝ)*ρ ≤ q-1) (he : 3*(2*δ + 2*ρ*D) ≤ 131072*(q:ℝ)*s)
    (hq : 2 ≤ q) (hs : 0 < s) (hw : 4*width q s ≤ n) (hn : n ≤ 2^(6*s-1))
    (ht : 0 < t) (hk : k ≤ t^2) :
    ∃ R : Rectangle k n, Good P R t (width q s) := by
  apply repair P _ hq hs hw hn ht hk
  apply of_real P _ hd he
  intro x a b hab _
  rw [← add_assoc]
  exact window_from_counts P Z F hD nearby edge slope x a b hab

end LatinRepair
end
