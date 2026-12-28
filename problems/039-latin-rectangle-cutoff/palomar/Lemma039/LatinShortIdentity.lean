module

public import Lemma039.LatinShortRank
public import Lemma039.LatinShortGap
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact identities on original positions. All coordinates, including both endpoints,
are indexed by the original labels. No column, folding or probability hypothesis. -/
open Finset LatinGrid
noncomputable section
namespace LatinShort
variable {N n k : ℕ} {D : Finset (Fin N)}

def removed (P : Layout k N) (D : Finset (Fin N)) (i : Fin k) (x : Fin N) : ℚ :=
  ∑ z ∈ D, if P i z < P i x then 1 else 0

theorem position (P : Layout k N) (e : Enum D n) (i : Fin k) (x : Fin n) :
    ((shrink P e i x).val:ℚ) =
      ((P i (label e x)).val:ℚ) - removed P D i (label e x) := by
  unfold removed
  rw [eq_sub_iff_add_eq, ← rank_sum, ← before_sum]
  exact partition_sum e (fun z => if P i z < P i (label e x) then (1:ℚ) else 0)

def coeff (P : Layout k N) (x y z : Fin N) : ℚ :=
  3 * (∑ i, hit (P i) x y z) - (if x = y ∨ z = x ∨ z = y then 0 else (k:ℚ))

theorem coeff_zero (P : Layout k N) (x y : Fin N) :
    coeff P x x y = 0 ∧ coeff P x y x = 0 ∧ coeff P x y y = 0 := by
  have h (i : Fin k) : ¬ (P i x < P i y ∧ P i y < P i x) :=
    fun p => (not_lt_of_ge p.1.le) p.2
  simp [coeff,hit,h]

theorem coeff_third (P : Layout k N) {x y z : Fin N} (h : x ≠ y) (a : z ≠ x) (b : z ≠ y) :
    coeff P x y z = 3 * (∑ i, hit (P i) x y z) - k := by
  simp [coeff,h,a,b]

theorem coeff_sum (P : Layout k N) {x y : Fin N} (h : x ≠ y) :
    ∑ z, coeff P x y z = 3 * (rowDist P x y - distanceTarget k N) := by
  have t (z : Fin N) : (if x = y ∨ z = x ∨ z = y then 0 else (k:ℚ)) =
      k - (if z = x then (k:ℚ) else 0) - (if z = y then (k:ℚ) else 0) := by
    by_cases u : z = x
    · subst z
      simp [h]
    simp [h,u]
    split <;> simp
  have count : (∑ z, if x = y ∨ z = x ∨ z = y then 0 else (k:ℚ)) =
      N * (k:ℚ) - k - k := by
    simp_rw [t]
    simp [sum_sub_distrib]
  unfold coeff
  rw [sum_sub_distrib, count, ← mul_sum, sum_comm]
  simp_rw [fun i => interval_sum (P i) h]
  rw [sum_sub_distrib]
  simp only [rowDist,distanceTarget,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem coeff_kept (P : Layout k N) (e : Enum D n) (x y z : Fin n) :
    coeff (shrink P e) x y z = coeff P (label e x) (label e y) (label e z) := by
  simp only [coeff,hit,strict,(label_inj e).eq_iff]

theorem drop_error (P : Layout k N) (e : Enum D n) {x y : Fin n} (h : x ≠ y) :
    3 * (rowDist (shrink P e) x y - distanceTarget k n) =
      3 * (rowDist P (label e x) (label e y) - distanceTarget k N) -
        ∑ z ∈ D, coeff P (label e x) (label e y) z := by
  rw [eq_sub_iff_add_eq, ← coeff_sum _ h, ← coeff_sum _ ((label_inj e).ne h)]
  simp_rw [coeff_kept]
  exact partition_sum e (coeff P (label e x) (label e y))

def residual (P : Layout k N) (D : Finset (Fin N)) (x y : Fin N) : ℚ :=
  (∑ z ∈ D, coeff P x y z) - D.card / (N:ℚ) * ∑ z, coeff P x y z

/-- The error after recentering at the shortened width. -/
theorem identity (P : Layout k N) (e : Enum D n) {x y : Fin n} (h : x ≠ y) :
    3 * (rowDist (shrink P e) x y - distanceTarget k n) =
      n / (N:ℚ) * (3 * (rowDist P (label e x) (label e y) - distanceTarget k N)) -
        residual P D (label e x) (label e y) := by
  have size : (n:ℚ) + D.card = N := by exact_mod_cast sizes e
  have hN : (0:ℚ) < N := by exact_mod_cast (Nat.zero_le _).trans_lt (label e x).isLt
  have ratio : (n:ℚ)/N + (D.card:ℚ)/N = 1 := by rw [← add_div, size, div_self hN.ne']
  rw [drop_error P e h, residual, coeff_sum _ ((label_inj e).ne h)]
  have H := congrArg (fun r : ℚ => r * (rowDist P (label e x) (label e y) - distanceTarget k N)) ratio
  linarith only [H]

end LatinShort
end
