module

public import Lemma039.LatinUniform
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

open LatinCalibration
open LatinPhase (width)
noncomputable section
namespace LatinStrict

def rho (E : Type*) [Fintype E] (p : ℕ) : ℝ :=
  960 * (Fintype.card E : ℝ) / width p

def delta (E : Type*) [Fintype E] (p : ℕ) : ℝ :=
  3 * root E / Real.sqrt (width p)

private theorem card_one (E : Type*) [Fintype E] [Nonempty E] :
    1 ≤ (Fintype.card E : ℝ) := by
  exact_mod_cast (show 1 ≤ Fintype.card E from Fintype.card_pos)

private theorem root_one (E : Type*) [Fintype E] : 1 ≤ root E := by
  unfold root
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

/-- The cutoff controls both the displacement and its size on the tent grid. -/
theorem profiles {E : Type*} [Fintype E] [Nonempty E] {p : ℕ} [Fact p.Prime]
    (h : cutoff E ≤ width p) :
    eps p * root E + rho E p ≤ delta E p ∧ delta E p ≤ 1 / (2 * root E ^ 2) := by
  have hd := wide p
  have hs := Real.sqrt_pos.mpr hd
  have hj := root_pos E
  have hc := card_one E
  have h3 : 0 ≤ root E ^ 3 := pow_nonneg hj.le _
  unfold cutoff at h
  have budget : 2 * scale (lipK E) (marginN E) ≤ Real.sqrt (width p) :=
    le_of_sq_le_sq (h.trans_eq (Real.sq_sqrt hd.le).symm) hs.le
  rw [scale, lipK, marginN] at budget
  have thin : 960 * (Fintype.card E : ℝ) ≤ Real.sqrt (width p) := by
    linarith only [budget, mul_nonneg (card_real_pos E).le h3]
  have room : 6 * root E ^ 3 ≤ Real.sqrt (width p) := by
    linarith only [budget, mul_le_mul_of_nonneg_right hc h3, h3, hc]
  have he : eps p ≤ 1 / Real.sqrt (width p) := by
    unfold eps
    exact one_div_le_one_div_of_le hs
      (Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, (mesh_bounds p).2⟩)
  have hr : rho E p ≤ 1 / Real.sqrt (width p) := by
    rw [rho, div_le_div_iff₀ hd hs, one_mul]
    exact (mul_le_mul_of_nonneg_right thin hs.le).trans_eq
      (by rw [← sq, Real.sq_sqrt hd.le])
  constructor
  · calc
      _ ≤ 1 / Real.sqrt (width p) * root E + 1 / Real.sqrt (width p) :=
        add_le_add (mul_le_mul_of_nonneg_right he hj.le) hr
      _ = (root E + 1) / Real.sqrt (width p) := by ring
      _ ≤ delta E p := by
        unfold delta
        exact div_le_div_of_nonneg_right (by linarith only [root_one E]) hs.le
  · rw [delta, div_le_div_iff₀ hs (by positivity), one_mul]
    linarith only [room]

/-- Prices for two thin strips and one local strip on the entire field. -/
theorem strips (E : Type*) [Fintype E] [Nonempty E] {p : ℕ} [Fact p.Prime]
    (hp : 5 ≤ p) :
    8 * ((p : ℝ) * rho E p + 1) ≤ 10000 * (Fintype.card E : ℝ) ∧
    4 * ((p : ℝ) * delta E p + 1) ≤ 16 * root E * Real.sqrt p := by
  have h : (5 : ℝ) ≤ p := by exact_mod_cast hp
  have hd := wide p
  constructor
  · have ratio : 4 * (p : ℝ) ≤ 5 * width p := by unfold width; linarith only [h]
    have hr : (p : ℝ) * rho E p ≤ 1200 * (Fintype.card E : ℝ) := by
      rw [rho, ← mul_div_assoc, div_le_iff₀ hd]
      linarith only [mul_le_mul_of_nonneg_right ratio (card_real_pos E).le]
    linarith only [hr, card_one E]
  · have hs := Real.sqrt_pos.mpr hd
    have ratio : 6 * Real.sqrt p ≤ 7 * Real.sqrt (width p) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p), Real.sq_sqrt hd.le, width]
      linarith only [h]
    have lower : 2 ≤ Real.sqrt p := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt (Nat.cast_nonneg p)]
      linarith only [h]
    have hj : 2 ≤ root E * Real.sqrt p :=
      lower.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (root_one E))
    have hz : root E * Real.sqrt p ^ 2 = root E * p := by
      rw [Real.sq_sqrt (Nat.cast_nonneg p)]
    have bound : 2 * ((p : ℝ) * delta E p) ≤ 7 * root E * Real.sqrt p := by
      rw [delta, ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hs]
      linarith only [hz, mul_le_mul_of_nonneg_right ratio
        (mul_nonneg (root_pos E).le (Real.sqrt_nonneg p))]
    linarith only [hj, bound]

end LatinStrict
end
