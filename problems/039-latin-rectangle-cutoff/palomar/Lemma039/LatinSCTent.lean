module

public import Lemma039.LatinTentBasis

@[expose] public section

open Finset LatinCalibration
noncomputable section
namespace LatinStrict

variable {E : Type*} [Fintype E] {J : ℝ}

def sites (J : ℝ) (i : E) : Finset ℝ :=
  {site J i + radius J, 1 - (site J i + radius J)}

theorem sites_two (J : ℝ) (i : E) : (sites J i).card ≤ 2 := by
  unfold sites
  exact (card_insert_le _ _).trans (by simp)

theorem basis_bounds (j : 0 < J) (size : (Fintype.card E : ℝ) ≤ J^2)
    (i : E) (t : ℝ) : 0 ≤ basis J i t ∧ basis J i t ≤ J := by
  have bound (x : ℝ) : 0 ≤ tri x (radius J) t ∧ tri x (radius J) t ≤ radius J := by
    unfold tri
    refine ⟨le_max_left _ _, max_le (radius_pos j).le ?_⟩
    linarith only [min_le_left (t-x) (x+2*radius J-t), min_le_right (t-x) (x+2*radius J-t)]
  have pair : 0 ≤ reflected (site J i) (radius J) t ∧
      reflected (site J i) (radius J) t ≤ radius J := by
    have right := (place j size i).2
    unfold reflected
    rcases le_total t (1/2 : ℝ) with ht | ht
    · have off : t ≤ 1 - site J i - 2 * radius J := by linarith only [ht, right]
      rw [tri_off (w := radius J) (Or.inl off), add_zero]
      exact bound _
    · rw [tri_off (Or.inr (right.trans ht)), zero_add]
      exact bound _
  unfold basis
  refine ⟨mul_nonneg (by positivity) pair.1, ?_⟩
  refine (mul_le_mul_of_nonneg_left pair.2 (by positivity : 0 ≤ 4*J^3)).trans ?_
  exact le_of_eq (by unfold radius; field_simp)

theorem basis_active (j : 0 < J) (i : E) (t : ℝ) (h : basis J i t ≠ 0) :
    ∃ a ∈ sites J i, |t-a| ≤ radius J := by
  have interior (x : ℝ) (e : tri x (radius J) t ≠ 0) :
      |t - (x + radius J)| ≤ radius J := by
    have lo : x < t := lt_of_not_ge fun ht => e (tri_off (Or.inl ht))
    have hi : t < x + 2*radius J := lt_of_not_ge fun ht => e (tri_off (Or.inr ht))
    exact abs_le.mpr ⟨by linarith only [lo], by linarith only [hi]⟩
  have hp : 0 < 4*J^3 := by positivity
  rw [basis, mul_ne_zero_iff, and_iff_right hp.ne', reflected] at h
  by_cases hl : tri (site J i) (radius J) t = 0
  · rw [hl, zero_add] at h
    refine ⟨1 - (site J i + radius J), by simp [sites], ?_⟩
    rw [show 1 - (site J i + radius J) = 1 - site J i - 2*radius J + radius J by ring]
    exact interior _ h
  · exact ⟨site J i + radius J, by simp [sites], interior _ hl⟩

end LatinStrict
end
