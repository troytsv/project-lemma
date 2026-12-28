module

public import Lemma039.LatinGrowthRatio
public import Lemma039.EulerDensity

@[expose] public section

open LatinSelect LatinPhase
noncomputable section
namespace LatinGrowth

/-- The seed is fixed before the prime. A positive gap allows one
    permanent seed below the requested ratio, independent of tolerance. -/
theorem seed (a η : ℝ) (he : 0 < η) :
    ∃ M : ℕ, 2 ≤ M ∧ cutoff < ratio M ∧ ratio M < 1 ∧ ratio M < cutoff + η ∧
      (cutoff < a → ratio M < a) := by
  let e := if cutoff < a then min η (a-cutoff) else η
  have eh : 0 < e := by
    unfold e
    split
    · exact lt_min he (sub_pos.mpr (by assumption))
    · exact he
  obtain ⟨M,hM,_,_,lt,x,y⟩ := select_modulus 1 (by decide) 1 e eh
  rw [Nat.cast_pow] at x y
  have mp : 0 < M := by omega
  have u : e ≤ η := by
    unfold e
    split
    · exact min_le_left _ _
    · exact le_rfl
  refine ⟨M,hM,x,?_,lt_of_lt_of_le y (by linarith only [u]),?_⟩
  · exact (div_lt_one (by positivity : 0 < (M:ℝ)^2)).mpr (by exact_mod_cast lt)
  · intro ha
    have v : e ≤ a-cutoff := by
      rw [show e = min η (a-cutoff) from ite_eq_left ha]
      exact min_le_right _ _
    unfold ratio
    linarith only [y,v]

theorem seed_half {M : ℕ} (h : cutoff < ratio M) :
    1/2 < ratio M := cutoff_between.1.trans h

end LatinGrowth
end
