module

public import Lemma039.SelectionSpec
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Order.LiminfLimsup

@[expose] public section

open Filter LatinRectangle
noncomputable section
namespace LatinSelect

/-- Only scores of actual eligible rectangles at this width enter the infimum. -/
def rangeVal (a : ℝ) (n : ℕ) : ℝ :=
  sInf {x : ℝ | ∃ k : ℕ, 2 ≤ k ∧ (k : ℝ) ≤ a * n ∧
    ∃ L : Rectangle k n, score L = x}

def rangeConstant (a : ℝ) : ℝ :=
  liminf (rangeVal a) atTop

theorem rangeVal_nonneg (a : ℝ) (n : ℕ) : 0 ≤ rangeVal a n := by
  unfold rangeVal
  apply Real.sInf_nonneg
  rintro _ ⟨_, _, _, L, rfl⟩
  exact score_nonneg L

theorem rangeConstant_nonneg (a : ℝ) : 0 ≤ rangeConstant a := by
  rw [rangeConstant, liminf_eq]
  exact Real.sSup_nonneg' ⟨0, Eventually.of_forall (rangeVal_nonneg a), le_rfl⟩

variable {a U L₀ : ℝ}

theorem rangeVal_le_score {k n : ℕ} (hk : 2 ≤ k) (ha : (k : ℝ) ≤ a * n)
    (L : Rectangle k n) : rangeVal a n ≤ score L := by
  unfold rangeVal
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨_, _, _, R, rfl⟩
    exact score_nonneg R
  · exact ⟨k, hk, ha, L, rfl⟩

/-- The same cofinal witnesses bound every eventual lower bound, so the
real supremum in the liminf is bounded even without an all-width upper estimate. -/
private theorem bound_of_witnesses
    (hu : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n k : ℕ, N ≤ n ∧ 2 ≤ k ∧
      (k : ℝ) ≤ a * n ∧ ∃ L : Rectangle k n, score L ≤ U + ε)
    (b : ℝ) (hb : ∀ᶠ n in atTop, b ≤ rangeVal a n) : b ≤ U := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hb
  apply le_of_forall_sub_le
  intro ε hε
  obtain ⟨n, k, hn, hk, ha, L, hL⟩ := hu ε hε N
  exact sub_le_iff_le_add.2 ((hN n hn).trans ((rangeVal_le_score hk ha L).trans hL))

theorem rangeConstant_le
    (hu : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n k : ℕ, N ≤ n ∧ 2 ≤ k ∧
      (k : ℝ) ≤ a * n ∧ ∃ L : Rectangle k n, score L ≤ U + ε) :
    rangeConstant a ≤ U := by
  rw [rangeConstant, liminf_eq]
  exact csSup_le ⟨0, Eventually.of_forall (rangeVal_nonneg a)⟩ (bound_of_witnesses hu)

/-- The eventual feasibility hypothesis prevents an empty infimum from
masquerading as a zero score at arbitrarily large widths. -/
theorem le_rangeConstant
    (hu : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n k : ℕ, N ≤ n ∧ 2 ≤ k ∧
      (k : ℝ) ≤ a * n ∧ ∃ L : Rectangle k n, score L ≤ U + ε)
    (hex : ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, 2 ≤ k ∧ (k : ℝ) ≤ a * n ∧
      Nonempty (Rectangle k n))
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 2 ≤ k →
      (k : ℝ) ≤ a * n → ∀ L : Rectangle k n, L₀ - ε ≤ score L) :
    L₀ ≤ rangeConstant a := by
  rw [rangeConstant, liminf_eq]
  apply le_of_forall_sub_le
  intro ε hε
  refine le_csSup ⟨U, ?_⟩ ?_
  · intro b hb
    exact bound_of_witnesses hu b hb
  change ∀ᶠ n in atTop, L₀ - ε ≤ rangeVal a n
  refine (hex.and (hl ε hε)).mono ?_
  rintro n ⟨⟨k, hk, ha, ⟨L⟩⟩, h⟩
  unfold rangeVal
  apply le_csInf
  · exact ⟨score L, k, hk, ha, L, rfl⟩
  · rintro _ ⟨j, hj, hjn, R, rfl⟩
    exact h j hj hjn R

end LatinSelect
end
