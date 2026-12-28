import Labels

open Finset LatinPhase
noncomputable section
namespace LatinRef

private theorem five_star :
    LatinPhase.star 5 = ({1, 2, 3, 4} : Finset (ZMod 5)) := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro j hj
    apply LatinPhase.mem_star.mpr
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl <;> decide
  · rw [LatinPhase.card_star]
    decide

theorem five_transversal : Transversal ({1, 2} : Finset (ZMod 5)) := by
  constructor
  · decide
  · intro j hj
    have h := LatinPhase.mem_star.mpr hj
    rw [five_star] at h
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide

/-- Count at the closed cut for the symbol with field coordinate 1. -/
def fiveHits (A : Finset (ZMod 5)) (u : ℝ) : ℕ :=
  (A.filter (fun j => score u (j * 1) ≤ 1/2)).card

private theorem five_fold (j : ZMod 5) (r : ℝ) (z : ℤ)
    (h : arg j + 1/3 = r + z) (hr : 0 ≤ r ∧ r < 1) :
    score (1/3) j = 2 * min r (1-r) := by
  rw [score, h, folded_add_int, folded, Int.fract_eq_self.mpr hr]

private theorem five_reverse (j : ZMod 5) :
    score (-(1/3)) j = score (1/3) (-j) := by
  rw [score, score, ← ((arg_neg j).add (Period.refl (1/3))).folded_eq,
    show -arg j + 1/3 = -(arg j + -(1/3)) by ring, folded_neg]

/-- Separate halving gives one hit for each sign. The chosen representatives
    give all their hits to the negative phase. -/
theorem five_counts :
    fiveHits {1, 2} (1/3) = 0 ∧ fiveHits {1, 2} (-(1/3)) = 2 ∧
    fiveHits (LatinPhase.star 5) (1/3) = 2 ∧
    fiveHits (LatinPhase.star 5) (-(1/3)) = 2 := by
  have a : ¬ score (1/3) (1 : ZMod 5) ≤ 1/2 := by
    rw [five_fold 1 (8/15) 0
      (by rw [arg, show (1 : ZMod 5).val = 1 by decide]; norm_num) (by norm_num),
      min_eq_right (show 1 - (8/15 : ℝ) ≤ 8/15 by norm_num)]
    norm_num
  have b : ¬ score (1/3) (2 : ZMod 5) ≤ 1/2 := by
    rw [five_fold 2 (11/15) 0
      (by rw [arg, show (2 : ZMod 5).val = 2 by decide]; norm_num) (by norm_num),
      min_eq_right (show 1 - (11/15 : ℝ) ≤ 11/15 by norm_num)]
    norm_num
  have c : score (1/3) (3 : ZMod 5) ≤ 1/2 := by
    rw [five_fold 3 (14/15) 0
      (by rw [arg, show (3 : ZMod 5).val = 3 by decide]; norm_num) (by norm_num),
      min_eq_right (show 1 - (14/15 : ℝ) ≤ 14/15 by norm_num)]
    norm_num
  have d : score (1/3) (4 : ZMod 5) ≤ 1/2 := by
    rw [five_fold 4 (2/15) 1
      (by rw [arg, show (4 : ZMod 5).val = 4 by decide]; norm_num) (by norm_num),
      min_eq_left (show (2/15 : ℝ) ≤ 1 - 2/15 by norm_num)]
    norm_num
  have ha : score (-(1/3)) (1 : ZMod 5) ≤ 1/2 := by
    rw [five_reverse, show -(1 : ZMod 5) = 4 by decide]
    exact d
  have hb : score (-(1/3)) (2 : ZMod 5) ≤ 1/2 := by
    rw [five_reverse, show -(2 : ZMod 5) = 3 by decide]
    exact c
  have hc : ¬ score (-(1/3)) (3 : ZMod 5) ≤ 1/2 := by
    rw [five_reverse, show -(3 : ZMod 5) = 2 by decide]
    exact b
  have hd : ¬ score (-(1/3)) (4 : ZMod 5) ≤ 1/2 := by
    rw [five_reverse, show -(4 : ZMod 5) = 1 by decide]
    exact a
  have small : ({1, 2} : Finset (ZMod 5)) = insert 1 (insert 2 ∅) := by decide
  have large : LatinPhase.star 5 = insert 1 (insert 2 (insert 3 (insert 4 ∅))) := by
    rw [five_star]
    decide
  rw [small, large]
  simp only [fiveHits, mul_one, filter_insert, filter_empty,
    a, b, c, d, ha, hb, hc, hd, ite_true, ite_false]
  decide

theorem five_halving_fails :
    2 * fiveHits {1, 2} (1/3) ≠ fiveHits (LatinPhase.star 5) (1/3) ∧
    2 * fiveHits {1, 2} (-(1/3)) ≠ fiveHits (LatinPhase.star 5) (-(1/3)) ∧
    2 * (fiveHits {1, 2} (1/3) + fiveHits {1, 2} (-(1/3))) =
      fiveHits (LatinPhase.star 5) (1/3) + fiveHits (LatinPhase.star 5) (-(1/3)) := by
  obtain ⟨a, b, c, d⟩ := five_counts
  rw [a, b, c, d]
  decide

theorem eighth_slack :
    (7 : ℝ) - 1 < 7 * (1 - 1/8) ∧ (8 : ℝ) * (1 - 1/8) = 8 - 1 := by
  norm_num

end LatinRef
end
