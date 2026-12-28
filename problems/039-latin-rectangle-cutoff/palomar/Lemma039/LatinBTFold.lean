module

public import Lemma039.LatinBTCore

@[expose] public section

open LatinPhase
noncomputable section
namespace LatinBetween

/-- The middle candidate receives half credit on either tie, including a triple tie. -/
def compareHalf (u v w : ℝ) : ℝ :=
  if w = u ∨ w = v then 1/2 else
  if (u < w ∧ w < v) ∨ (v < w ∧ w < u) then 1 else 0

def signedFold (u w : ℝ) : ℝ := saw (w+w) - saw (w+u) - saw (w-u)

private def side (u w : ℝ) : ℝ := if u < w then -1 else if w < u then 1 else 0

private theorem compare_side (u v w : ℝ) :
    compareHalf u v w = (1 - side u w * side v w)/2 := by
  by_cases au : w = u
  · subst u
    simp [compareHalf, side]
  by_cases av : w = v
  · subst v
    simp [compareHalf, side]
  rcases lt_or_gt_of_ne au with hu | hu <;> rcases lt_or_gt_of_ne av with hv | hv <;>
    norm_num [compareHalf, side, au, av, hu, hv, not_lt_of_ge hu.le, not_lt_of_ge hv.le]

private theorem signed_period {u w x y : ℝ} (hu : Period u x) (hw : Period w y) :
    signedFold u w = signedFold x y := by
  unfold signedFold
  rw [saw_period (hw.add hw), saw_period (hw.add hu), saw_period (hw.sub hu)]

private theorem saw_reflect (x : ℝ) : saw (-x) = -saw x := by
  unfold saw
  by_cases h : Int.fract x = 0
  · simp [Int.fract_neg_eq_zero.mpr h, h]
  · have h' := sub_ne_zero.mpr (Int.fract_lt_one x).ne'
    rw [Int.fract_neg h, ite_eq_right h', ite_eq_right h]
    ring

private theorem signed_left (u w : ℝ) : signedFold (-u) w = signedFold u w := by
  unfold signedFold
  rw [← sub_eq_add_neg, sub_neg_eq_add]
  ring

private theorem signed_right (u w : ℝ) : signedFold u (-w) = -signedFold u w := by
  unfold signedFold
  rw [show -w + -w = -(w+w) by ring, show -w + u = -(w-u) by ring,
    show -w - u = -(w+u) by ring, saw_reflect, saw_reflect, saw_reflect]
  ring

private theorem half_rep (u : ℝ) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 1/2 ∧ folded u = 2*x ∧ (Period u x ∨ Period u (-x)) := by
  rcases le_total (Int.fract u) (1 - Int.fract u) with h | h
  · exact ⟨Int.fract u, Int.fract_nonneg u, by linarith only [h],
      by rw [folded, min_eq_left h], Or.inl ⟨⌊u⌋, (Int.fract_add_floor u).symm⟩⟩
  · refine ⟨1 - Int.fract u, sub_nonneg.mpr (Int.fract_lt_one u).le, by linarith only [h],
      by rw [folded, min_eq_right h], Or.inr ⟨⌊u⌋ + 1, ?_⟩⟩
    rw [Int.cast_add, Int.cast_one]
    linarith only [Int.fract_add_floor u]

private theorem saw_inside {x : ℝ} (lo : 0 < x) (hi : x < 1) : saw x = 1 - 2*x := by
  rw [saw, Int.fract_eq_self.mpr ⟨lo.le, hi⟩, ite_eq_right lo.ne']

private theorem signed_half (u w : ℝ) (lo : 0 < w) (hi : w < 1/2) :
    signedFold u w = side (folded u) (2*w) := by
  obtain ⟨x, hx, hx', hf, hp⟩ := half_rep u
  have he : signedFold u w = signedFold x w := by
    rcases hp with h | h
    · exact signed_period h (Period.refl w)
    · rw [signed_period h (Period.refl w), signed_left]
  rw [he, hf, signedFold, saw_inside (x := w+w) (by linarith) (by linarith),
    saw_inside (x := w+x) (by linarith) (by linarith)]
  rcases lt_trichotomy x w with h | h | h
  · rw [saw_inside (x := w-x) (by linarith) (by linarith),
      side, ite_eq_left (show 2*x < 2*w by linarith)]
    ring
  · subst x
    simp [side, saw]
  · rw [← neg_sub x w, saw_reflect, saw_inside (x := x-w) (by linarith) (by linarith),
      side, ite_eq_right (show ¬ 2*x < 2*w by linarith), ite_eq_left (show 2*w < 2*x by linarith)]
    ring

/-- Off the two fold endpoints, reflecting the middle phase negates both factors. -/
theorem compare_formula (u v w : ℝ) (hw : Int.fract (w+w) ≠ 0) :
    compareHalf (folded u) (folded v) (folded w) =
      (1 - signedFold u w * signedFold v w)/2 := by
  obtain ⟨y, hy, hy', hf, hp⟩ := half_rep w
  have hn : Int.fract (y+y) ≠ 0 := by
    intro e
    apply hw
    rcases hp with h | h
    · obtain ⟨i, eq⟩ := h.add h
      rw [eq, Int.fract_add_intCast, e]
    · obtain ⟨i, eq⟩ := h.add h
      rw [eq, Int.fract_add_intCast, ← neg_add, Int.fract_neg_eq_zero.mpr e]
  have lo : 0 < y := lt_of_le_of_ne hy (by intro e; apply hn; simp [← e])
  have hi : y < 1/2 := lt_of_le_of_ne hy' (by
    intro e
    apply hn
    rw [show y+y = 1 by linarith only [e], Int.fract_one])
  rw [compare_side, hf, ← signed_half u y lo hi, ← signed_half v y lo hi]
  rcases hp with h | h
  · rw [signed_period (Period.refl u) h, signed_period (Period.refl v) h]
  · rw [signed_period (Period.refl u) h, signed_period (Period.refl v) h,
      signed_right, signed_right, neg_mul_neg]

end LatinBetween
end
