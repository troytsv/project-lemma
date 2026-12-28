module

public import Lemma039.FoldLaw
public import Lemma039.Angles

@[expose] public section

open LatinPhase
noncomputable section
namespace LatinDisc

/-- The open positive half-period, clipped at both ends by the level. -/
def flag (u x : ℝ) : ℝ :=
  if u/4 < Int.fract x ∧ Int.fract x < 1/2-u/4 then 1 else 0

private theorem fold_unit {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1) :
    folded x = 2 * min x (1-x) := by
  unfold folded
  rcases h.eq_or_lt with rfl | ht
  · rw [Int.fract_one, sub_zero, sub_self, min_comm]
  · rw [Int.fract_eq_self.mpr ⟨hx, ht⟩]

private theorem gap_ordered {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1/2) :
    folded (x+y) - folded (x-y) = min (folded (2*x)) (folded (2*y)) := by
  rw [← folded_neg (x-y), neg_sub,
      fold_unit (x := x+y) (by linarith) (by linarith),
      fold_unit (x := y-x) (by linarith) (by linarith),
      min_eq_left (show y-x ≤ 1-(y-x) by linarith),
      fold_unit (x := 2*x) (by linarith) (by linarith),
      fold_unit (x := 2*y) (by linarith) (by linarith)]
  rcases le_total (x+y) (1-(x+y)) with h | h
  · have hm : 2*x ≤ min (2*y) (1-2*y) := le_min (by linarith) (by linarith)
    rw [min_eq_left h, min_eq_left (show 2*x ≤ 1-2*x by linarith),
        min_eq_left (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2))]
    ring
  · have hm : 1-2*y ≤ min (2*x) (1-2*x) := le_min (by linarith) (by linarith)
    rw [min_eq_right h, min_eq_right (show 1-2*y ≤ 2*y by linarith),
        min_eq_right (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2))]
    ring

private theorem representative (x : ℝ) : Period x (Int.fract x) :=
  ⟨⌊x⌋, (Int.fract_add_floor x).symm⟩

private theorem gap_half {x y : ℝ} (hx : Int.fract x ≤ 1/2) (hy : Int.fract y ≤ 1/2) :
    folded (x+y) - folded (x-y) = min (folded (2*x)) (folded (2*y)) := by
  have px := representative x
  have py := representative y
  rw [(px.add py).folded_eq, (px.sub py).folded_eq, px.twice.folded_eq, py.twice.folded_eq]
  rcases le_total (Int.fract x) (Int.fract y) with h | h
  · exact gap_ordered (Int.fract_nonneg x) h hy
  · rw [add_comm (Int.fract x), ← folded_neg (Int.fract x - Int.fract y), neg_sub, min_comm]
    exact gap_ordered (Int.fract_nonneg y) h hx

private theorem flip_half {x : ℝ} (h : ¬ Int.fract x ≤ 1/2) : Int.fract (-x) ≤ 1/2 := by
  have hx : 1/2 < Int.fract x := lt_of_not_ge h
  have hn : Int.fract x ≠ 0 := ne_of_gt (lt_trans (by norm_num) hx)
  rw [Int.fract_neg hn]
  linarith only [hx]

private theorem gap_reflect (x y : ℝ) :
    folded (-x + -y) - folded (-x - -y) = folded (x+y) - folded (x-y) := by
  rw [show -x + -y = -(x+y) by ring, show -x - -y = -(x-y) by ring, folded_neg, folded_neg]

private theorem gap_abs_half {x : ℝ} (hx : Int.fract x ≤ 1/2) (y : ℝ) :
    |folded (x+y) - folded (x-y)| = min (folded (2*x)) (folded (2*y)) := by
  have hm := le_min (folded_bounds (2*x)).1 (folded_bounds (2*y)).1
  by_cases hy : Int.fract y ≤ 1/2
  · rw [gap_half hx hy, abs_of_nonneg hm]
  · have h := gap_half hx (flip_half hy)
    rw [← sub_eq_add_neg, sub_neg_eq_add, mul_neg, folded_neg] at h
    rw [abs_sub_comm, h, abs_of_nonneg hm]

/-- The magnitude depends only on the distance of the two doubled phases to zero. -/
theorem gap_abs (x y : ℝ) :
    |folded (x+y) - folded (x-y)| = min (folded (2*x)) (folded (2*y)) := by
  by_cases hx : Int.fract x ≤ 1/2
  · exact gap_abs_half hx y
  · have h := gap_abs_half (flip_half hx) (-y)
    rw [gap_reflect, mul_neg, mul_neg, folded_neg, folded_neg] at h
    exact h

private theorem flag_half (u : ℝ) {x : ℝ} (hx : Int.fract x ≤ 1/2) :
    flag u x = if u < folded (2*x) then 1 else 0 := by
  have hn := Int.fract_nonneg x
  rw [flag, (representative x).twice.folded_eq,
      fold_unit (x := 2*Int.fract x) (by linarith) (by linarith)]
  have h : u/4 < Int.fract x ∧ Int.fract x < 1/2-u/4 ↔
      u/2 < min (2*Int.fract x) (1-2*Int.fract x) := by
    rw [lt_min_iff]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  simp only [h, div_lt_iff₀' (by norm_num : (0:ℝ) < 2)]

private theorem flag_other {u x : ℝ} (hu : 0 ≤ u) (hx : Int.fract x ≤ 1/2) :
    flag u (-x) = 0 := by
  unfold flag
  apply ite_eq_right
  rintro ⟨hl,hr⟩
  by_cases h : Int.fract x = 0
  · rw [Int.fract_neg_eq_zero.mpr h] at hl
    linarith only [hu,hl]
  · rw [Int.fract_neg h] at hr
    linarith only [hu,hx,hr]

private theorem gap_level_half {u x : ℝ} (hu : 0 ≤ u) (hx : Int.fract x ≤ 1/2) (y : ℝ) :
    (if u < folded (x+y) - folded (x-y) then (1:ℝ) else 0) =
      flag u x * flag u y + flag u (-x) * flag u (-y) := by
  rw [flag_other hu hx, zero_mul, add_zero]
  by_cases hy : Int.fract y ≤ 1/2
  · simp only [gap_half hx hy, lt_min_iff, flag_half u hx, flag_half u hy]
    by_cases h : u < folded (2*x) <;> simp [h]
  · have hny := flip_half hy
    have hf := flag_other hu hny
    rw [neg_neg] at hf
    have h := gap_half hx hny
    rw [← sub_eq_add_neg, sub_neg_eq_add] at h
    have hm := le_min (folded_bounds (2*x)).1 (folded_bounds (2*(-y))).1
    have hn : ¬ u < folded (x+y) - folded (x-y) := by linarith only [h,hm,hu]
    rw [ite_eq_right hn, hf, mul_zero]

/-- The upper level set is a disjoint union of two open products, including at level zero. -/
theorem gap_level {u : ℝ} (hu : 0 ≤ u) (x y : ℝ) :
    (if u < folded (x+y) - folded (x-y) then (1:ℝ) else 0) =
      flag u x * flag u y + flag u (-x) * flag u (-y) := by
  by_cases hx : Int.fract x ≤ 1/2
  · exact gap_level_half hu hx y
  · have h := gap_level_half hu (flip_half hx) (-y)
    rw [gap_reflect, neg_neg, neg_neg, add_comm (flag u (-x) * flag u (-y))] at h
    exact h

end LatinDisc
end
