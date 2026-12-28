module

public import Lemma039.LatinTents

@[expose] public section

namespace LatinCalibration

theorem tri_lip (x w u v : ℝ) : |tri x w v - tri x w u| ≤ |v - u| := by
  have step (s t d : ℝ) (hd : 0 ≤ d) (h : s - t ≤ d) (k : t - s ≤ d) :
      tri x w s ≤ tri x w t + d := by
    have h₀ : 0 ≤ tri x w t := le_max_left 0 (min (t - x) (x + 2*w - t))
    have hm : min (t - x) (x + 2*w - t) ≤ tri x w t :=
      le_max_right 0 (min (t - x) (x + 2*w - t))
    change max 0 (min (s - x) (x + 2*w - s)) ≤ tri x w t + d
    apply max_le
    · exact add_nonneg h₀ hd
    · rcases le_total (t - x) (x + 2*w - t) with ht | ht
      · rw [min_eq_left ht] at hm
        exact (min_le_left (s - x) (x + 2*w - s)).trans (by linarith only [hm,h])
      · rw [min_eq_right ht] at hm
        exact (min_le_right (s - x) (x + 2*w - s)).trans (by linarith only [hm,k])
  have h := le_abs_self (v - u)
  have k : u - v ≤ |v - u| := by linarith only [neg_le_abs (v - u)]
  have h₀ := abs_nonneg (v - u)
  exact abs_le.mpr ⟨by linarith only [step u v _ h₀ k h],
    by linarith only [step v u _ h₀ h k]⟩

theorem tri_off {x w t : ℝ} (h : t ≤ x ∨ x + 2*w ≤ t) : tri x w t = 0 := by
  unfold tri
  apply max_eq_left
  rcases h with h | h
  · exact (min_le_left _ _).trans (sub_nonpos.mpr h)
  · exact (min_le_right _ _).trans (sub_nonpos.mpr h)

theorem reflected_ends {x w : ℝ} (hx : 0 ≤ x) (h1 : x + 2*w ≤ 1/2) :
    reflected x w 0 = 0 ∧ reflected x w 1 = 0 := by
  have l : 0 ≤ 1 - x - 2*w := by linarith only [h1]
  have r : x + 2*w ≤ 1 := by linarith only [h1]
  have r' : 1 - x - 2*w + 2*w ≤ 1 := by linarith only [hx]
  unfold reflected
  constructor
  · rw [tri_off (w := w) (Or.inl hx), tri_off (w := w) (Or.inl l), add_zero]
  · rw [tri_off (Or.inr r), tri_off (Or.inr r'), add_zero]

theorem reflected_sq {x w : ℝ} (h1 : x + 2*w ≤ 1/2)
    (t : ℝ) : reflected x w t ^ 2 = tri x w t ^ 2 + tri (1 - x - 2*w) w t ^ 2 := by
  unfold reflected
  rcases le_total t (1/2 : ℝ) with ht | ht
  · have h : t ≤ 1 - x - 2*w := by linarith only [h1,ht]
    simp [tri_off (w := w) (Or.inl h)]
  · simp [tri_off (Or.inr (h1.trans ht))]

private theorem tri_separated {x y w : ℝ} (h : x + 2*w ≤ y) (t : ℝ) :
    tri x w t * tri y w t = 0 := by
  rcases le_total t y with ht | ht
  · exact mul_eq_zero.mpr (Or.inr (tri_off (Or.inl ht)))
  · exact mul_eq_zero.mpr (Or.inl (tri_off (Or.inr (h.trans ht))))

private theorem reflected_separated {x y w : ℝ}
    (hx : x + 2*w ≤ 1/2) (hy : y + 2*w ≤ 1/2) (h : x + 2*w ≤ y) (t : ℝ) :
    reflected x w t * reflected y w t = 0 := by
  unfold reflected
  rcases le_total t (1/2 : ℝ) with ht | ht
  · have l : t ≤ 1 - x - 2*w := by linarith only [ht,hx]
    have r : t ≤ 1 - y - 2*w := by linarith only [ht,hy]
    rw [tri_off (w := w) (Or.inl l), tri_off (w := w) (Or.inl r), add_zero, add_zero]
    exact tri_separated h t
  · rw [tri_off (Or.inr (hx.trans ht)), tri_off (Or.inr (hy.trans ht)),
      zero_add, zero_add, mul_comm]
    exact tri_separated (by linarith only [h]) t

theorem reflected_off {w : ℝ} {i j : ℕ} (hw : 0 < w)
    (hi : basepoint w i + 2*w ≤ 1/2) (hj : basepoint w j + 2*w ≤ 1/2)
    (hne : i ≠ j) (t : ℝ) :
    reflected (basepoint w i) w t * reflected (basepoint w j) w t = 0 := by
  have step (a b : ℕ) (hab : a < b) : basepoint w a + 2*w ≤ basepoint w b := by
    have h : (a : ℝ) + 1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt hab
    simpa only [basepoint, mul_add, mul_one] using
      mul_le_mul_of_nonneg_left h (show 0 ≤ 2*w by linarith only [hw])
  rcases lt_or_gt_of_ne hne with h | h
  · exact reflected_separated hi hj (step i j h) t
  · rw [mul_comm]
    exact reflected_separated hj hi (step j i h) t

end LatinCalibration
