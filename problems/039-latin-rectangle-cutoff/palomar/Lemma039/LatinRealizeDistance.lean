module

public import Lemma039.LatinRealizeMid

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinRealize
variable {n : ℕ}

def coinGap (f : Fin n → ℝ) (x y : Fin n) : ℝ :=
  (gap (layout f false) x y + gap (layout f true) x y)/2

theorem strict_gap {f : Fin n → ℝ} {x y : Fin n} (h : f x < f y) :
    coinGap f x y = |mass f x-mass f y| := by
  have hl (c : Bool) : pos (layout f c) x < pos (layout f c) y := by
    have he : (layout f c x).val < (layout f c y).val := layout_lt c h
    unfold pos
    exact add_lt_add_left (by exact_mod_cast he : ((layout f c x).val:ℝ) < (layout f c y).val) _
  have hy := pos_sum f y
  have hx := pos_sum f x
  have hxy : mass f x < mass f y := by linarith only [hx,hy,hl true,hl false]
  rw [coinGap, gap, gap, abs_sub_comm _ (mass f y),
    abs_of_pos (sub_pos.mpr hxy), abs_of_neg (sub_neg.mpr (hl false)),
    abs_of_neg (sub_neg.mpr (hl true))]
  linarith only [hx,hy]

theorem unequal_gap {f : Fin n → ℝ} {x y : Fin n} (h : f x ≠ f y) :
    coinGap f x y = |mass f x-mass f y| := by
  rcases h.lt_or_gt with h|h
  · exact strict_gap h
  · rw [abs_sub_comm, ← strict_gap h]
    unfold coinGap gap
    rw [abs_sub_comm (pos (layout f false) x), abs_sub_comm (pos (layout f true) x)]


theorem equal_mass {f : Fin n → ℝ} {x y : Fin n} (h : f x = f y) : mass f x = mass f y := by
  simp only [mass,h]

theorem tied_bound {f : Fin n → ℝ} {x y : Fin n} {L : ℝ}
    (ht : ∀ z, tieSize f z ≤ L) (h : f x = f y) (c : Bool) : gap (layout f c) x y ≤ L := by
  have hu := pos_bound f c x
  have hv := pos_bound f c y
  rw [← equal_mass h] at hv
  rw [gap]
  have ha := abs_sub_le (pos (layout f c) x) (mass f x) (pos (layout f c) y)
  rw [abs_sub_comm (mass f x)] at ha
  linarith only [ha,hu,hv,ht x,ht y]

theorem gap_tax (f : Fin n → ℝ) {L : ℝ} (ht : ∀ z, tieSize f z ≤ L) (x y : Fin n) :
    |coinGap f x y - (|mass f x-mass f y|)| ≤ if f y = f x then L else 0 := by
  by_cases h : f y = f x
  · rw [ite_eq_left h,equal_mass h,sub_self,abs_zero,sub_zero,coinGap]
    have hn : 0 ≤ gap (layout f false) x y := abs_nonneg _
    have hn' : 0 ≤ gap (layout f true) x y := abs_nonneg _
    rw [abs_of_nonneg (by positivity : 0 ≤ (gap (layout f false) x y + gap (layout f true) x y)/2)]
    linarith only [tied_bound ht h.symm true, tied_bound ht h.symm false]
  · rw [ite_eq_right h, unequal_gap (Ne.symm h), sub_self, abs_zero]

theorem nearby (f : Fin n → ℝ) (c : Bool) (x : Fin n) {D Z : ℝ}
    (h : |mass f x - Z| + (tieSize f x - 1)/2 ≤ D) : |pos (layout f c) x - Z| ≤ D := by
  linarith only [h,pos_bound f c x,abs_sub_le (pos (layout f c) x) (mass f x) Z]

end LatinRealize
