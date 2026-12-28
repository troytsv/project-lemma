module

public import Lemma039.LatinDiscBand

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinDisc

def radius (l d : ℝ) := 2*l + 2*d
def slip (l A d : ℝ) := l * radius A d + 2*d

def Amplitude (F : ℝ → ℝ) (A : ℝ) : Prop := ∀ u, 0 ≤ u → u ≤ 1 → |F u| ≤ A

theorem amp_nn {F : ℝ → ℝ} {A : ℝ} (h : Amplitude F A) : 0 ≤ A :=
  (abs_nonneg _).trans (h 0 le_rfl zero_le_one)

theorem amp_score {F : ℝ → ℝ} {A : ℝ} (h : Amplitude F A) {p : ℕ} (x : ℝ) (s : ZMod p) :
    |F (score x s)| ≤ A := h _ (folded_bounds _).1 (folded_bounds _).2

theorem radius_nn {l d : ℝ} (hl : 0 ≤ l) (hd : 0 ≤ d) : 0 ≤ radius l d := by
  unfold radius
  positivity

theorem slip_nn {l A d : ℝ} (hl : 0 ≤ l) (hA : 0 ≤ A) (hd : 0 ≤ d) : 0 ≤ slip l A d :=
  add_nonneg (mul_nonneg hl (radius_nn hA hd)) (by positivity)

theorem off_strip {v a b r : ℝ} (ha : |a| ≤ r) (hb : |b| ≤ r) (h : r < |v|) :
    |v+a| - |v+b| = (a-b)*sg v := by
  rcases le_or_gt 0 v with hv|hv
  · rw [abs_of_nonneg hv] at h
    rw [sg_pos (lt_of_le_of_lt ((abs_nonneg _).trans ha) h),
      abs_of_nonneg (by linarith only [h, (abs_le.mp ha).1] : 0 ≤ v+a),
      abs_of_nonneg (by linarith only [h, (abs_le.mp hb).1] : 0 ≤ v+b)]
    ring
  · rw [abs_of_neg hv] at h
    rw [sg_neg hv, abs_of_nonpos (by linarith only [h, (abs_le.mp ha).2] : v+a ≤ 0),
      abs_of_nonpos (by linarith only [h, (abs_le.mp hb).2] : v+b ≤ 0)]
    ring

theorem abs_switch (v a b : ℝ) :
    abs (|v+a| - |v+b| - (a-b)*sg v) ≤ 2*|a-b| := by
  have h := abs_abs_sub_abs_le (v+a) (v+b)
  rw [add_sub_add_left_eq_sub] at h
  refine (abs_sub _ _).trans ?_
  rw [two_mul, abs_mul]
  exact add_le_add h (mul_le_of_le_one_right (abs_nonneg _) (sg_bound v))

variable {p : ℕ}

def closeRank (x : ℝ) (F : ℝ → ℝ) (z : ZMod p → ℝ) (s : ZMod p) :=
  score x s - F (score x s) + z s

def change (x y : ℝ) (X Y : ZMod p → ℝ) (s t : ZMod p) :=
  |X s-Y t| - raw x y s t

def center (x : ℝ) (F G : ℝ → ℝ) (s : ZMod p) := G (score x s) - F (score x s)

def drift (x y : ℝ) (G : ℝ → ℝ) (s t : ZMod p) := G (score y t)-G (score x s)

def errorSign (x y : ℝ) (s t : ZMod p) := sg (gap x y s t)

def model (x y : ℝ) (F G : ℝ → ℝ) (z w : ZMod p → ℝ) (s t : ZMod p) :=
  (shifted x y (center x F G) s t + drift x y G s t * errorSign x y s t) +
    (z s * errorSign x y s t - w t * errorSign x y s t)

def residue (x y : ℝ) (F G : ℝ → ℝ) (z w : ZMod p → ℝ) (s t : ZMod p) :=
  change x y (closeRank x F z) (closeRank y G w) s t - model x y F G z w s t

variable {F G : ℝ → ℝ} {z w : ZMod p → ℝ} {l d A : ℝ}

theorem diff_close (x y : ℝ) (F G : ℝ → ℝ) (z w : ZMod p → ℝ) (s t : ZMod p) :
    closeRank x F z s - closeRank y G w t =
    gap x y s t + (G (score y t)-F (score x s) + (z s-w t)) := by
  unfold closeRank gap
  ring

theorem act_bound (x y : ℝ) (hf : Amplitude F A) (hg : Amplitude G A)
    (hz : ∀ s, |z s| ≤ d) (hw : ∀ s, |w s| ≤ d) (s t : ZMod p) :
    |G (score y t)-F (score x s) + (z s-w t)| ≤ radius A d := by
  rw [radius, two_mul, two_mul]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add (amp_score hg y t) (amp_score hf x s)))
    ((abs_sub _ _).trans (add_le_add (hz s) (hw t))))

theorem change_bound (x y : ℝ) (hf : Amplitude F A) (hg : Amplitude G A)
    (hz : ∀ s, |z s| ≤ d) (hw : ∀ s, |w s| ≤ d) (s t : ZMod p) :
    |change x y (closeRank x F z) (closeRank y G w) s t| ≤ radius A d := by
  rw [change, diff_close]
  change abs (|gap x y s t + _| - |gap x y s t|) ≤ _
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [add_sub_cancel_left]
  exact act_bound x y hf hg hz hw s t

theorem residue_bound (x y : ℝ) (hf : Amplitude F A) (hg : Amplitude G A)
    (hLip : Controlled G l)
    (hz : ∀ s, |z s| ≤ d) (hw : ∀ s, |w s| ≤ d) (s t : ZMod p) :
    |residue x y F G z w s t| ≤ (2*slip l A d) * band x y (radius A d) s t := by
  let a := G (score y t)-F (score x s)+(z s-w t)
  let b := center x F G s
  let v := gap x y s t
  have hd := (abs_nonneg _).trans (hz s)
  have ha : |a| ≤ radius A d := act_bound x y hf hg hz hw s t
  have hb : |b| ≤ radius A d := by
    rw [radius, two_mul]
    exact ((abs_sub _ _).trans (add_le_add (amp_score hg x s) (amp_score hf x s))).trans
      (le_add_of_nonneg_right (by positivity))
  have he : residue x y F G z w s t = |v+a| - |v+b| - (a-b)*sg v := by
    rw [residue, change, diff_close, model, shifted, raw]
    dsimp only [a,b,v,errorSign,drift,center,gap]
    ring
  rw [he, band]
  split
  · rename_i h
    rw [mul_one]
    refine (abs_switch _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have eq : a-b = (G (score y t)-G (score x s))+(z s-w t) := by
      dsimp only [a,b,center]
      ring
    rw [eq, slip, two_mul d]
    have ht := score_lip hLip y x t s
    rw [gap, abs_sub_comm (score y t) (score x s)] at ht
    exact (abs_add_le _ _).trans (add_le_add
      (ht.trans (mul_le_mul_of_nonneg_left h (controlled_nn hLip)))
      ((abs_sub _ _).trans (add_le_add (hz s) (hw t))))
  · rename_i h
    rw [off_strip ha hb (not_le.mp h), sub_self, abs_zero, mul_zero]

end LatinDisc
