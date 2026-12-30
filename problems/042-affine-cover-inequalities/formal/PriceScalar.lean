import PriceDefs

namespace RealPrice

variable {s : ℕ} {x : ℝ}

private lemma weight_lt_one (v : Valid s x) : x < 1 := by
  have hs : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast v.1
  linarith only [hs, v.2.2.2]

lemma rate_nonneg (v : Valid s x) : 0 ≤ rate s x := by
  by_cases h3 : s = 3
  · simpa only [rate, ite_eq_left h3] using
      (le_max_left 0 ((47 * x - 19) / (12 * (1 - x))))
  by_cases h4 : s = 4
  · rw [rate, ite_eq_right h3, ite_eq_left h4]
    exact div_nonneg (by linarith only [v.2.2.1]) (by linarith only [weight_lt_one v])
  · simp [rate, h3, h4]

private lemma base_le_cost (v : Valid s x) : B s x ≤ C s x := by
  unfold C
  exact le_add_of_nonneg_right (mul_nonneg v.2.2.1.le (rate_nonneg v))

lemma small (v : Valid s x) (h : s ≤ 3) : 2 + 47*x/4 ≤ C s x := by
  have hs : (s : ℝ) ≤ 3 := by exact_mod_cast h
  have hp := mul_nonneg (sub_nonneg.mpr hs) v.2.2.1.le
  have hb := base_le_cost v
  unfold B at hb
  nlinarith only [hb, hp]

lemma two (v : Valid s x) (h : s ≤ 2) : 2 + 29*x/2 ≤ C s x := by
  have hs : (s : ℝ) ≤ 2 := by exact_mod_cast h
  have hp := mul_nonneg (sub_nonneg.mpr hs) v.2.2.1.le
  have hb := base_le_cost v
  unfold B at hb
  nlinarith only [hb, hp]

lemma one (v : Valid s x) (h : s = 1) : 2 + 69*x/4 ≤ C s x := by
  subst s
  have hb := base_le_cost v
  norm_num [B] at hb
  nlinarith only [hb]

lemma adjusted (v : Valid s x) : 3 / 2 + 47*x/4 ≤ C s x := by
  by_cases hs : s ≤ 3
  · linarith only [small v hs]
  have hs4 : 4 ≤ s := Nat.succ_le_of_lt (lt_of_not_ge hs)
  by_cases h4 : s = 4
  · subst s
    have hcap := v.2.2.2
    norm_num at hcap
    have hd : 0 < 4 * (1 - x) := by linarith only [hcap]
    have hdx : 1 - x ≠ 0 := ne_of_gt (by linarith only [hcap])
    have hc : C 4 x = 2 + 9*x + x * (9*x / (4*(1-x))) := by
      norm_num [C, B, rate]
    have he :
        (C 4 x - (3/2 + 47*x/4)) * (4*(1-x)) = (1-4*x)*(2-5*x) := by
      rw [hc]
      field_simp [hdx]
      ring
    have hp : 0 ≤ (1-4*x)*(2-5*x) :=
      mul_nonneg (by linarith only [hcap]) (by linarith only [hcap])
    refine le_of_not_gt ?_
    intro hn
    have hh := mul_neg_of_neg_of_pos (sub_neg.mpr hn) hd
    rw [he] at hh
    exact (not_lt_of_ge hp) hh
  · have h5 : s = 5 :=
      le_antisymm v.2.1 (Nat.succ_le_of_lt (lt_of_le_of_ne hs4 (Ne.symm h4)))
    subst s
    have hcap := v.2.2.2
    norm_num at hcap
    have hb := base_le_cost v
    norm_num [B] at hb
    nlinarith only [hb, hcap]

lemma basic (v : Valid s x) : 2 < C s x ∧ 16*x ≤ C s x := by
  have hb := base_le_cost v
  unfold B at hb
  constructor
  · have hs : (s : ℝ) ≤ 5 := by exact_mod_cast v.2.1
    have hp : 0 < (20 - 11 * (s : ℝ) / 4) * x :=
      mul_pos (by linarith only [hs]) v.2.2.1
    nlinarith only [hp, hb]
  · have hp : 0 ≤ (21 - 20*x - 4 * (s : ℝ)) * x :=
      mul_nonneg (by linarith only [v.2.2.2]) v.2.2.1.le
    nlinarith only [hb, hp, sq_nonneg (440*x - 167)]

lemma rate_identity (hr : 0 < rate s x) (v : Valid s x) :
    (s : ℝ)*(1-x)*rate s x = B s x - 21 + 19*(s : ℝ)/4 := by
  have hd : 1 - x ≠ 0 := ne_of_gt (by linarith only [weight_lt_one v])
  by_cases h3 : s = 3
  · subst s
    simp only [rate] at hr ⊢
    have hp : 0 < (47*x-19)/(12*(1-x)) := by
      apply lt_of_not_ge
      intro h
      rw [max_eq_left h] at hr
      exact (lt_irrefl 0) hr
    rw [max_eq_right hp.le]
    norm_num [B]
    field_simp [hd]
    ring
  by_cases h4 : s = 4
  · subst s
    simp only [rate, ite_eq_right h3]
    norm_num [B]
    field_simp [hd]
    ring
  · simp [rate, h3, h4] at hr

end RealPrice
