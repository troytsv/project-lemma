import LatinDiscJoin

open Finset LatinPhase
noncomputable section
namespace LatinDisc

variable {p : ℕ} {A B : ℝ}

/-- A is the amplitude of the leading profile, B its Lipschitz bound.
    The arbitrary rank error may be as large as A*B/(p-1). -/
theorem scaled_radius (hp : 5 ≤ p) (hA : 1 ≤ A) (hB : B ≤ Real.sqrt (width p)) :
    radius (epsilon p*A) (A*B/width p) ≤ 4*A/Real.sqrt (width p) := by
  obtain ⟨hd,ht,_⟩ := rate_terms hp
  have hd0 := zero_lt_one.trans_le hd
  have ht0 := zero_lt_one.trans_le ht
  have ha := zero_lt_one.trans_le hA
  have hz : A*B/width p ≤ A/Real.sqrt (width p) := by
    apply (div_le_div_iff₀ hd0 ht0).mpr
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hB ht0.le).trans_eq (Real.mul_self_sqrt hd0.le)) ha.le
  have he := mul_le_mul_of_nonneg_right (epsilon_size hp).2 ha.le
  rw [radius]
  rw [div_mul_eq_mul_div, one_mul] at he
  rw [mul_div_assoc 4]
  linarith only [he,hz]

theorem scaled_small (hp : 5 ≤ p) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hs : B ≤ Real.sqrt (width p)) :
    smallPrice p (epsilon p*B) (epsilon p*A) (A*B/width p) ≤
      720*A^2*B/(width p*Real.sqrt (width p)) := by
  obtain ⟨hd,ht,htr,hp',_⟩ := rate_terms hp
  have hd0 := zero_lt_one.trans_le hd
  have ht0 := zero_lt_one.trans_le ht
  have ha := zero_lt_one.trans_le hA
  have hb := zero_lt_one.trans_le hB
  have he := (epsilon_size hp).1
  have hu := scaled_radius hp hA hs
  have hl : epsilon p * B ≤ B / Real.sqrt (width p) :=
    (mul_le_mul_of_nonneg_right (epsilon_size hp).2 hb.le).trans_eq (by ring)
  have hq : 0 ≤ radius (epsilon p*A) (A*B/width p) := radius_nn (by positivity) (by positivity)
  have hr := mul_le_mul hl hu hq (show 0 ≤ B/Real.sqrt (width p) by positivity)
  rw [div_mul_div_comm, ← sq (Real.sqrt _), Real.sq_sqrt hd0.le] at hr
  have hu' : slip (epsilon p*B) (epsilon p*A) (A*B/width p) ≤ 6*A*B/width p := by
    rw [slip]
    exact (add_le_add hr le_rfl).trans_eq (by ring)
  have hz := div_le_div₀ ha.le hA ht0 (htr.trans hp')
  have h : radius (epsilon p*A) (A*B/width p)+1/(p:ℝ) ≤ 5*A/Real.sqrt (width p) :=
    (add_le_add hu hz).trans_eq (by ring)
  rw [smallPrice]
  refine (mul_le_mul
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu' (by norm_num : (0:ℝ) ≤ 2))
      (by norm_num : (0:ℝ) ≤ 12)) h (by positivity) (by positivity)).trans_eq ?_
  field_simp
  ring

theorem scaled_price (hp : 5 ≤ p) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hs : B ≤ Real.sqrt (width p)) :
    priceWith p (epsilon p*B) (epsilon p*A) (A*B/width p) ≤
      7000*A^2*B*(levels p)^3/(width p*Real.sqrt (width p)) := by
  obtain ⟨hd,ht,_,hb',_⟩ := rate_terms hp
  have ht0 := zero_lt_one.trans_le ht
  have hd0 := zero_lt_one.trans_le hd
  have ha := zero_lt_one.trans_le hA
  have hb := zero_lt_one.trans_le hB
  have he := (epsilon_size hp).1
  have ha' : A ≤ A*B := le_mul_of_one_le_right ha.le hB
  have hb'' : B ≤ A*B := le_mul_of_one_le_left hb.le hA
  have hl : epsilon p*B ≤ A*B/Real.sqrt (width p) :=
    ((mul_le_mul_of_nonneg_right (epsilon_size hp).2 hb.le).trans_eq
      (show 1 / Real.sqrt (width p) * B = B / Real.sqrt (width p) by ring)).trans
      (div_le_div_of_nonneg_right hb'' ht0.le)
  have h1 := leading_rate hp (hA.trans ha') (by positivity) hl
  have h2 := scaled_small hp hA hB hs
  have h3 : 6*radius (epsilon p*A) (A*B/width p)/(p:ℝ) ≤
      24*A/(width p*Real.sqrt (width p)) := by
    have hu := mul_le_mul_of_nonneg_left (scaled_radius hp hA hs) (by norm_num : (0:ℝ) ≤ 6)
    refine (div_le_div₀ (by positivity) hu hd0 hb').trans_eq ?_
    rw [← mul_div_assoc, div_div]
    ring
  have hL : 1 ≤ levels p := le_trans (by norm_num) (levels_ge p)
  have h4 : A*B ≤ A^2*B :=
    mul_le_mul_of_nonneg_right (by nlinarith only [hA]) hb.le
  have h5 : 1 ≤ levels p^3 := one_le_pow₀ hL
  have h6 := le_mul_of_one_le_right (show 0 ≤ A^2*B by positivity) h5
  have h7 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ levels p ^ 3 by positivity)
  rw [priceWith]
  refine (add_le_add (add_le_add h1 h2) h3).trans ?_
  rw [← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [ha,ha',h4,h6,h7]

end LatinDisc
