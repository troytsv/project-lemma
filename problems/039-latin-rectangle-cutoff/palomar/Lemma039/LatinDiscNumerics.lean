module

public import Lemma039.LatinDiscPrice

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinDisc

theorem radius_rate {p : ℕ} (hp : 5 ≤ p) {K l : ℝ} (hK : 1 ≤ K)
    (hl' : l ≤ K/Real.sqrt (width p)) :
    radius l (K/width p) ≤ 4*K/Real.sqrt (width p) := by
  obtain ⟨_,ht,htr,_,_,_⟩ := rate_terms hp
  have hd := div_le_div_of_nonneg_left (zero_le_one.trans hK) (zero_lt_one.trans_le ht) htr
  rw [radius, mul_div_assoc]
  linarith only [hl',hd]

theorem slip_rate {p : ℕ} (hp : 5 ≤ p) {K l : ℝ} (hK : 1 ≤ K)
    (hl : 0 ≤ l) (hl' : l ≤ K/Real.sqrt (width p)) :
    slip l l (K/width p) ≤ 6*K^2/width p := by
  obtain ⟨hd,ht,_,_,_,_⟩ := rate_terms hp
  have hd0 := zero_lt_one.trans_le hd
  have ht0 := zero_lt_one.trans_le ht
  have hk := zero_lt_one.trans_le hK
  have h := radius_rate hp hK hl'
  have hq : 0 ≤ radius l (K/width p) := radius_nn hl (by positivity)
  have hr := mul_le_mul hl' h hq (show 0 ≤ K/Real.sqrt (width p) by positivity)
  rw [div_mul_div_comm, ← sq (Real.sqrt _), Real.sq_sqrt hd0.le] at hr
  rw [slip]
  refine (add_le_add hr le_rfl).trans ?_
  rw [← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ hd0.le
  nlinarith only [hK]

theorem small_rate {p : ℕ} (hp : 5 ≤ p) {K l : ℝ} (hK : 1 ≤ K)
    (hl : 0 ≤ l) (hl' : l ≤ K/Real.sqrt (width p)) :
    smallPrice p l l (K/width p) ≤ 720*K^3/(width p*Real.sqrt (width p)) := by
  obtain ⟨hd,ht,htr,hp',_,_⟩ := rate_terms hp
  have hd0 := zero_lt_one.trans_le hd
  have ht0 := zero_lt_one.trans_le ht
  have hk := zero_lt_one.trans_le hK
  have hu := radius_rate hp hK hl'
  have hs := slip_rate hp hK hl hl'
  have hq : 0 ≤ radius l (K/width p) := radius_nn hl (by positivity)
  have hz := div_le_div₀ hk.le hK ht0 (htr.trans hp')
  have h : radius l (K/width p)+1/(p:ℝ) ≤ 5*K/Real.sqrt (width p) :=
    (add_le_add hu hz).trans_eq (by ring)
  rw [smallPrice]
  refine (mul_le_mul
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))
      (by norm_num : (0:ℝ) ≤ 12)) h (by positivity) (by positivity)).trans_eq ?_
  field_simp
  ring

theorem axes_rate {p : ℕ} (hp : 5 ≤ p) {K l : ℝ} (hK : 1 ≤ K)
    (hl' : l ≤ K/Real.sqrt (width p)) :
    6*radius l (K/width p)/(p:ℝ) ≤ 24*K/(width p*Real.sqrt (width p)) := by
  obtain ⟨hd,ht,_,hb,_,_⟩ := rate_terms hp
  have hd0 := zero_lt_one.trans_le hd
  have ht0 := zero_lt_one.trans_le ht
  have hk := zero_lt_one.trans_le hK
  have hu := mul_le_mul_of_nonneg_left (radius_rate hp hK hl') (by norm_num : (0:ℝ) ≤ 6)
  refine (div_le_div₀ (by positivity) hu hd0 hb).trans_eq ?_
  rw [← mul_div_assoc, div_div]
  ring

def rate (p : ℕ) (K : ℝ) : ℝ :=
  7000*K^3*(levels p)^3/(width p * Real.sqrt (width p))

theorem price_rate {p : ℕ} (hp : 5 ≤ p) {K l : ℝ} (hK : 1 ≤ K)
    (hl : 0 ≤ l) (hl' : l ≤ K/Real.sqrt (width p)) : price p l (K/width p) ≤ rate p K := by
  have h1 := leading_rate hp hK hl hl'
  have h2 := small_rate hp hK hl hl'
  have h3 := axes_rate hp hK hl'
  have hL : 1 ≤ levels p := le_trans (by norm_num) (levels_ge p)
  have hk := zero_lt_one.trans_le hK
  have ht := zero_lt_one.trans_le (rate_terms hp).1
  have h4 : K ≤ K^3 := by simpa using pow_le_pow_right₀ hK (by decide : 1 ≤ 3)
  have h5 : 1 ≤ levels p^3 := one_le_pow₀ hL
  have h6 := le_mul_of_one_le_right (show 0 ≤ K^3 by positivity) h5
  have h7 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ levels p ^ 3 by positivity)
  rw [price, priceWith, rate]
  refine (add_le_add (add_le_add h1 h2) h3).trans ?_
  rw [← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [h4,h6,h7,hk]

end LatinDisc
