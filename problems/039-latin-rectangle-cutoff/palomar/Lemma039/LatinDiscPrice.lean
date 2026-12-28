module

public import Lemma039.LatinDiscEstimate
public import Mathlib.Tactic.GCongr

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinDisc

theorem rate_terms {p : ℕ} (hp : 5 ≤ p) :
    1 ≤ width p ∧ 1 ≤ Real.sqrt (width p) ∧
    Real.sqrt (width p) ≤ width p ∧ width p ≤ (p:ℝ) ∧
    width p ≤ 2*((p-3:ℕ):ℝ) ∧ ((p-3:ℕ):ℝ) ≤ width p := by
  have hx : (5:ℝ) ≤ p := by exact_mod_cast hp
  have hd : 1 ≤ width p := by unfold width; linarith
  refine ⟨hd, Real.one_le_sqrt.mpr hd, Real.sqrt_le_self_iff.mpr (.inr hd), ?_, ?_, ?_⟩
  · unfold width
    linarith
  · rw [Nat.cast_sub (by omega : 3 ≤ p), width]
    norm_num
    linarith
  · rw [Nat.cast_sub (by omega : 3 ≤ p), width]
    norm_num
    linarith

theorem smooth_sum (p : ℕ) (l d : ℝ) :
    smoothPrice p l + roughPrice p d =
      (1+100*levels p^2) * ((2+26*levels p)*l+2*Real.sqrt ((p-3:ℕ):ℝ)*d) := by
  unfold smoothPrice roughPrice slopeCost stepCost flagCost
  ring

theorem leading_rate {p : ℕ} (hp : 5 ≤ p) {K l : ℝ} (hK : 1 ≤ K)
    (hl : 0 ≤ l) (hl' : l ≤ K/Real.sqrt (width p)) :
    (smoothPrice p l + roughPrice p (K/width p)) / ((p-3:ℕ):ℝ) ≤
      6060*K*(levels p)^3 / (width p * Real.sqrt (width p)) := by
  obtain ⟨hd,ht,_,_,hq,hq'⟩ := rate_terms hp
  have hk : 0 < K := zero_lt_one.trans_le hK
  have hL : 1 ≤ levels p := le_trans (by norm_num) (levels_ge p)
  have hL0 : 0 < levels p := zero_lt_one.trans_le hL
  have hq0 : (0:ℝ) < ((p-3:ℕ):ℝ) := by linarith
  have hd0 : 0 < width p := zero_lt_one.trans_le hd
  have ht0 : 0 < Real.sqrt (width p) := zero_lt_one.trans_le ht
  have h1 : 1+100*levels p^2 ≤ 101*levels p^2 := by nlinarith only [hL]
  have h2 : Real.sqrt ((p-3:ℕ):ℝ)*(K/width p) ≤ K/Real.sqrt (width p) := by
    calc
      _ ≤ Real.sqrt (width p)*(K/width p) :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hq') (by positivity)
      _ = _ := by
        rw [← mul_div_assoc, div_eq_div_iff hd0.ne' ht0.ne']
        calc
          _ = K * Real.sqrt (width p)^2 := by ring
          _ = _ := by rw [Real.sq_sqrt hd0.le]
  have h3 : (2+26*levels p)*l + 2*Real.sqrt ((p-3:ℕ):ℝ)*(K/width p) ≤
      30*levels p*(K/Real.sqrt (width p)) := by
    rw [mul_assoc 2]
    have hm := mul_le_mul_of_nonneg_left hl' (show 0 ≤ 2+26*levels p by positivity)
    have hb := mul_le_mul_of_nonneg_right hL (show 0 ≤ K/Real.sqrt (width p) by positivity)
    linarith only [hm,hb,h2]
  rw [smooth_sum]
  calc
    _ ≤ (101*levels p^2)*(30*levels p*(K/Real.sqrt (width p))) / (width p/2) :=
      div_le_div₀ (by positivity) (mul_le_mul h1 h3 (by positivity) (by positivity))
        (by positivity) (by linarith)
    _ = _ := by field_simp; ring

end LatinDisc
