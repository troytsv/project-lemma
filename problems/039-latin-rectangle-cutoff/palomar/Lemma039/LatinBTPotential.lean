module

public import Lemma039.LatinBTLevels

@[expose] public section

open Finset LatinDisc
noncomputable section
namespace LatinBetween

variable {p : ℕ} [Fact p.Prime]

def pot (f g : ZMod p → ℂ) (k : ℕ) :=
  levelNorm f g k + Real.sqrt ((k:ℝ)/p) * (6 * massPair f g k + 200)

private theorem sqrt_dbl (k p : ℕ) : 7/5 * Real.sqrt ((k:ℝ)/p) ≤
    Real.sqrt (((k+k:ℕ):ℝ)/p) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Nat.cast_add, add_div]
  linarith only [show 0 ≤ (k:ℝ)/p by positivity]

theorem pot_step (f g : ZMod p → ℂ) (hf : ∀ s, ‖f s‖ ≤ 1) (hg : ∀ s, ‖g s‖ ≤ 1)
    (tf : tv f ≤ 4) (tg : tv g ≤ 4) (k : ℕ) (hk : 0 < k) (hp : k ≤ p) :
    pot f g k ≤ pot f g (k+k) := by
  have hm : massPair f g k ≤ massPair f g (k+k) + 10 := by
    unfold massPair
    linarith only [smooth_step g hg tg k hk hp, smooth_step f hf tf k hk hp]
  have hs := Real.sqrt_nonneg ((k:ℝ)/p)
  have hpos := massPair_nonneg f g (k+k)
  have ht := mul_le_mul_of_nonneg_right (sqrt_dbl k p)
    (show 0 ≤ 6 * massPair f g (k+k) + 200 by positivity)
  unfold pot
  linarith only [level_step f g hf hg tf tg k hk hp, ht, mul_le_mul_of_nonneg_left hm hs,
    hs, mul_nonneg hs hpos]

theorem pot_last (f g : ZMod p → ℂ) (hf : ∀ s, ‖f s‖ ≤ 1) (hg : ∀ s, ‖g s‖ ≤ 1)
    (k : ℕ) (hk : 0 < k) (hp : k ≤ p) (hl : p < k+k) : pot f g k ≤ 226 := by
  have h1 := last_smooth f hf k hk hp hl
  have h2 := last_smooth g hg k hk hp hl
  have hm : massPair f g k ≤ 4 := by unfold massPair; linarith only [h1,h2]
  have hr : levelNorm f g k ≤ 1 * 2 := by
    exact (cross_left (spec f k) (spec g k)).trans
      (mul_le_mul (spec_budget f hf k hk) h2 (sum_nonneg fun _ _ => norm_nonneg _) (by norm_num))
  have hs : Real.sqrt ((k:ℝ)/p) ≤ 1 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    rw [one_pow, div_le_iff₀ (by exact_mod_cast (Fact.out : p.Prime).pos), one_mul]
    exact_mod_cast hp
  have hpos := massPair_nonneg f g k
  unfold pot
  refine (add_le_add hr (mul_le_mul hs (add_le_add (mul_le_mul_of_nonneg_left hm
    (by norm_num : (0:ℝ) ≤ 6)) le_rfl) (by positivity) (by norm_num))).trans ?_
  norm_num

theorem cross_budget (f g : ZMod p → ℂ) (hf : ∀ s, ‖f s‖ ≤ 1) (hg : ∀ s, ‖g s‖ ≤ 1)
    (tf : tv f ≤ 4) (tg : tv g ≤ 4) : rms (cross (hat f) (hat g)) ≤ 226 := by
  have bound (a : ℕ) (ha : 2^a ≤ p) : pot f g 1 ≤ pot f g (2^a) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ, mul_two] at ha ⊢
      have ht : 2^a ≤ p := by omega
      exact (ih ht).trans (pot_step f g hf hg tf tg _ (by positivity) ht)
  let a := Nat.log 2 p
  have ha : 2^a ≤ p := Nat.pow_log_le_self 2 (NeZero.ne p)
  have hl : p < 2^a + 2^a := by
    rw [← mul_two, ← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) p
  have h : rms (cross (hat f) (hat g)) = levelNorm f g 1 := by
    simp [levelNorm, show ∀ z : ZMod p → ℂ, spec z 1 = hat z from
      fun z => by funext i; simp [spec, window_one]]
  rw [h]
  refine le_trans ?_ ((bound a ha).trans (pot_last f g hf hg _ (by positivity) ha hl))
  have hpos := massPair_nonneg f g 1
  exact le_add_of_nonneg_right (by positivity)

end LatinBetween
end
