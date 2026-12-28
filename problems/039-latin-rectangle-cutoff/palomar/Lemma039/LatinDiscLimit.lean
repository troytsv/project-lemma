module

public import Lemma039.LatinDiscUniform
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinDisc

theorem log_control {p : ℕ} (hp : 5 ≤ p) :
    levels p^3 / Real.sqrt (width p) ≤
      54 * ((Nat.log 2 p:ℝ)^3 / Real.sqrt 2 ^ Nat.log 2 p) := by
  let k := Nat.log 2 p
  have hk : 1 ≤ k := Nat.le_log_of_pow_le (by decide) (by omega)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h1 : levels p ≤ 3*(k:ℝ) := by
    change (k:ℝ)+2 ≤ _
    linarith only [hk']
  have hL := zero_le_two.trans (levels_ge p)
  have hw := zero_lt_one.trans_le (rate_terms hp).1
  have h2 : Real.sqrt 2 ^ k ≤ 2*Real.sqrt (width p) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [pow_right_comm, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), mul_pow,
      Real.sq_sqrt hw.le]
    have hp' : (5:ℝ) ≤ p := by exact_mod_cast hp
    have hq : (2:ℝ)^k ≤ p := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : p ≠ 0)
    rw [width]
    linarith only [hp',hq]
  calc
    _ ≤ (3*(k:ℝ))^3 / (Real.sqrt 2 ^ k / 2) := by
      exact div_le_div₀ (by positivity) (pow_le_pow_left₀ hL h1 _) (by positivity)
        (by linarith only [h2])
    _ = 54 * ((k:ℝ)^3 / Real.sqrt 2 ^ k) := by ring

theorem tail_rate {K η : ℝ} (hK : 1 ≤ K) (hη : 0 < η) :
    ∃ N : ℕ, 5 ≤ N ∧ ∀ p : ℕ, N ≤ p → width p * rate p K < η := by
  have hk := zero_lt_one.trans_le hK
  have h0 := tendsto_pow_const_div_const_pow_of_one_lt 3 Real.one_lt_sqrt_two
  have he : 0 < η/(7000*K^3*54) := by positivity
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.1 ((tendsto_order.mp h0).2 _ he)
  refine ⟨max 5 (2^n), le_max_left _ _, ?_⟩
  intro p hp
  obtain ⟨h5,hn'⟩ := max_le_iff.mp hp
  have ht := hn (Nat.log 2 p) (Nat.le_log_of_pow_le (by decide) hn')
  have hw := zero_lt_one.trans_le (rate_terms h5).1
  have hv := (lt_div_iff₀ (by positivity : 0 < 7000*K^3*54)).mp ht
  calc
    _ = 7000*K^3*(levels p^3 / Real.sqrt (width p)) := by
      unfold rate
      have hh := Real.sqrt_pos_of_pos hw
      field_simp
    _ ≤ 7000*K^3 * (54 * ((Nat.log 2 p:ℝ)^3 / Real.sqrt 2 ^ Nat.log 2 p)) :=
      mul_le_mul_of_nonneg_left (log_control h5) (by positivity)
    _ < _ := by rw [← mul_assoc, mul_comm]; exact hv

/-- Uniform little-oh. The threshold depends on K and η only. -/
theorem folded_small {K η : ℝ} (hK : 1 ≤ K) (hη : 0 < η) :
    ∃ N : ℕ, 5 ≤ N ∧ ∀ p : ℕ, ∀ [Fact p.Prime], N ≤ p →
      ∀ x y : ℝ, ∀ F G : ℝ → ℝ, Controlled F K → Controlled G K →
      ∀ X Y : ZMod p → ℝ,
      (∀ s, s ≠ 0 → |X s - (score x s - epsilon p*F (score x s))| ≤ K/width p) →
      (∀ s, s ≠ 0 → |Y s - (score y s - epsilon p*G (score y s))| ≤ K/width p) →
      width p * actualMean (change x y X Y) < η := by
  obtain ⟨N,hN,h⟩ := tail_rate hK hη
  refine ⟨N,hN,?_⟩
  intro p _ hp x y F G hf hg X Y hx hy
  have h5 := hN.trans hp
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left
      (rank_rate h5 hK x y hf hg (epsilon_size h5).1.le (epsilon_size h5).2 X Y hx hy)
      (zero_le_one.trans (rate_terms h5).1))
    (h p hp)

end LatinDisc
