module

public import Lemma039.LatinDiscLimit

@[expose] public section

namespace LatinGrowth

private theorem band_tail (M : ℕ) (hM : 2 ≤ M) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      ((j * (192*M+2) : ℕ) : ℝ)^16 ≤ (M : ℝ)^j := by
  let K : ℕ := 192*M+2
  have hK : (0 : ℝ) < (K : ℝ)^16 := by unfold K; positivity
  have h1 : (1 : ℝ) < M := by exact_mod_cast (show 1 < M by omega)
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 16 h1
  have he : (0 : ℝ) < 1 / (K : ℝ)^16 := one_div_pos.mpr hK
  obtain ⟨J,hJ⟩ := Filter.eventually_atTop.1 ((tendsto_order.mp ht).2 _ he)
  refine ⟨J, ?_⟩
  intro j hj
  have hpow : (0 : ℝ) < (M : ℝ)^j := pow_pos (zero_lt_one.trans h1) j
  have h := (div_lt_div_iff₀ hpow hK).mp (hJ j hj)
  rw [one_mul] at h
  rw [Nat.cast_mul, mul_pow]
  exact h.le

private theorem band_levels {M j p : ℕ} (hp : p ≠ 0) (hj : 7 ≤ j)
    (upper : p < M^((j+1)*96)) :
    LatinDisc.levels p ≤ ((j * (192*M+2) : ℕ) : ℝ) := by
  have h : p < 2^(M*((j+1)*96)) := by
    rw [pow_mul]
    exact upper.trans_le (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := M)).le _)
  have hlog := Nat.log_lt_of_lt_pow hp h
  have bound : Nat.log 2 p + 2 ≤ j * (192*M+2) := by
    calc
      _ ≤ M*((j+1)*96) + 2 := Nat.add_le_add_right hlog.le _
      _ ≤ M*((2*j)*96) + 2*j := Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))) (by omega)
      _ = _ := by ring
  unfold LatinDisc.levels
  exact_mod_cast bound

/-- Choose the threshold after the seed and requested size, before the prime.
The band estimates hold for every integer past that threshold. -/
theorem prime_band (M : ℕ) (hM : 2 ≤ M) (A : ℕ) :
    ∃ P : ℕ, ∀ p : ℕ, P ≤ p →
      let j := Nat.log M p / 96
      let m := M^j
      7 ≤ j ∧ A ≤ m ∧ 2 ≤ m ∧ m^96 ≤ p ∧ p < (M*m)^96 ∧
        (LatinDisc.levels p)^16 ≤ (m : ℝ) ∧ m^2*p ≤ m^112 := by
  obtain ⟨J,hJ⟩ := band_tail M hM
  refine ⟨M^((7+A+J)*96), ?_⟩
  intro p hP
  let j := Nat.log M p / 96
  let m := M^j
  have h1 : 1 < M := by omega
  have h0 : 0 < M := by omega
  have hp : p ≠ 0 := ((pow_pos h0 _).trans_le hP).ne'
  have step := Nat.le_log_of_pow_le h1 hP
  have large : 7+A+J ≤ j := by unfold j; omega
  have hj : 7 ≤ j := by omega
  have jle : j ≤ m := (Nat.lt_two_pow_self (n := j)).le.trans (Nat.pow_le_pow_left hM j)
  have lower : m^96 ≤ p := by
    have h : j*96 ≤ Nat.log M p := by unfold j; omega
    calc
      _ = M^(j*96) := (pow_mul M j 96).symm
      _ ≤ M^(Nat.log M p) := Nat.pow_le_pow_right h0 h
      _ ≤ p := Nat.pow_log_le_self M hp
  have upper : p < M^((j+1)*96) := by
    have h : (Nat.log M p).succ ≤ (j+1)*96 := by unfold j; omega
    exact (Nat.lt_pow_succ_log_self h1 p).trans_le (Nat.pow_le_pow_right h0 h)
  refine ⟨hj, (show A ≤ j by omega).trans jle, (show 2 ≤ j by omega).trans jle, lower, ?_, ?_, ?_⟩
  · rw [pow_mul M (j+1) 96, pow_succ' M j] at upper
    exact upper
  · have hL := zero_le_two.trans (LatinDisc.levels_ge p)
    have h := (pow_le_pow_left₀ hL (band_levels hp hj upper) 16).trans (hJ j (by omega))
    change (LatinDisc.levels p)^16 ≤ ((M^j : ℕ) : ℝ)
    rw [Nat.cast_pow]
    exact h
  · calc
      _ ≤ (M^j)^2 * M^((j+1)*96) := Nat.mul_le_mul_left _ upper.le
      _ = M^(j*2 + (j+1)*96) := by rw [← pow_mul M j 2, ← pow_add]
      _ ≤ M^(j*112) := Nat.pow_le_pow_right h0 (by omega)
      _ = m^112 := pow_mul M j 112

end LatinGrowth
