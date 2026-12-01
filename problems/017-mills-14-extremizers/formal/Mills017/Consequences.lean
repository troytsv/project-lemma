module

public import Mills017.Classification

@[expose] public section
open Finset L14

namespace Mills017

private theorem load_mul (s : Finset Edge) (w : Edge → ℝ) (c : ℝ) (i : Fin 14) :
    load s (fun p => c * w p) i = c * load s w i := by
  simp only [load, Finset.mul_sum, mul_ite, mul_zero]

/-- Optimal intersecting probability weights are the relabeled Barker weights divided by 69. -/
theorem barker_probability_unique (s : Finset Edge) (w : Edge → ℝ) (hi : Intersecting s)
    (hw : ∀ p ∈ s, 0 < w p) (hc : ∀ i, load s w i ≤ 7 / 23)
    (hm : (∑ p ∈ s, w p) = 1) :
    ∃ e : Equiv.Perm (Fin 14), s = witness.map e.finsetCongr.toEmbedding ∧
      ∀ p ∈ witness, 69 * w (e.finsetCongr p) = (witnessWeight p : ℝ) := by
  let v := fun p => (23 / 7 : ℝ) * w p
  have hvc (i : Fin 14) : load s v i ≤ 1 := by
    change load s (fun p => (23 / 7 : ℝ) * w p) i ≤ 1
    rw [load_mul]
    linarith [hc i]
  have hvm : (∑ p ∈ s, v p) = 23 / 7 := by
    dsimp only [v]
    rw [← Finset.mul_sum, hm, mul_one]
  obtain ⟨e, he, hweight⟩ := barker_unique s v hi
    (fun p hp => mul_pos (by norm_num) (hw p hp)) hvc hvm
  refine ⟨e, he, fun p hp => ?_⟩
  have h := hweight p hp
  dsimp only [v] at h
  linarith

/-- Optimal positive integer multiplicities are a common positive integral multiple of Barker's. -/
theorem barker_multiplicity_unique (s : Finset Edge) (n : Edge → ℕ) (hi : Intersecting s)
    (hn : ∀ p ∈ s, 0 < n p) (hm : 0 < ∑ p ∈ s, n p)
    (hc : ∀ i : Fin 14, 23 * (∑ p ∈ s, if i ∈ p then n p else 0) ≤ 7 * (∑ p ∈ s, n p)) :
    ∃ (e : Equiv.Perm (Fin 14)) (k : ℕ), 0 < k ∧ (∑ p ∈ s, n p) = 69 * k ∧
      s = witness.map e.finsetCongr.toEmbedding ∧
      ∀ p ∈ witness, n (e.finsetCongr p) = witnessWeight p * k := by
  let N : ℕ := ∑ p ∈ s, n p
  have hN : (0 : ℝ) < N := by exact_mod_cast hm
  let v (p : Edge) : ℝ := (1 / (N : ℝ)) * (n p : ℝ)
  have hvc (i : Fin 14) : load s v i ≤ 7 / 23 := by
    change load s (fun p => (1 / (N : ℝ)) * (n p : ℝ)) i ≤ 7 / 23
    rw [load_mul, one_div, inv_mul_eq_div, div_le_iff₀ hN]
    have cast_load : load s (fun p => (n p : ℝ)) i =
        ((∑ p ∈ s, if i ∈ p then n p else 0 : ℕ) : ℝ) := by
      rw [load, Nat.cast_sum]
      apply sum_congr rfl
      intro p _
      split_ifs <;> simp
    have hcast : (23 : ℝ) * ((∑ p ∈ s, if i ∈ p then n p else 0 : ℕ) : ℝ) ≤
        7 * (N : ℝ) := by exact_mod_cast hc i
    rw [cast_load]
    linarith
  have hvm : (∑ p ∈ s, v p) = 1 := by
    dsimp only [v]
    rw [← Finset.mul_sum, ← Nat.cast_sum]
    change (1 / (N : ℝ)) * (N : ℝ) = 1
    rw [div_mul_cancel₀ _ (ne_of_gt hN)]
  obtain ⟨e, he, hweight⟩ := barker_probability_unique s v hi
    (fun p hp => mul_pos (one_div_pos.mpr hN) (by exact_mod_cast hn p hp)) hvc hvm
  have heq (p : Edge) (hp : p ∈ witness) :
      69 * n (e.finsetCongr p) = witnessWeight p * N := by
    have h := hweight p hp
    dsimp only [v] at h
    rw [one_div, inv_mul_eq_div, ← mul_div_assoc, div_eq_iff (ne_of_gt hN)] at h
    exact_mod_cast h
  let p := (witnessData 0).1
  have hp : p ∈ witness := by decide
  have h5 : witnessWeight p = 5 := by decide
  have hdiv := heq p hp
  rw [h5] at hdiv
  have hd : 69 ∣ N := by omega
  obtain ⟨k, hk⟩ := hd
  have hkpos : 0 < k := by
    change 0 < N at hm
    omega
  refine ⟨e, k, hkpos, hk, he, fun q hq => ?_⟩
  have h : 69 * n (e.finsetCongr q) = 69 * (witnessWeight q * k) := by
    rw [heq q hq, hk]
    ac_rfl
  omega

/-- Every positive integral replication of Barker's construction attains the same ratio. -/
theorem barker_replication (k : ℕ) (hk : 0 < k) :
    Intersecting witness ∧ (∀ p ∈ witness, 0 < witnessWeight p * k) ∧
      (∑ p ∈ witness, witnessWeight p * k) = 69 * k ∧
      ∀ i : Fin 14, (∑ p ∈ witness, if i ∈ p then witnessWeight p * k else 0) = 21 * k := by
  refine ⟨witness_intersecting, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    have h : ∀ j : Fin 14, 0 < witnessWeight (witnessData j).1 := by decide
    exact Nat.mul_pos (h i) hk
  · rw [← Finset.sum_mul, witness_mass]
  · intro i
    simpa only [Finset.sum_mul, ite_mul, zero_mul] using
      congrArg (fun n : ℕ => n * k) (witness_loads i)

end Mills017
