module

public import Lemma036.SinePrice
public import Lemma036.PrefixHalf
public import Lemma036.SignedReal

@[expose] public section

open Finset Real
noncomputable section
namespace LatinFloor

variable {k n : ℕ}

/-- Pull back the first cosine to symbol labels using the chosen row. -/
def weights (p : Equiv.Perm (Fin n)) (x : Fin n) : ℝ := wave n (p x).val

theorem weight_facts (hn : 2 ≤ n) (p : Equiv.Perm (Fin n)) :
    (∑ x, weights p x) = 0 ∧
    (∑ x, (weights p x)^2) = (n:ℝ) / 2 ∧
    (∀ x, |weights p x| ≤ 1) := by
  refine ⟨(sum_over_positions (wave n) p).trans (wave_zero hn), ?_,
    fun _ => abs_cos_le_one _⟩
  exact (sum_over_positions (fun i => wave n i ^ 2) p).trans (wave_norm hn)

theorem first_energy (hn : 2 ≤ n) (p : Equiv.Perm (Fin n)) :
    (n:ℝ)^3 / π^2 ≤ energy (weights p) p := by
  rw [energy_eq_cut_sum _ _ (weight_facts hn p).1]
  refine (wave_energy_floor hn).trans_eq ?_
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [← prefix_reindex (wave n) p j (mem_range.mp hj).le]
  rfl

theorem every_row (hn : 2 ≤ n) (p r : Equiv.Perm (Fin n)) :
    (n:ℝ) / 4 ≤ energy (weights p) r := by
  obtain ⟨hz,hnorm,_⟩ := weight_facts hn p
  have h := prefix_half (weights p) r hz
  rw [hnorm] at h
  linarith

/-- The cost of every nondistinguished row contributes n/4. -/
theorem all_energy (hk : 0 < k) (hn : 2 ≤ n) (R : LatinRectangle.Rectangle k n) :
    (n:ℝ)^3 / π^2 + ((k:ℝ)-1) * n / 4 ≤
      2 * (LatinRectangle.imbalance R : ℝ) + (k:ℝ) * ((n:ℝ)+1)/3 * ((n:ℝ)/2) := by
  let a : Fin k := ⟨0,hk⟩
  let p := R.pos a
  have h (i : Fin k) :
      (n:ℝ)/4 + (if i = a then (n:ℝ)^3/π^2 - (n:ℝ)/4 else 0) ≤
      energy (weights p) (R.pos i) := by
    by_cases hi : i = a
    · subst i
      rw [ite_eq_left rfl, add_sub_cancel]
      exact first_energy hn p
    · rw [ite_eq_right hi, add_zero]
      exact every_row hn p _
  obtain ⟨hz,hnorm,hb⟩ := weight_facts hn p
  have ht := signed_real R (weights p) hz hb
  rw [hnorm] at ht
  refine le_trans ?_ ht
  have hl := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_add_distrib] at hl
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_eq',
    mem_univ, ite_true] at hl
  linarith only [hl]

/-- The finite form (1a) in the unordered convention. -/
theorem finite_lower (hk : 0 < k) (hn : 2 ≤ n) (R : LatinRectangle.Rectangle k n) :
    (n:ℝ)^3 / 12 * (6 / π^2 - (k:ℝ) / n) + (n:ℝ) * ((k:ℝ)-3) / 24 ≤
      (LatinRectangle.imbalance R : ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he :
      (n:ℝ)^3 / 12 * (6 / π^2 - (k:ℝ) / n) + (n:ℝ) * ((k:ℝ)-3) / 24 =
      ((n:ℝ)^3 / π^2 + ((k:ℝ)-1) * n / 4 -
        (k:ℝ)*((n:ℝ)+1)/3*((n:ℝ)/2)) / 2 := by
    field_simp
    ring
  rw [he]
  linarith only [all_energy hk hn R]

end LatinFloor
end
