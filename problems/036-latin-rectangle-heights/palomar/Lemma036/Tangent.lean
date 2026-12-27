module

public import Lemma036.Factor

@[expose] public section

open Finset
namespace LatinGrid
variable {α : Type} [Fintype α] [Nonempty α]

theorem ratio_linear {r : ℚ} (hr : 1 ≤ r) (i j : ℕ) :
    1+((i:ℚ)-j)*(r-1) ≤ r^i / r^j := by
  have hp : 0 < r := by linarith
  rcases le_total j i with h|h
  · rw [div_eq_mul_inv,← pow_sub₀ r (ne_of_gt hp) h,← Nat.cast_sub h]
    exact one_add_mul_sub_le_pow (by linarith) _
  · have hh : r^i / r^j = (r⁻¹)^(j-i) := by
      rw [inv_pow,pow_sub₀ r (ne_of_gt hp) h,← div_eq_mul_inv,inv_div]
    rw [hh]
    have h₁ : 1-r ≤ r⁻¹-1 := by
      field_simp
      nlinarith only [sq_nonneg (r-1)]
    refine le_trans ?_ (one_add_mul_sub_le_pow (by linarith [inv_pos.mpr hp] : -1 ≤ r⁻¹) (j-i))
    have ht := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℚ) (j-i))
    rw [Nat.cast_sub h] at ht ⊢
    linarith only [ht]

theorem ratio_mean {r : ℚ} (hr : 1 ≤ r) (u v : α → ℕ) (d : ℕ)
    (h : avg (fun z => (v z:ℚ)) + d ≤ avg (fun z => (u z:ℚ))) :
    r^d ≤ avg (fun z => r^(u z) / r^(v z)) := by
  have hp : 0 < r := by linarith only [hr]
  have h₁ (z : α) : 1 + ((u z:ℚ) - ((v z:ℚ)+d)) * (r-1) ≤
      r^(u z) / r^(v z) / r^d := by
    simpa only [Nat.cast_add,pow_add,div_div] using ratio_linear hr (u z) (v z+d)
  have h₂ := ave_mono h₁
  rw [ave_add, ave_const, ave_right, ave_sub, ave_add,ave_const,ave_div] at h₂
  have ht := (le_div_iff₀ (pow_pos hp d)).mp
    (le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hr))) h₂)
  rwa [one_mul] at ht

omit [Nonempty α] in
theorem markov_on {P : α → Prop} {f : α → ℚ} {b : ℚ}
    (hf : ∀ u, 0 ≤ f u) (h : ∀ u, P u → b ≤ f u) : odds P * b ≤ avg f := by
  rw [odds,← ave_right]
  apply ave_mono
  intro u
  by_cases hu : P u
  · rw [tag_on hu,one_mul]
    exact h u hu
  · rw [tag_off hu,zero_mul]
    exact hf _

theorem upper_power {r : ℚ} (hr : 1 ≤ r) (f : α → ℕ) (d : ℕ)
    {P : α → Prop} (h : ∀ x, P x → avg (fun y => (f y:ℚ)) + d ≤ f x) :
    odds P * r^d ≤ powerPair r f := by
  have hp : 0 < r := by linarith
  apply markov_on
  · intro u
    unfold avg
    exact div_nonneg (sum_nonneg fun v _ => by positivity) (by positivity)
  · intro x hx
    exact ratio_mean hr (fun _ => f x) f d (by rw [ave_const]; exact h x hx)

theorem lower_power {r : ℚ} (hr : 1 ≤ r) (f : α → ℕ) (d : ℕ)
    {P : α → Prop} (h : ∀ x, P x → (f x:ℚ) + d ≤ avg (fun y => (f y:ℚ))) :
    odds P * r^d ≤ powerPair r f := by
  have hp : 0 < r := by linarith
  rw [← total_symmetry]
  apply markov_on
  · intro u
    unfold avg
    exact div_nonneg (sum_nonneg fun v _ => by positivity) (by positivity)
  · intro x hx
    exact ratio_mean hr f (fun _ => f x) d (by rw [ave_const]; exact h x hx)

end LatinGrid
