module

public import Lemma040.S16Masks
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Heavy16
open Finset
set_option autoImplicit false

private theorem scale_load (F : Finset (Finset Nat)) (w : Finset Nat → ℝ)
    (i : Nat) (c : ℝ) :
    (∑ S ∈ F, if i ∈ S then c * w S else 0) =
      c * (∑ S ∈ F, if i ∈ S then w S else 0) := by
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro S _
  by_cases h : i ∈ S <;> simp [h]

/-- Sparsify at capacity 36 before scaling down to mass 123.
The ambient family is unchanged and old zeros remain zero. -/
theorem normalize (F : Finset (Finset Nat)) (w : Finset Nat → ℝ)
    (sub : ∀ S ∈ F, S ⊆ range 16)
    (meet : ∀ S ∈ F, ∀ T ∈ F, (S ∩ T).Nonempty)
    (wn : ∀ S ∈ F, 0 ≤ w S)
    (cap : ∀ i ∈ range 16, (∑ S ∈ F, if i ∈ S then w S else 0) ≤ 1)
    (mass : 41 ≤ 12 * (∑ S ∈ F, w S)) :
    ∃ v : Finset Nat → ℝ, (∀ S ∈ F, 0 ≤ v S) ∧
      (∀ i ∈ range 16, (∑ S ∈ F, if i ∈ S then v S else 0) ≤ 36) ∧
      (∑ S ∈ F, v S) = 123 ∧
      (∀ S ∈ F, w S = 0 → v S = 0) ∧
      (F.filter fun S => 0 < v S).card ≤ 16 := by
  have h36 : 0 ≤ (36 : ℝ) := by linarith
  have cap36 : ∀ i ∈ range 16, (∑ S ∈ F, if i ∈ S then 36 * w S else 0) ≤ 36 := by
    intro i hi
    rw [scale_load]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (cap i hi) h36
  obtain ⟨u,nu,cu,gain,zu,_,_,size,_⟩ :=
    Sparse16.masks F (fun S => 36 * w S) 36 h36 sub meet
      (fun S hS => mul_nonneg h36 (wn S hS)) cap36
  have total : 123 ≤ ∑ S ∈ F, u S := by
    rw [← Finset.mul_sum] at gain
    linarith only [mass, gain]
  have pos : 0 < ∑ S ∈ F, u S := by linarith only [total]
  let c : ℝ := 123 / (∑ S ∈ F, u S)
  have nc : 0 ≤ c := div_nonneg (by linarith) pos.le
  have small : c ≤ 1 := (div_le_iff₀ pos).mpr (by simpa only [one_mul] using total)
  refine ⟨fun S => c * u S, fun S hS => mul_nonneg nc (nu S hS), ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [scale_load]
    exact (mul_le_mul_of_nonneg_left (cu i hi) nc).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right small h36)
  · rw [← Finset.mul_sum]
    exact div_mul_cancel₀ _ (ne_of_gt pos)
  · intro S hS hz
    have hu := zu S hS (by simp [hz])
    simp [hu]
  · refine le_trans (card_le_card ?_) size
    intro S h
    obtain ⟨hS,hpos⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨hS, ?_⟩
    by_contra hn
    have hu := le_antisymm (le_of_not_gt hn) (nu S hS)
    simp [hu] at hpos

end Heavy16
