module

public import Lemma040.HSDefs
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace Prefix16
open Heavy16 Finset
set_option autoImplicit false

/-- The last inequality is tested at every row, so the empty prefix needs no minimum. -/
structure Stage (F : Family) (v : Weight) : Prop where
  short : F.card ≤ 10
  sub : ∀ S ∈ F, S ⊆ range 16
  meet : ∀ S ∈ F, ∀ T ∈ F, (S ∩ T).Nonempty
  four : ∀ S ∈ F, S.card = 4
  nonneg : ∀ S ∈ F, 0 ≤ v S
  matrix : ∀ S ∈ F, (∑ T ∈ F, contact S T * v T) ≤ 21
  large : ∀ S ∈ F, 39 ≤ (∑ T ∈ F, v T) + ((10 - F.card : Nat) : ℝ) * v S

variable {F : Family} {v : Weight}

theorem of_six {x : ℝ} {n : Nat} (h : Six F v x n) : Stage F v := by
  refine ⟨by rw [h.six]; decide, h.sub, h.meet, h.four,
    fun S hs => h.pos.le.trans (h.weights S hs).1, h.matrix, ?_⟩
  intro S hs
  have coeff : ((10 - F.card : Nat) : ℝ) = 4 := by
    rw [h.six, show (10 - 6 : Nat) = 4 by decide, Nat.cast_ofNat]
  have pos : (0 : ℝ) ≤ 4 := by exact_mod_cast (show (0 : Nat) ≤ 4 by decide)
  rw [coeff]
  exact h.uniform.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.weights S hs).1 pos))

/-- Any tied minimum can be erased. Each survivor pays for the deleted row
with the extra copy of its own weight in the new inequality. -/
theorem Stage.erase (h : Stage F v) {S : Mask} (hs : S ∈ F)
    (small : ∀ T ∈ F, v S ≤ v T) : Stage (F.erase S) v := by
  have sub : F.erase S ⊆ F := by
    intro T ht
    exact (mem_erase.mp ht).2
  refine ⟨(card_le_card sub).trans h.short, fun T ht => h.sub T (sub ht),
    fun T ht U hu => h.meet T (sub ht) U (sub hu), fun T ht => h.four T (sub ht),
    fun T ht => h.nonneg T (sub ht), ?_, ?_⟩
  · intro T ht
    refine le_trans (sum_le_sum_of_subset_of_nonneg sub ?_) (h.matrix T (sub ht))
    intro U hu _
    have one : (1 : ℝ) ≤ ((T ∩ U).card : ℝ) := by
      exact_mod_cast (card_pos.mpr (h.meet T (sub ht) U hu))
    exact mul_nonneg (sub_nonneg.mpr one) (h.nonneg U hu)
  · intro T ht
    have coeff : 10 - (F.erase S).card = 1 + (10 - F.card) := by
      rw [card_erase_of_mem hs]
      have upper := h.short
      have lower := card_pos.mpr (show F.Nonempty from ⟨S, hs⟩)
      omega
    have bound := h.large T (sub ht)
    rw [← sum_erase_add F v hs, add_assoc] at bound
    rw [coeff, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact bound.trans (add_le_add le_rfl (add_le_add (small T (sub ht)) le_rfl))

end Prefix16
