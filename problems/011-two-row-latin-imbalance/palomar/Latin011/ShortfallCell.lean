module

public import Mathlib.Tactic

@[expose] public section

namespace LatinShortfall

def blend (s a b : ℚ) : ℚ := (1 - s) * a + s * b

def patchValue (s t a b c d : ℚ) : ℚ := blend s (blend t a b) (blend t c d)

theorem blend_mono {s a b c d : ℚ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (h₀ : a ≤ c) (h₁ : b ≤ d) : blend s a b ≤ blend s c d :=
  add_le_add (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hs'))
    (mul_le_mul_of_nonneg_left h₁ hs)

theorem patch_mono {s t a b c d A B C D : ℚ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) (hd : d ≤ D) :
    patchValue s t a b c d ≤ patchValue s t A B C D :=
  blend_mono hs hs' (blend_mono ht ht' ha hb) (blend_mono ht ht' hc hd)

theorem shortfall_cell (s t a b c d : ℚ) (z : ℤ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : a ≤ max 0 (z : ℚ)) (hb : b ≤ max 0 ((z : ℚ) - 1))
    (hc : c ≤ max 0 ((z : ℚ) - 1)) (hd : d ≤ max 0 ((z : ℚ) - 2))
    (hk : z = 1 → a + d ≤ 0) :
    patchValue s t a b c d ≤ max 0 ((z : ℚ) - s - t) := by
  by_cases h₀ : z ≤ 0
  · have hz : (z : ℚ) ≤ 0 := by exact_mod_cast h₀
    rw [max_eq_left hz] at ha
    rw [max_eq_left (by linarith : (z : ℚ)-1 ≤ 0)] at hb hc
    rw [max_eq_left (by linarith : (z : ℚ)-2 ≤ 0)] at hd
    calc
      _ ≤ patchValue s t 0 0 0 0 := patch_mono hs hs' ht ht' ha hb hc hd
      _ = 0 := by simp [patchValue, blend]
      _ ≤ _ := le_max_left _ _
  by_cases h₂ : 2 ≤ z
  · have hz : (2 : ℚ) ≤ z := by exact_mod_cast h₂
    rw [max_eq_right (by linarith : 0 ≤ (z : ℚ))] at ha
    rw [max_eq_right (by linarith : 0 ≤ (z : ℚ)-1)] at hb hc
    rw [max_eq_right (by linarith : 0 ≤ (z : ℚ)-2)] at hd
    calc
      _ ≤ patchValue s t z (z-1) (z-1) (z-2) := patch_mono hs hs' ht ht' ha hb hc hd
      _ = (z : ℚ) - s - t := by unfold patchValue blend; ring
      _ ≤ _ := le_max_right _ _
  have hz : z = 1 := by omega
  specialize hk hz
  subst z
  norm_num at ha hb hc hd ⊢
  have h10 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs (sub_nonneg.mpr ht')) hc
  have h01 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr hs') ht) hb
  by_cases hst : s + t ≤ 1
  · have h00 := mul_le_mul_of_nonneg_left ha (show 0 ≤ 1-s-t by linarith)
    have hcross := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hs ht) hk
    right
    unfold patchValue blend
    linarith only [h00, hcross, h10, h01]
  · have h11 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ s+t-1 by linarith) hd
    have hcross := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr ht')) hk
    left
    unfold patchValue blend
    linarith only [h11, hcross, h10, h01]

end LatinShortfall
