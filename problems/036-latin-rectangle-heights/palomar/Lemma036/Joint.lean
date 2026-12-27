module

public import Lemma036.Repaint

@[expose] public section

open Finset
namespace LatinGrid
variable {k n q s : ℕ}

/-- First choose one threshold in each row subject to the capacity constraint,
then color, then permute the physical columns in each bin. -/
theorem Strip.joint (g : Strip n (width q s)) (P : Layout k n) (sp : Sparse s P)
    (hs : 0 < s) (hn : n ≤ s^2) (hq : 2 ≤ q) (hk : 2 ≤ k)
    (h : q*k ≤ (q-1)*(n-1)) :
    ∃ R : LatinRectangle.Rectangle k n, LatinRectangle.imbalance R ≤
      raw P + 160*(k:ℚ)*n*(width q s:ℚ)^2 + 6*(n:ℚ)^2*s*width q s := by
  have hw := g.pos
  have hkn := room_rows hq hk h
  have hp : 0 < n := by omega
  have hks := hkn.le.trans hn
  have : NeZero (2 * width q s) := ⟨ne_of_gt (Nat.mul_pos (by decide) hw)⟩
  obtain ⟨ω,hω,hshift⟩ := choose_light (fun ω => bill P (g.shifts P ω))
    (fun _ => bill_nonneg _ _) (by positivity :
      0 < 2*(n:ℚ)^2*s*width q s + 12*k*n*(width q s:ℚ)^2)
    (g.summed_shift P hs hks) (g.capacity_risk P sp hs hn hq hk h)
  obtain ⟨R,hR⟩ := g.paint hkn P ω hω
  obtain ⟨σ,hσ⟩ := ave_has (fun σ => bill P (g.offset R σ))
  refine ⟨g.recolor R σ,?_⟩
  linarith only [hshift,hσ,g.summed_offset R P hs hks,g.recolor_cost R P ω hR σ]

theorem large_layout (hs : 0 < s) (hn : n ≤ s^2) (hq : 2 ≤ q) (hk : 2 ≤ k)
    (h : q*k ≤ (q-1)*(n-1)) (hb : 4*width q s ≤ n) :
    ∃ R : LatinRectangle.Rectangle k n, LatinRectangle.imbalance R ≤
        76*(n:ℚ)^3 + 166*(n:ℚ)^2*(width q s:ℚ)^2 := by
  have hkn := room_rows hq hk h
  obtain ⟨P,sp,hr⟩ := sparse_rows hs hn hk hkn
  let g := Strip.make (width_pos hq hs) hb
  obtain ⟨R,hR⟩ := g.joint P sp hs hn hq hk h
  have h₁ : (k:ℚ) ≤ n := by exact_mod_cast hkn.le
  have h₂ : (s:ℚ) ≤ width q s := by
    apply Nat.cast_le.mpr
    unfold width
    have hq' : 0 < q := by omega
    have hpos : 0 < 262144 * q^2 := by positivity
    simpa only [one_mul] using Nat.mul_le_mul_right s (show 1 ≤ 262144*q^2 from hpos)
  refine ⟨R,?_⟩
  linarith only [hr,hR,
    mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (n:ℚ)*(width q s:ℚ)^2 by positivity),
    mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (n:ℚ)^2*width q s by positivity)]

end LatinGrid
