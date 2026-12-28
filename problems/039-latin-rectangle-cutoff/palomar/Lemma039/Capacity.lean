module

public import Lemma039.Margin

@[expose] public section

open Finset
namespace LatinGrid
namespace Strip

variable {q k n s w : ℕ} (g : Strip n w)

def overflow (P : Layout k n) (ω : Fin k → Coin w) : Prop :=
  ∃ (x : Fin n) (d : g.Idx), g.len d <
    (univ.filter (fun i => g.land (ω i) (P i x) = d)).card

theorem capacity (P : Layout k n) (ω : Fin k → Coin w) (good : ¬g.overflow P ω)
    (d : g.Idx) (x : Fin n) :
    (univ.filter (fun i => g.land (ω i) (P i x) = d)).card ≤ g.len d :=
  le_of_not_gt (fun h => good ⟨x,d,h⟩)

variable (b : Strip n (width q s))

theorem bin_risk (P : Layout k n) (sp : Sparse s P) (d : b.Idx) (x : Fin n)
    (hs : 0 < s) (hq : 2 ≤ q) (hk : 2 ≤ k) (h : q*k ≤ (q-1)*(n-1)) :
    odds (fun ω : Fin k → Coin (width q s) => b.len d <
      (univ.filter (fun i => b.land (ω i) (P i x) = d)).card) ≤ costBit s := by
  have : NeZero (2 * width q s) := ⟨ne_of_gt (Nat.mul_pos (by decide) b.pos)⟩
  have hh := overload hq hs (b.lengths d).2 (b.markBit P d x) (b.mark_bound P d x)
    (b.average_load P sp d x hq hk h)
  simpa only [ntotal,markBit,card_filter] using hh

theorem capacity_risk (P : Layout k n) (sp : Sparse s P) (hs : 0 < s)
    (hn : n ≤ s^2) (hq : 2 ≤ q) (hk : 2 ≤ k) (h : q*k ≤ (q-1)*(n-1)) :
    odds (b.overflow P) ≤ 1/4 := by
  let H (x : Fin n) (d : b.Idx) (ω : Fin k → Coin (width q s)) :=
    b.len d < (univ.filter (fun i => b.land (ω i) (P i x) = d)).card
  have hu := odds_any (fun x ω => ∃ d, H x d ω)
    (fun x => odds_any (H x) (fun d => b.bin_risk P sp d x hs hq hk h))
  rw [Fintype.card_fin,show Fintype.card b.Idx = b.last+1 from Fintype.card_fin _] at hu
  refine hu.trans (le_trans ?_ (bit_budget hs hn))
  have hm : (↑(b.last+1:ℕ):ℚ) ≤ 4 * (n:ℚ) := by
    exact_mod_cast (show b.last+1 ≤ 4*n by have := b.count; omega)
  rw [← mul_assoc,mul_comm (n:ℚ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (by positivity)) (bit_pos s).le

end Strip
end LatinGrid
