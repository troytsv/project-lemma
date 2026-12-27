module

public import Lemma036.Conditional

@[expose] public section

open Finset
namespace LatinGrid
variable {n m s : ℕ} [NeZero m]

theorem spill_cost (x : Fin n) (p : Route m) (hs : 0 < s) (hn : n ≤ s^2)
    (hm : sigma m ≤ 4) (A : Finset (ZMod m)) (d : ZMod m → ℕ) (hi : Set.InjOn d ↑A)
    (H : Draw m n → ZMod m → Prop) [∀ g, DecidablePred (H g)]
    (h : (∀ g j, j ∈ A → H g j → locus x p j + (640*s+(d j:ℚ)) ≤ loc x p g j) ∨
      (∀ g j, j ∈ A → H g j → (loc x p g j:ℚ) + (640*s+(d j:ℚ)) ≤ locus x p j)) :
    odds (fun g => s ≤ (A.filter (H g)).card) ≤ costBit s := by
  apply subset_spill hs A d hi H
  intro E _he hc
  have hc' (z q) : cross x p E z q ≤ s := (cross_bound _ _ _ _ _).trans_eq hc
  have hv : 9*(∑ z, variance (fun q => (cross x p E z q : ℚ))) ≤
      (↑(288*s:ℕ) : ℚ) * (s:ℚ)^2 := by
    have hh := sum_le_sum (s:=univ) fun z _ => cross_var x p E z hm
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hc] at hh
    have hq : (n:ℚ) ≤ s^2 := by exact_mod_cast hn
    push_cast
    linarith only [hh,mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α:=ℚ) s)]
  have he : avg (fun g => (ntotal (cross x p E) g:ℚ)) =
      ∑ j ∈ E, locus x p j := by simp only [cross_total,ave_sum,loc_mean]
  have hgap :
      (↑(s*(2*(288*s+1)+20*s) + ∑ j ∈ E, d j : ℕ):ℚ) ≤ ∑ j ∈ E, (640*s + (d j:ℚ)) := by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,hc]
    push_cast
    have hh : (1:ℚ) ≤ s := by exact_mod_cast hs
    nlinarith only [hh]
  apply decay hs (cross x p E) hc' hv
  rcases h with hu|hl
  · left
    intro g hg
    rw [he,cross_total]
    refine (add_le_add le_rfl hgap).trans ?_
    rw [← sum_add_distrib]
    exact sum_le_sum fun j hj => hu g j (_he hj) (hg j hj)
  · right
    intro g hg
    rw [he,cross_total]
    refine (add_le_add le_rfl hgap).trans ?_
    rw [← sum_add_distrib]
    exact sum_le_sum fun j hj => hl g j (_he hj) (hg j hj)

end LatinGrid
