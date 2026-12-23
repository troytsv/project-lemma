module

public import Lemma031.Low

@[expose] public section

open Finset
namespace Stars15.Envelope.Boundary
open Stars15.Inverse

namespace Reduced
variable {s : Family} {w : Edge → ℝ} (h : Reduced s w)
include h
open Original

theorem noStar (few : (fours s).card ≤ 8) (x : Site)
    (L : Family) (sub : L ⊆ star (fours s) x) (four : L.card = 4) : False := by
  have inL (p : Edge) (hp : p ∈ L) := (mem_filter.mp (sub hp)).1
  have contains (p : Edge) (hp : p ∈ L) := (mem_filter.mp (sub hp)).2
  have subS : L ⊆ s := fun p hp => (mem_filter.mp (inL p hp)).1
  have old (p : Edge) (hp : p ∈ L) : p ⊆ active L := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,hi⟩⟩⟩
  have center : deg L x = 4 := by
    rw [deg,star,filter_true_of_mem contains,four]
  have xc : x ∈ active L := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have unique (y : Site) (hy : y ∈ (active L).erase x) : deg L y = 1 := by
    have hypos := (mem_filter.mp (mem_erase.mp hy).2).2
    refine le_antisymm (card_le_one.mpr ?_) hypos
    intro p hp q hq
    obtain ⟨pl,yp⟩ := mem_filter.mp hp
    obtain ⟨ql,yq⟩ := mem_filter.mp hq
    by_contra ne
    apply (mem_erase.mp hy).1
    exact card_le_one.mp (h.single few p (inL p pl) q (inL q ql) ne).le
      y (mem_inter.mpr ⟨yp,yq⟩) x (mem_inter.mpr ⟨contains p pl,contains q ql⟩)
  have actual (p : Edge) (hp : p ∈ L) : (active L ∩ p).card = 4 := by
    rw [inter_eq_right.mpr (old p hp),(mem_filter.mp (inL p hp)).2]
  have full : (active L).card = 13 := by
    have e : (∑ p ∈ L, (active L ∩ p).card) = ∑ i ∈ active L, deg L i :=
      Inverse.incidences_one _ _
    rw [sum_congr rfl actual,sum_const,smul_eq_mul,four,←add_sum_erase _ _ xc,
      center,sum_congr rfl unique,sum_const,smul_eq_mul,card_erase_of_mem xc] at e
    omega
  have meet (p : Edge) (ps : p ∈ s) (xp : x ∉ p) : 4 ≤ (active L ∩ p).card := by
    have t := sum_le_sum (s := L) (fun q hq =>
      show 1 ≤ ((active L ∩ p) ∩ q).card from card_pos.mpr
        (trim_hits (F := L) (fun r hr => h.hit p ps r (subS hr)) q hq))
    rw [sum_const,smul_eq_mul,four,Inverse.incidences_one] at t
    have c := sum_congr (s₁ := active L ∩ p) rfl (fun i hi => unique i (mem_erase.mpr
      ⟨fun e => xp (e ▸ (mem_inter.mp hi).2),(mem_inter.mp hi).1⟩))
    rw [c,sum_const,smul_eq_mul] at t
    omega
  have lo (p : Edge) (ps : p ∈ s) :
      4*w p + (if p ∈ L then 2*w p else 0) ≤
      ((active L ∩ p).card : ℝ)*w p + (if x ∈ p then 2*w p else 0) := by
    by_cases m : p ∈ L
    · rw [ite_eq_left m,ite_eq_left (contains p m),actual p m]
      norm_num
    rw [ite_eq_right m,add_zero]
    by_cases xp : x ∈ p
    · rw [ite_eq_left xp]
      have c := card_union_add_card_inter (active L) p
      have u := card_le_univ (active L ∪ p)
      rw [Fintype.card_fin] at u
      have i : (2:ℝ) ≤ (active L ∩ p).card := by
        exact_mod_cast (show 2 ≤ (active L ∩ p).card by have := h.minimum p ps; omega)
      linarith [mul_le_mul_of_nonneg_right i (h.pos p ps).le]
    rw [ite_eq_right xp,add_zero]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast meet p ps xp) (h.pos p ps).le
  have c := sum_le_sum lo
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←sum_filter,←sum_filter,
    filter_mem_eq_inter,inter_eq_right.mpr subS,←mul_sum,←mul_sum] at c
  have lb := sum_le_sum (s := L) (fun p hp => (h.dense few).2 p (inL p hp))
  rw [sum_const,nsmul_eq_mul,four] at lb
  have up := total_cap h.cap (active L)
  rw [full] at up
  have xcap := h.cap x
  unfold load star at xcap
  norm_num at lb up
  linarith [h.low]

theorem nine : 9 ≤ (Original.fours s).card := by
  by_contra! small
  have few : (Original.fours s).card ≤ 8 := by omega
  refine (h.valid _ (filter_subset _ _) (fun p hp => (mem_filter.mp hp).2)
    (h.single few)).2 (h.dense few).1 ?_
  intro x
  by_contra! bad
  obtain ⟨L,sub,c⟩ := exists_subset_card_eq (show 4 ≤ (star (Original.fours s) x).card from bad)
  exact h.noStar few x L sub c

end Reduced
end Stars15.Envelope.Boundary
