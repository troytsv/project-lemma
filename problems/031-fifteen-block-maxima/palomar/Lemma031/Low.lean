module

public import Lemma031.Normalize

@[expose] public section

open Finset
namespace Stars15.Envelope.Boundary
open Stars15.Inverse

open Original
namespace Reduced
variable {s : Family} {w : Edge → ℝ} (h : Reduced s w)
include h

theorem minimum (p : Edge) (ps : p ∈ s) : 4 ≤ p.card := by
  have b := extra_cap h.hit (fun p hp => (h.pos p hp).le) h.cap ps (t:=∅) (empty_subset _) 0 (by simp)
  simp only [sum_empty,mul_zero,add_zero] at b
  by_contra! lt
  have u : (p.card:ℝ) ≤ 3 := by exact_mod_cast (show p.card ≤ 3 by omega)
  linarith [h.low]

theorem weight (p : Edge) (pf : p ∈ fours s) : w p ≤ 17 := by
  obtain ⟨ps,four⟩ := mem_filter.mp pf
  have b := extra_cap h.hit (fun p hp => (h.pos p hp).le) h.cap ps (singleton_subset_iff.mpr ps) 3 (by
    intro q hq
    rw [mem_singleton.mp hq,inter_self,four])
  rw [sum_singleton,four] at b
  norm_num at b
  linarith [h.low]

theorem floor : 135 ≤ ∑ p ∈ fours s, w p := by
  have a := total_cap h.cap univ
  simp only [univ_inter,card_univ,Fintype.card_fin] at a
  norm_num at a
  have lo (p : Edge) (ps : p ∈ s) : 5*w p ≤ p.card*w p + (if p.card = 4 then w p else 0) := by
    split
    · next e => rw [e]; norm_num; linarith
    · next e =>
      rw [add_zero]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show 5 ≤ p.card by have := h.minimum p ps; omega)) (h.pos p ps).le
  have b := sum_le_sum lo
  rw [←mul_sum,sum_add_distrib,←sum_filter] at b
  unfold fours
  linarith [h.low]

theorem dense (few : (fours s).card ≤ 8) :
    (fours s).card = 8 ∧ (∀ p ∈ fours s, 16 ≤ w p) := by
  have top := sum_le_sum h.weight
  rw [sum_const,nsmul_eq_mul] at top
  have lo := h.floor
  have c : (fours s).card = 8 := by
    by_contra! bad
    have : ((fours s).card:ℝ) ≤ 7 := by exact_mod_cast (show (fours s).card ≤ 7 by omega)
    linarith
  refine ⟨c,?_⟩
  intro p pf
  have t := sum_le_sum (s := (fours s).erase p) (fun q hq => h.weight q (mem_erase.mp hq).2)
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem pf,c] at t
  norm_num at t
  rw [←add_sum_erase _ _ pf] at lo
  linarith

theorem single (few : (fours s).card ≤ 8) (p : Edge) (pf : p ∈ fours s)
    (q : Edge) (qf : q ∈ fours s) (ne : p ≠ q) : (p ∩ q).card = 1 := by
  obtain ⟨ps,fp⟩ := mem_filter.mp pf
  have qs := (mem_filter.mp qf).1
  have hit := card_pos.mpr (h.hit p ps q qs)
  by_contra bad
  have lo (r : Edge) (rs : r ∈ s) :
      w r + ((if p = r then 3 * w r else 0) + (if q = r then w r else 0)) ≤
      (p ∩ r).card * w r := by
    by_cases a : p = r
    · subst r
      rw [inter_self,fp,ite_eq_left rfl,ite_eq_right ne.symm]
      norm_num
      linarith
    rw [ite_eq_right a,zero_add]
    by_cases b : q = r
    · subst r
      rw [ite_eq_left rfl,←two_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast
        (show 2 ≤ (p ∩ q).card by omega)) (h.pos q qs).le
    rw [ite_eq_right b,add_zero]
    exact le_mul_of_one_le_left (h.pos r rs).le
      (by exact_mod_cast (show 1 ≤ (p ∩ r).card from card_pos.mpr (h.hit p ps r rs)))
  have b := (sum_le_sum lo).trans (total_cap h.cap p)
  simp only [sum_add_distrib,sum_ite_eq,ps,qs,ite_true,fp] at b
  norm_num at b
  linarith [h.low,(h.dense few).2 p pf,(h.dense few).2 q qf]

end Reduced
end Stars15.Envelope.Boundary
