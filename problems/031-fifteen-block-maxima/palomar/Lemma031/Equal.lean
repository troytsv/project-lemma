module

public import Lemma031.Count

@[expose] public section

open Finset
namespace Stars15.Envelope
open Original

structure Rare (s : Family) (w : Edge → ℕ) extends Physical s w 87 26 where
  few : (fours s).card ≤ 9

def rest (s : Family) := s \ fours s

namespace Rare
variable {s : Family} {w : Edge → ℕ} (h : Rare s w)
include h

theorem tight : (∀ q ∈ rest s, q.card = 5) ∧
    ∀ x, (∑ q ∈ star s x, w q) = 26 := by
  have l := h.five (by decide)
  have a := sum_le_sum l
  rw [← mul_sum,h.mass,sum_add_distrib,←sum_filter] at a
  have b := h.budget univ
  simp only [univ_inter,card_univ,Fintype.card_fin] at b
  have c : (∑ p ∈ s.filter (fun q => q.card = 4), w p) = 45 :=
    (forced87 h.toPhysical h.few).2.1
  have top : ∑ q ∈ s, q.card*w q = 390 := by omega
  constructor
  · intro q qr
    obtain ⟨qs,nf⟩ := mem_sdiff.mp qr
    have ne : q.card ≠ 4 := fun e => nf (mem_filter.mpr ⟨qs,e⟩)
    have eq := (sum_eq_sum_iff_of_le l).mp (by
      rw [←mul_sum,h.mass,sum_add_distrib,←sum_filter,top,c]; decide) q qs
    rw [ite_eq_right ne,add_zero] at eq
    exact (Nat.eq_of_mul_eq_mul_right (h.pos q qs) eq).symm
  · intro x
    apply (sum_eq_sum_iff_of_le (s := univ) (fun i _ => h.cap i)).mp _ x (mem_univ _)
    have eq := Inverse.incidences s univ w
    simp only [univ_inter] at eq
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
    exact eq.symm.trans top

theorem lim {r : Edge} (rf : r ∈ fours s) {p : Edge} (ps : p ∈ s) (nr : p ≠ r) :
    ((r ∩ p).card-1)*w p ≤ 2 := by
  obtain ⟨rs,rc⟩ := mem_filter.mp rf
  have lo (q : Edge) (qs : q ∈ s) :
      w q + (if r = q then 15 else 0) +
      (if p = q then ((r ∩ p).card-1)*w p else 0) ≤ (r ∩ q).card*w q := by
    have l := card_pos.mpr (h.hit r rs q qs)
    by_cases eq : r = q
    · subst q
      rw [ite_eq_left rfl,ite_eq_right nr,inter_self,rc,(forced87 h.toPhysical h.few).2.2 r rf]
    rw [ite_eq_right eq,add_zero]
    split
    · next e =>
        subst q
        rw [← one_add_mul,show 1 + ((r ∩ p).card-1) = (r ∩ p).card by omega]
    · rw [add_zero]; exact Nat.le_mul_of_pos_left _ l
  have b := (sum_le_sum lo).trans (h.budget r)
  simp only [sum_add_distrib,h.mass,sum_ite_eq,ps,rs,ite_true,rc] at b
  omega

theorem rows : Rows (fours s) := by
  obtain ⟨size,_,each⟩ := forced87 h.toPhysical h.few
  refine ⟨size,fun _ hp => (mem_filter.mp hp).2,?_⟩
  intro p hp q hq ne
  have hi := h.lim hp (mem_filter.mp hq).1 ne.symm
  rw [each q hq] at hi
  have := card_pos.mpr (h.hit p (mem_filter.mp hp).1 q (mem_filter.mp hq).1)
  omega

theorem deg3 : ∀ x, deg (fours s) x ≤ 3 := by
  apply rowDegrees (w := fun p => (w p : ℝ)) (k := 26) h.hit _ _ (by norm_num)
    _ (filter_subset _ _) h.rows
  · intro p _
    exact Nat.cast_nonneg _
  · intro i
    rw [load,← Nat.cast_sum]
    exact_mod_cast h.cap i
  · rw [← Nat.cast_sum,h.mass]
    norm_num

theorem loads (x : Site) :
    (∑ q ∈ star (rest s) x, w q) = if x ∈ active (fours s) then 11 else 26 := by
  have part : star (rest s) x = star s x \ star (fours s) x := by
    ext q
    simp only [star,rest,mem_filter,mem_sdiff]
    tauto
  have inc : star (fours s) x ⊆ star s x := fun p hp =>
    mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩
  have a : (∑ q ∈ star s x \ star (fours s) x, w q) +
      (∑ q ∈ star (fours s) x, w q) = 26 := (sum_sdiff inc).trans (h.tight.2 x)
  rw [sum_congr (s₁ := star (fours s) x) rfl (fun q hq =>
    (forced87 h.toPhysical h.few).2.2 q (mem_filter.mp hq).1),sum_const,smul_eq_mul,←part] at a
  split
  · next hx =>
      have c : (star (fours s) x).card = 3 := h.rows.three h.deg3 hx
      omega
  · next hx =>
      have c : ¬ 0 < (star (fours s) x).card := fun t => hx (mem_filter.mpr ⟨mem_univ _,t⟩)
      omega

end Rare
end Stars15.Envelope
