module

public import Lemma031.NoEight
public import Lemma031.Price78

@[expose] public section

open Finset
namespace Stars15.Envelope

structure Physical (s : Family) (w : Edge → ℕ) (v k : ℕ) : Prop where
  hit : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty
  pos : ∀ p ∈ s, 0 < w p
  mass : ∑ p ∈ s, w p = v
  cap : ∀ x, (∑ p ∈ star s x, w p) ≤ k

namespace Physical
variable {s : Family} {w : Edge → ℕ} {v k : ℕ} (h : Physical s w v k)
include h

theorem budget (B : Edge) : ∑ q ∈ s, (B ∩ q).card * w q ≤ B.card*k := by
  rw [Inverse.incidences]
  have u := sum_le_sum (s := B) (fun i _ => h.cap i)
  rwa [sum_const,smul_eq_mul] at u

theorem point {p : Edge} (ps : p ∈ s) :
    v + (p.card-1)*w p ≤ p.card*k := by
  have lo (q : Edge) (qs : q ∈ s) :
      w q + (if p = q then (p.card-1)*w p else 0) ≤ (p ∩ q).card * w q := by
    have l := card_pos.mpr (h.hit p ps q qs)
    split
    · next eq =>
        subst q
        rw [inter_self] at l ⊢
        rw [← one_add_mul,show 1 + (p.card - 1) = p.card by omega]
    · rw [add_zero]; exact Nat.le_mul_of_pos_left _ l
  have b := (sum_le_sum lo).trans (h.budget p)
  simpa only [sum_add_distrib,h.mass,sum_ite_eq,ps,ite_true] using b

theorem five (den : 3*k < v) (p : Edge) (ps : p ∈ s) :
    5*w p ≤ p.card*w p + (if p.card = 4 then w p else 0) := by
  have sz : 4 ≤ p.card := by
    by_contra! lt
    have := Nat.mul_le_mul_right k (show p.card ≤ 3 by omega)
    have := h.point ps
    omega
  split
  · next eq => rw [eq]; omega
  · next ne => rw [add_zero]; exact Nat.mul_le_mul_right _ (by omega)

theorem total (den : 3*k < v) :
    5*v ≤ 15*k + ∑ p ∈ Original.fours s, w p := by
  have a := sum_le_sum (h.five den)
  rw [← mul_sum,h.mass,sum_add_distrib,←sum_filter] at a
  have b := h.budget univ
  simp only [univ_inter,card_univ,Fintype.card_fin] at b
  exact a.trans (Nat.add_le_add_right b _)

theorem copies (p : Edge) (pf : p ∈ Original.fours s) : v + 3*w p ≤ 4*k := by
  have a := h.point (mem_filter.mp pf).1
  rw [(mem_filter.mp pf).2] at a
  exact a

end Physical
open Original
variable {s : Family} {w : Edge → ℕ}

theorem ten57 (h : Physical s w 57 17) : 10 ≤ (fours s).card := by
  have a := h.total (by decide)
  have b := sum_le_sum (s := fours s) (fun p hp => show w p ≤ 3 by
    have := h.copies p hp
    omega)
  rw [sum_const,smul_eq_mul] at b
  omega

theorem forced87 (h : Physical s w 87 26) (few : (fours s).card ≤ 9) :
    (fours s).card = 9 ∧ (∑ p ∈ fours s, w p) = 45 ∧ ∀ p ∈ fours s, w p = 5 := by
  have a := h.total (by decide)
  have bound (p : Edge) (hp : p ∈ fours s) : w p ≤ 5 := by
    have := h.copies p hp
    omega
  have b := sum_le_sum bound
  rw [sum_const,smul_eq_mul] at b
  exact ⟨by omega,by omega,(sum_eq_sum_iff_of_le bound).mp (by rw [sum_const,smul_eq_mul]; omega)⟩

end Stars15.Envelope
