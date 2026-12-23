module

public import Lemma031.Omit
public import Lemma031.Slots

@[expose] public section

open Finset
namespace Stars15.Envelope
namespace Aff
variable {F Q : Family} {w : Edge → ℕ} (h : Aff F Q w)
include h

theorem impossible : False := by
  obtain ⟨f,ch⟩ := h.chooseTips
  obtain ⟨p,pe⟩ : (extra Q F).Nonempty := by
    by_contra! emp
    have a := h.totals.2
    rw [emp,sum_empty] at a
    contradiction
  obtain ⟨A,B,d,a⟩ := ch p pe
  have dm : d ∈ used Q F := mem_filter.mpr ⟨mem_univ _,a.da,p,pe,td a⟩
  have count := card_pos.mpr (show (used Q F).Nonempty from ⟨d,dm⟩)
  have ab := union_subset (h.old a.a) (h.old a.b)
  have large : ¬ ∀ q ∈ extra Q F, ∀ C D e, Tip F q C D (f q) e → C ∪ D ⊆ A ∪ B := by
    intro small
    have l := h.pay (A ∪ B) ab (by
      intro q qe
      obtain ⟨C,D,e,b⟩ := ch q qe
      exact ⟨C,D,f q,e,b,small q qe C D e b⟩)
    have c := card_union_le A B
    rw [a.a.1,a.b.1] at c
    omega
  push Not at large
  obtain ⟨q,qe,C,D,e,b,out⟩ := large
  have de : e ≠ d := by
    intro eq
    subst e
    exact out (h.same qe b pe a)
  have db : D ≠ B := by
    intro eq
    subst D
    exact out (by rw [h.fixed ch qe b pe a])
  have em : e ∈ used Q F := mem_filter.mpr ⟨mem_univ _,b.da,q,qe,td b⟩
  have ge : 2 ≤ (used Q F).card := by
    have t := card_le_card (insert_subset em (singleton_subset_iff.mpr dm))
    rwa [card_insert_of_notMem (show e ∉ ({d} : Edge) from fun x => de (mem_singleton.mp x)),
      card_singleton] at t
  have c := h.slots pe a qe b
  have l := h.pay (A ∪ B ∪ (C ∪ D))
    (union_subset ab (union_subset (h.old b.a) (h.old b.b))) (by
      intro r re
      obtain ⟨E,H,j,t⟩ := ch r re
      exact ⟨E,H,f r,j,t,h.twoPairs ch pe a qe b db.symm re t⟩)
  omega

end Aff

theorem ten87 {s : Family} {w : Edge → ℕ} (h : Physical s w 87 26) :
    10 ≤ (Original.fours s).card := by
  by_contra! few
  exact (show Rare s w from ⟨h,by omega⟩).frame.impossible

end Stars15.Envelope
