module

public import Lemma040.EPDirections
public import Lemma040.EPFull

@[expose] public section

namespace Capacity16.Pencil8
open Finset
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2200

variable {k v : Nat} {A : Family} {w : Mask → Nat} {S : Mask}

variable {O E : Finset Nat}

/-- With three owners the unique unowned direction costs two instead of three. -/
def second (O : Finset Nat) (S : Mask) : Nat :=
  2*(core S).card + bonus O S + 3*(tail S).card

private theorem expensive_exterior (p : Plan A O E) (r : O.card = 3)
    (h : Weighted k v A w) (s : S ∈ A) (sh : Shape (core S))
    (ext : 2 ≤ (tail S).card) : 15 ≤ second O S := by
  have low := sh.lower
  have loss := lost_three p r (h.sub S s)
  unfold second
  by_cases u : (core S).card = 3
  · by_cases t : (tail S).card = 2
    · have z := (test_bonus p s (triple_test (h.sub S s) sh u t)).2
      have ce : E = ∅ := card_eq_zero.mp (by have := p.count; omega)
      have zero : useEdge E S = 0 := by rw [useEdge,ce,sum_empty]
      omega
    omega
  omega

private theorem cheap_contains (p : Plan A O E) (r : O.card = 3)
    (h : Weighted k v A w) (s : S ∈ A) (sh : Shape (core S))
    (big : 5 ≤ S.card) (present : ninth ∈ A) (cheap : second O S < 15) :
    ∃ F ∈ nine, F ⊆ S := by
  have t : (tail S).card ≤ 1 := by
    by_contra more
    exact (Nat.not_le_of_gt cheap) (expensive_exterior p r h s sh (by omega))
  have split := split_card (h.sub S s)
  have b := owner_bonus p h s t
  unfold second at cheap
  have every := all_four p r h s t (by omega)
  have touch : (core S ∩ ninth).Nonempty := by
    obtain ⟨x,hx⟩ := h.meet S s ninth present
    obtain ⟨xs,xn⟩ := mem_inter.mp hx
    have sub : ninth ⊆ range 12 := by decide
    exact ⟨x,mem_inter.mpr ⟨mem_inter.mpr ⟨xs,sub xn⟩,xn⟩⟩
  by_cases four : (core S).card = 4
  · exact ⟨core S,sh.full four (transverse (h.sub S s) four every) touch,core_le⟩
  obtain ⟨F,hf,fs⟩ := sh.five (by omega) touch (all_core every)
  exact ⟨F,hf,Subset.trans fs core_le⟩

theorem second_price (p : Plan A O E) (r : O.card = 3) (h : Weighted k v A w)
    (s : S ∈ A) (sh : Shape (core S)) (size : 4 ≤ S.card)
    (present : ninth ∈ A) (free : ∀ F ∈ Weighted.fours A, Free F)
    (shape : ∀ F ∈ Weighted.fours A, Shape F) :
    15 ≤ second O S + 4*rebate S := by
  by_cases cheap : second O S < 15
  · have t : (tail S).card ≤ 1 := by
      by_contra more
      exact (Nat.not_le_of_gt cheap) (expensive_exterior p r h s sh (by omega))
    have b := owner_bonus p h s t
    have split := split_card (h.sub S s)
    have fee : 11 ≤ second O S := by unfold second; omega
    have covered : ∃ F ∈ nine, F ⊆ S := by
      by_cases four : S.card = 4
      · have f : S ∈ Weighted.fours A := mem_filter.mpr ⟨s,four⟩
        exact ⟨S,(shape S f).full four (free S f) (h.meet S s ninth present),Subset.rfl⟩
      exact cheap_contains p r h s sh (by omega) present cheap
    have spare := rebate_pos covered
    omega
  omega

end Capacity16.Pencil8
