module

public import Lemma040.EPIncidence

@[expose] public section

namespace Capacity16.Pencil8
open Finset
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2200

variable {k v : Nat} {A : Family} {w : Mask → Nat} {S : Mask}

variable {O E : Finset Nat}

theorem directions (s : S ⊆ range 16) : bonus (range 4) S = (core S).card := by
  have each : ∀ x ∈ range 16, (∑ i ∈ range 4, if x ∈ lines i then 1 else 0 : Nat) =
      (if x ∈ range 12 then 1 else 0) := by decide +kernel
  calc
    _ = ∑ i ∈ range 4, ∑ x ∈ S, if x ∈ lines i then 1 else 0 := by
      simp only [← sum_filter,filter_mem_eq_inter,← card_eq_sum_ones,bonus]
    _ = ∑ x ∈ S, if x ∈ range 12 then 1 else 0 := by
      rw [sum_comm]
      exact sum_congr rfl (fun x hx => each x (s hx))
    _ = _ := by rw [← sum_filter,filter_mem_eq_inter,← card_eq_sum_ones,core]

theorem omitted (p : Plan A O E) (r : O.card = 3) (s : S ⊆ range 16)
    {i : Nat} (hi : i ∈ range 4) (out : i ∉ O) :
    (S ∩ lines i).card + bonus O S = (core S).card := by
  have eq : insert i O = range 4 := by
    apply eq_of_subset_of_card_le (insert_subset hi p.owners)
    rw [card_insert_of_notMem out,r,card_range]
  have a := directions s
  rw [← eq,bonus,sum_insert out] at a
  exact a

theorem lost_three (p : Plan A O E) (r : O.card = 3) (s : S ⊆ range 16) :
    (core S).card ≤ 3 + bonus O S := by
  have positive : 0 < (range 4 \ O).card := by
    rw [card_sdiff_of_subset p.owners,r,card_range]
    decide
  obtain ⟨i,hi⟩ := card_pos.mp positive
  obtain ⟨ir,no⟩ := mem_sdiff.mp hi
  have size : (S ∩ lines i).card ≤ 3 :=
    (card_le_card inter_subset_right).trans (line_size i ir).le
  rw [← omitted p r s ir no]
  exact Nat.add_le_add_right size _

theorem all_four (p : Plan A O E) (r : O.card = 3)
    (h : Weighted k v A w) (s : S ∈ A) (t : (tail S).card ≤ 1)
    (under : bonus O S < (core S).card) :
    ∀ i ∈ range 4, (S ∩ lines i).Nonempty := by
  intro i hi
  by_cases j : i ∈ O
  · exact owner_hit p h s t i j
  have eq := omitted p r (h.sub S s) hi j
  exact card_pos.mp (by omega)

theorem all_core (hits : ∀ i ∈ range 4, (S ∩ lines i).Nonempty) :
    ∀ i ∈ range 4, (core S ∩ lines i).Nonempty := by
  intro i hi
  obtain ⟨x,hx⟩ := hits i hi
  obtain ⟨xs,xl⟩ := mem_inter.mp hx
  have inc := (show ∀ j ∈ range 4, lines j ⊆ range 12 by decide +kernel) i hi
  exact ⟨x,mem_inter.mpr ⟨mem_inter.mpr ⟨xs,inc xl⟩,xl⟩⟩

theorem transverse (s : S ⊆ range 16) (u : (core S).card = 4)
    (hits : ∀ i ∈ range 4, (S ∩ lines i).Nonempty) : Free (core S) := by
  intro i hi inc
  have two : 2 ≤ (S ∩ lines i).card := by
    rw [inter_eq_right.mpr (Subset.trans inc core_le),line_size i hi]
    decide
  have z : (range 4).card + 1 ≤ bonus (range 4) S :=
    at_least_one_extra (f := fun j => (S ∩ lines j).card)
      (fun j hj => card_pos.mpr (hits j hj)) hi two
  rw [directions s,card_range,u] at z
  omega

theorem miss_extra (p : Plan A O E) (r : O.card = 3)
    (h : Weighted k v A w) (s : S ∈ A) (size : S.card = 4)
    (eq : core S = S) (sh : Shape S) (fr : Free S) (no : ¬(S ∩ ninth).Nonempty) :
    4 ≤ bonus O S := by
  have split := split_card (h.sub S s)
  obtain ⟨i,hi,abs⟩ := (sh.miss size fr no).2
  by_contra small
  have len : (core S).card = 4 := by rw [eq,size]
  exact abs (all_four p r h s (by omega) (by omega) i hi)

end Capacity16.Pencil8
