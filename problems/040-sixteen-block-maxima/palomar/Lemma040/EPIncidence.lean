module

public import Lemma040.EPPlan

@[expose] public section

namespace Capacity16.Pencil8
open Finset
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2200

variable {k v : Nat} {A : Family} {w : Mask → Nat} {S : Mask}

open Pencil7 (edge test)
variable {O E : Finset Nat}

def bonus (O : Finset Nat) (S : Mask) : Nat := ∑ i ∈ O, (S ∩ lines i).card
def useEdge (E : Finset Nat) (S : Mask) : Nat := ∑ e ∈ E, (S ∩ edge e).card

theorem at_least {I : Finset Nat} {f : Nat → Nat} (h : ∀ i ∈ I, 1 ≤ f i) :
    I.card ≤ ∑ i ∈ I, f i := by
  rw [card_eq_sum_ones]
  exact sum_le_sum h

theorem at_least_one_extra {I : Finset Nat} {f : Nat → Nat} (h : ∀ i ∈ I, 1 ≤ f i)
    {x : Nat} (hx : x ∈ I) (extra : 2 ≤ f x) :
    I.card + 1 ≤ ∑ i ∈ I, f i := by
  calc
    _ = ∑ i ∈ I, (1 + (if i = x then 1 else 0 : Nat)) := by
      rw [sum_add_distrib,sum_ite_eq',ite_eq_left hx,← card_eq_sum_ones]
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      by_cases eq : i = x
      · rw [ite_eq_left eq,eq]
        exact extra
      rw [ite_eq_right eq,add_zero]
      exact h i hi

private theorem opposed : ∀ j ∈ range 3, Disjoint (edge (2*j)) (edge (2*j+1)) := by
  decide +kernel

private theorem outside {i e : Nat} (he : e ∈ range 6)
    (meet : (S ∩ test i e).Nonempty) (miss : ¬(S ∩ lines i).Nonempty) :
    ∃ x ∈ tail S, x ∈ edge e := by
  obtain ⟨x,hx⟩ := meet
  obtain ⟨xs,xt⟩ := mem_inter.mp hx
  have xe := (mem_union.mp xt).resolve_left (fun p => miss ⟨x,mem_inter.mpr ⟨xs,p⟩⟩)
  exact ⟨x,mem_inter.mpr ⟨xs,edge_in e he xe⟩,xe⟩

/-- With at most one exterior label, the two opposite tests force a core contact. -/
theorem owner_hit (p : Plan A O E) (h : Weighted k v A w) (s : S ∈ A)
    (t : (tail S).card ≤ 1) : ∀ i ∈ O, (S ∩ lines i).Nonempty := by
  intro i hi
  obtain ⟨j,hj,u,z⟩ := p.both i hi
  have jb := mem_range.mp hj
  by_contra b
  obtain ⟨x,hx,xe⟩ := outside (e := 2*j) (mem_range.mpr (by omega)) (h.meet S s _ u) b
  obtain ⟨y,hy,ye⟩ := outside (e := 2*j+1) (mem_range.mpr (by omega)) (h.meet S s _ z) b
  have neq : x ≠ y := fun he => disjoint_left.mp (opposed j hj) (he ▸ xe) ye
  have many : 2 ≤ (tail S).card := by
    rw [← card_pair neq]
    exact card_le_card (insert_subset hx (singleton_subset_iff.mpr hy))
  omega

theorem owner_bonus (p : Plan A O E) (h : Weighted k v A w) (s : S ∈ A)
    (t : (tail S).card ≤ 1) : O.card ≤ bonus O S :=
  at_least fun i hi => card_pos.mpr (owner_hit p h s t i hi)

theorem test_bonus (p : Plan A O E) (s : S ∈ A) (z : S ∈ Pencil7.tests) :
    E.card ≤ useEdge E S ∧ (3 ≤ bonus O S ∨ E.card+1 ≤ useEdge E S) := by
  obtain ⟨meet,hit⟩ := p.price S s z
  have m : ∀ e ∈ E, 1 ≤ (S ∩ edge e).card := fun e he => card_pos.mpr (meet e he)
  refine ⟨at_least m,?_⟩
  rcases hit with ⟨i,hi,yes⟩ | ⟨e,he,yes⟩
  · left
    have three : 3 ≤ (S ∩ lines i).card := by
      rw [inter_eq_right.mpr yes,line_size i (p.owners hi)]
    exact three.trans (single_le_sum (f := fun j => (S ∩ lines j).card) (fun _ _ => Nat.zero_le _) hi)
  · right
    apply at_least_one_extra m he
    rw [inter_eq_right.mpr yes,edge_card e (p.picked he)]

theorem tail_bonus (p : Plan A O E) (t : 3 ≤ (tail S).card) : E.card ≤ useEdge E S :=
  at_least fun _ he => card_pos.mpr (exterior_three (p.picked he) t)

end Capacity16.Pencil8
