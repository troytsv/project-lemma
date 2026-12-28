module

public import Lemma040.EPFee
public import Lemma040.EPSecond

@[expose] public section

namespace Capacity16.Pencil8
open Finset
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2200

variable {k v : Nat} {A : Family} {w : Mask → Nat} {S : Mask}

variable {O E : Finset Nat}

private theorem capacity (h : Weighted k v A w) {I : Finset Nat} {l : Nat}
    (F : Nat → Mask) (inside : ∀ i ∈ I, F i ⊆ range 16) (size : ∀ i ∈ I, (F i).card = l) :
    (∑ T ∈ A, (∑ i ∈ I, (T ∩ F i).card) * w T) ≤ (I.card*l)*k := by
  simp only [sum_mul]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ I, l*k := by
      refine sum_le_sum fun i hi => ?_
      have lim := h.on_mask (F i) (inside i hi)
      rwa [size i hi] at lim
    _ = _ := by rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_assoc]

private theorem coordinate_bounds (p : Plan A O E) (h : Weighted k v A w) :
    (∑ T ∈ A, (core T).card*w T) ≤ 12*k ∧
    (∑ T ∈ A, bonus O T*w T) ≤ O.card*3*k ∧
    (∑ T ∈ A, (tail T).card*w T) ≤ 4*k ∧
    (∑ T ∈ A, useEdge E T*w T) ≤ E.card*2*k := by
  have rows : ∀ i ∈ range 4, lines i ⊆ range 16 := by decide +kernel
  have ex : outs ⊆ range 16 := by decide
  refine ⟨?_,capacity h lines (fun i hi => rows i (p.owners hi))
    (fun i hi => line_size i (p.owners hi)),?_,capacity h Pencil7.edge
    (fun e he => Subset.trans (edge_in e (p.picked he)) ex)
    (fun e he => edge_card e (p.picked he))⟩
  · simpa only [core,card_range] using h.on_mask (range 12) (by decide)
  · simpa only [tail,show outs.card = 4 by decide] using h.on_mask outs ex

private theorem cost {r e : Nat} (ct : r+e ≤ 3) :
    (30-8*r)*12 + 2*(r*3) + (6+3*(3-r-e))*4 + 6*(e*2) = 420-102*r := by
  omega

theorem budget (p : Plan A O E) (h : Weighted k v A w) :
    (∑ T ∈ A, price O E T*w T) ≤ (420-102*O.card)*k := by
  obtain ⟨u,b,t,z⟩ := coordinate_bounds p h
  have c := Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left (30-8*O.card) u) (Nat.mul_le_mul_left 2 b))
    (Nat.mul_le_mul_left (6+3*(3-O.card-E.card)) t)) (Nat.mul_le_mul_left 6 z)
  rw [← cost p.count]
  simp only [price,Nat.add_mul,sum_add_distrib,Nat.mul_assoc,← mul_sum]
  simpa only [Nat.mul_assoc,Nat.add_mul] using c

theorem budget_second (p : Plan A O E) (r : O.card = 3) (h : Weighted k v A w) :
    (∑ T ∈ A, second O T*w T) ≤ 45*k := by
  obtain ⟨u,b,t,_⟩ := coordinate_bounds p h
  have c := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 u) b) (Nat.mul_le_mul_left 3 t)
  rw [r] at c
  simp only [second,Nat.add_mul,sum_add_distrib,Nat.mul_assoc,← mul_sum]
  exact c.trans (by omega)

end Capacity16.Pencil8
