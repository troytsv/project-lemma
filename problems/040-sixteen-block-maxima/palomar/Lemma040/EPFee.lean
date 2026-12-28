module

public import Lemma040.EPDirections

@[expose] public section

namespace Capacity16.Pencil8
open Finset
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2200

variable {k v : Nat} {A : Family} {w : Mask → Nat} {S : Mask}

variable {O E : Finset Nat}

/-- Doubled prices express the half-unit correction for repeated owners. -/
def price (O E : Finset Nat) (S : Mask) : Nat :=
  (30-8*O.card)*(core S).card + 2*bonus O S +
    (6+3*(3-O.card-E.card))*(tail S).card + 6*useEdge E S

private theorem test_min {r e u t b z : Nat} (ct : r+e ≤ 3)
    (small : u = 3) (minT : 2 ≤ t) (cross : e ≤ z)
    (alt : 3 ≤ t ∨ 3 ≤ b ∨ e+1 ≤ z) :
    126-30*r ≤ (30-8*r)*u + 2*b + (6+3*(3-r-e))*t + 6*z := by
  subst u
  rcases alt with ht | hb
  · have := Nat.mul_le_mul_left (6+3*(3-r-e)) ht
    omega
  have := Nat.mul_le_mul_left (6+3*(3-r-e)) minT
  omega

private theorem larger_min {r e u t b z : Nat} (ct : r+e ≤ 3)
    (core4 : 4 ≤ u) (big : 5 ≤ u+t) (own : t ≤ 1 → r ≤ b) :
    126-30*r ≤ (30-8*r)*u + 2*b + (6+3*(3-r-e))*t + 6*z := by
  have h4 := Nat.mul_le_mul_left (30-8*r) core4
  have ext := Nat.mul_le_mul_right t (show 6 ≤ 6+3*(3-r-e) by omega)
  by_cases ht : t ≤ 1
  · have own := own ht
    by_cases h5 : 5 ≤ u
    · have := Nat.mul_le_mul_left (30-8*r) h5
      omega
    omega
  omega

theorem big_price (p : Plan A O E) (h : Weighted k v A w) (s : S ∈ A)
    (sh : Shape (core S)) (big : 5 ≤ S.card) :
    126-30*O.card ≤ price O E S := by
  have ct := p.count
  have split := split_card (h.sub S s)
  have lower := sh.lower
  by_cases hc : (core S).card = 3
  · have ext : 2 ≤ (tail S).card := by omega
    apply test_min ct hc ext
    · by_cases t : (tail S).card = 2
      · exact (test_bonus p s (triple_test (h.sub S s) sh hc t)).1
      exact tail_bonus p (by omega)
    · by_cases t : (tail S).card = 2
      · exact Or.inr (test_bonus p s (triple_test (h.sub S s) sh hc t)).2
      exact Or.inl (by omega)
  exact larger_min ct (by omega) (by omega) (owner_bonus p h s)

theorem four_price (p : Plan A O E) (h : Weighted k v A w) (s : S ∈ A)
    (size : S.card = 4) (eq : core S = S) (sh : Shape S) (fr : Free S) :
    126-30*O.card + (if O.card = 3 then (if (S ∩ ninth).Nonempty then 0 else 2)
      else 0) ≤ price O E S + 6 := by
  have split := split_card (h.sub S s)
  have u : (core S).card = 4 := by rw [eq,size]
  have t : (tail S).card = 0 := by omega
  have b := owner_bonus p h s (by omega)
  have ct := p.count
  rw [price,u,t,Nat.mul_zero]
  by_cases r : O.card = 3
  · rw [ite_eq_left r]
    by_cases ab : (S ∩ ninth).Nonempty
    · rw [ite_eq_left ab]
      omega
    have more := miss_extra p r h s size eq sh fr ab
    rw [ite_eq_right ab]
    omega
  rw [ite_eq_right r]
  omega

end Capacity16.Pencil8
