import CoastPassShelf
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000


theorem fork (sz : Bounds a c k n) (h : Shelf a c k n i j P)
    (l : 2≤x) (u : x<k+n) (p : P (3*a+x)) :
    Answer a c P (3*a+x) (3*a+1) := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  have :=h.l;have :=h.u;have :=h.ij;have :=h.v
  have d:=(h.q x (by omega)).mp p
  let R := duo a c P (3*a+x) (3*a+1)
  have q (y) (b : y<a) : R (3*a+y) ↔ y≠1 ∧ y≠i ∧ y≠j ∧ y≠x ∧ (y≠k+n ∨ P (4*a)) := by
    unfold R duo cut D
    rw [h.q y b]
    constructor
    · rintro ⟨⟨⟨u,v,g⟩,t⟩,r⟩;exact ⟨by omega,u,v,by omega,g⟩
    rintro ⟨q,u,v,t,g⟩;exact ⟨⟨⟨u,v,g⟩,by omega⟩,by omega⟩
  refine ⟨p,⟨(h.q 1 (by omega)).mpr (by omega),by unfold D;omega⟩,?_⟩
  change Loss a c off R
  refine matched sz (CrestPass.kept sz.toSize h.f (by omega) (by omega))
    ((q 0 (by omega)).mpr (by omega)) ?_ ?_ ?_ ?_
  · intro t v
    by_cases w : t<4*a
    · omega
    obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤t)
    have :=h.t z v.1.1;have :=v.2;unfold D at this;omega
  · rw [Nat.add_assoc,q _ (by omega)]
    refine ⟨fun p=>⟨by omega,by omega,by omega,by omega,.inr p.1.1⟩,?_⟩
    rintro ⟨_,_,_,_,p|p⟩
    · contradiction
    exact ⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩
  · have e : CrestPass.hole a R 1 := fun p=>((q _ (by omega)).mp p).1 rfl
    have b (z) (v : 2≤z) (r : z<k+n) : CrestPass.hole a R z ↔ z=i ∨ z=j ∨ z=x := by
      unfold CrestPass.hole
      rw [q z (by omega)]
      omega
    rw [Rim.popAdd _ (j:=2) (by omega) (by omega), grow _ (by omega),
        pop0 (by intro i l u;omega),bit1 e,countThree h.l h.ij h.v l u d.1 d.2.1 b]
    decide
  apply maxTwo (i:=j) (j:=x)
  intro z v r g
  apply Classical.byContradiction;intro h'
  exact g ((q z (by omega)).mpr (by omega))

#print axioms fork
end
end Screen.Coast.Narrow
