import CoastPassDTurn
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000


theorem lowD (sz : Bounds a c k n) (f : Room a c (3*a) P) (q0 : P (3*a))
    (q1 : P (3*a+1)) (x : Nat) (b : x≤2*a+k ∨ x=3*a) :
    ¬goodAt a c off P x := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  have g : Room a c (3*a+1) P := by
    refine ⟨f.toReady,?_⟩
    intro z v u
    by_cases h : z<3*a
    · exact f.haveAt _ v h
    rwa [show z=3*a by omega]
  by_cases h : x=3*a
  · subst x;exact (CoastPass.zero sz.toSize sz.e g (by omega)).reject
  by_cases t : x<2*a
  · intro p;exact g.clear sz.toSize (by omega) ⟨x,t,p⟩
  obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 2*a≤x)
  by_cases c0 : v=0
  · subst v;exact (CoastPass.basePair sz.toSize sz.e f).reject
  by_cases c1 : v=1
  · subst v
    exact (CoastPass.pairD sz.toSize sz.e f (by omega) (by omega)
      fun i h=>by rw [show i=0 by omega];exact q0).reject
  by_cases cn : v=n
  · subst v
    exact ((CoastPass.basePair sz.toSize sz.e f).flip (by unfold D;omega)).reject
  by_cases lo : v<n
  · by_cases e : pop P (3*a+1) (3*a+v)%2=1
    · exact (counter sz f q0 q1 (by omega) lo (y:=v+1) (.inl ⟨rfl,e⟩)).reject
    exact (counter sz f q0 q1 (by omega) lo (y:=v-1) (.inr ⟨by omega,by omega⟩)).reject
  exact (CoastPass.plain sz.toSize sz.e f (by omega) (by omega)).reject

structure Shelf (a c k n i j : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  l : 2≤i
  u : i≤n
  ij : i<j
  v : j<k+n
  q : ∀ z, z<a → (P (3*a+z) ↔ z≠i ∧ z≠j ∧ (z≠k+n ∨ P (4*a)))
  t : ∀ z, P (4*a+z) → z<i
  e : pop P (4*a+1) (4*a+i)%2=0

def trim (a : Nat) (P : Board) : Board := fun y=>P y ∧ y≤4*a

theorem clipped (sz : Bounds a c k n) (h : Shelf a c k n i j P) :
    Loss a c off (trim a P) := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  have :=h.l;have :=h.u;have :=h.ij;have :=h.v
  have g : Room a c (3*a) (trim a P) := by
    refine ⟨⟨⟨fun x p=>h.f.ok.1 _ p.1,?_⟩,fun x l u=>⟨h.f.gen _ l u,by omega⟩⟩,
      fun x l u=>⟨h.f.haveAt _ l u,by omega⟩⟩
    rintro y ⟨b,t⟩ z w d e
    exact ⟨h.f.ok.2 y b z w d e,by omega⟩
  have bh (z) (l : 1≤z) (u : z<k+n) :
      CrestPass.hole a (trim a P) z ↔ z=i ∨ z=j := by
    unfold CrestPass.hole trim
    rw [h.q z (by omega)]
    omega
  refine matched sz g ⟨(h.q 0 (by omega)).mpr (by omega),by omega⟩ (fun _ p=>p.2) ?_ ?_ ?_
  · unfold trim
    rw [Nat.add_assoc, h.q _ (by omega)]
    constructor
    · rintro ⟨p,_⟩; exact ⟨⟨by omega,by omega,.inr p⟩,by omega⟩
    rintro ⟨⟨_,_,p|p⟩,_⟩
    · contradiction
    exact ⟨p,by omega⟩
  · rw [Rim.popAdd _ (j:=2) (by omega) (by omega),
      pop0 (by intro z l u p;have :=(bh z l (by omega)).mp p;omega), Nat.zero_add,
      countTwo h.l (by omega) (by omega) h.v (by omega : i≠j) (fun z l u=>bh z (by omega) u)]
    decide
  apply maxTwo (i:=i) (j:=j)
  intro z l u p
  exact (bh z (by omega) (by omega)).mp p

theorem low (sz : Bounds a c k n) (h : Shelf a c k n i j P) (x : Nat) (b : x≤3*a) :
    ¬goodAt a c off P x := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  have :=h.l;have :=h.u;have :=h.ij;have :=h.v
  by_cases r : x≤2*a+k ∨ x=3*a
  · exact lowD sz h.f ((h.q 0 (by omega)).mpr (by omega)) ((h.q 1 (by omega)).mpr (by omega)) x r
  have t : cut a c P x=cut a c (trim a P) x := by
    funext z;apply propext
    refine ⟨fun p=>⟨⟨p.1,?_⟩,p.2⟩,fun p=>⟨p.1.1,p.2⟩⟩
    by_cases l : z<4*a
    · omega
    obtain ⟨w,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤z)
    have d:=p.2;unfold D at d;have :=h.t w p.1;omega
  rintro ⟨p,d⟩
  exact (recursion.mp (clipped sz h)).2 ⟨x,⟨p,by omega⟩,by rwa [←t]⟩

#print axioms lowD
#print axioms low
end
end Screen.Coast.Narrow
