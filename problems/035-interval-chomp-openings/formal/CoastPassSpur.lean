import CoastPassFlexFinal
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000


namespace Shore
variable {l m u : Nat}


structure Spur (a c n i : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  q : ∀ z, z≤i → P (3*a+z)
  mid : ∀ z, n<z → z≤a → P (3*a+z)
  l : 2≤i
  u : i<n
  e : i%2=0
  cap : ∀ z, P z → z≤4*a ∨ 4*a+i≤z ∧ z≤4*a+n ∨ z=5*a
  first : P (4*a+i)
  tip : P (5*a)
  left : pop P (4*a+2) (4*a+n+1)%2=1
  even : pop P (3*a+i+1) (3*a+n+1)%2=0
  d : Narrow.even a P

theorem Spur.pair (s : Bounds a c k n) (h : Spur a c n i P) (l : 3*a+i<x) (u : x≤3*a+n)
    (p : P x) : ∃ y, 3*a+i<y ∧ y≤3*a+n ∧ cut a c P x y ∧
      Spur a c n i (duo a c P x y) ∧
      pop (duo a c P x y) (3*a+i+1) (3*a+n+1)<pop P (3*a+i+1) (3*a+n+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.l;have :=h.u;have :=h.e
  obtain ⟨z,b,t,v,e⟩:=popOther (by omega) (by omega) p h.even
  have r : cut a c P x z := ⟨v,by unfold D;omega⟩
  have ge := monoPop (l:=3*a+i+1) (cut a c P x) (by omega : z+1≤3*a+n+1)
  rw [grow _ (by omega),bit1 r] at ge
  obtain ⟨y,m,w,g,no⟩:=popMin (show pop (cut a c P x) (3*a+i+1) (3*a+n+1)≠0 by omega)
  have ne : x≠y := by have :=g.2;unfold D at this;omega
  let R:=duo a c P x y
  have d₁:=popDrop (Q:=cut a c P x) (by omega : 3*a+i+1≤x) (by omega : x<3*a+n+1) p
    (by intro z l u;unfold cut D;exact and_congr_right fun _=>by omega)
  have d₂:=popDrop (Q:=R) m w g (by intro z l u;unfold R duo cut D;exact and_congr_right fun _=>by omega)
  have q : R (4*a+i) := ⟨⟨h.first,by unfold D;omega⟩,by unfold D;omega⟩
  refine ⟨y,by omega,by omega,g,?_,by change pop R _ _ < _;omega⟩
  have par:=h.even
  refine ⟨CrestPass.kept s.toSize h.f (by omega) (by omega),
    fun _ u=>⟨⟨h.q _ u,by unfold D;omega⟩,by unfold D;omega⟩,
    fun _ l u=>⟨⟨h.mid _ l u,by unfold D;omega⟩,by unfold D;omega⟩,h.l,h.u,h.e,
    fun z p=>h.cap z p.1.1,q,⟨⟨h.tip,by unfold D;omega⟩,by unfold D;omega⟩,?_,
    by change pop R _ _ %2=0;omega,two (by omega) (by omega) (by omega) (by omega) p g.1 ne h.d c⟩
  rw [popSingle (by omega) (by omega) q]
  intro z b t p
  have z':=h.cap z p.1.1
  have r : z<4*a+i+1 := by
    apply Nat.lt_of_not_ge;intro v
    have h':=p.2;unfold D at h'
    apply no (3*a+i+1) (by omega) (by omega)
    exact Islands.down s (P:=cut a c P x)
      ⟨h.f.toReady.keep s.toSize (by omega),fun _ l u=>⟨h.f.haveAt _ l u,by unfold D;omega⟩⟩
      p.1 (by omega) (by unfold D;omega)
  omega

#print axioms Spur.pair

end Shore
end
end Screen.Coast.Narrow
