import NearLineMiddleProtectedSpineOrigin
namespace NearPass.SpineBand
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem tailOne (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (u : Tail a c h r P) (ig : i<a) (g : P (a+i)) (l : 2≤i) (d : i≤r ∨ k a c+r<i)
    (v : i=2 → h=c-3) :
    pair a c P (a+1) (a+i) := by
  have := s.width;have := s.offset;have := s.even;have := u.limits s
  have eq : k a c=a+1-c := rfl
  have hi : i<a-1 := by have := ((u.row _ ig).mp g).2;omega
  have p := (u.row 1 (by omega)).mpr (by omega)
  let Q := duo a c P (a+1) (a+i)
  have roof : ∀ z, Q z → z<2*a+1 ∨ z=2*a+k a c+r := by
    intro z p;have := u.roof _ p.1.1;have := p.1.2;unfold D at this;omega
  have q : Q (2*a+k a c+r) := (duoEq _ _ _ _ _ _).mpr ⟨u.far,by unfold D;omega,by unfold D;omega⟩
  refine both p g (by omega) (by omega) (by omega) (Origin.origin s ll hl (P:=Q) ⟨?_,?_,.inr ⟨?_,?_⟩⟩)
  · exact ⟨duoFrame u.toFrame (by omega) (by omega),
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr ((u.row 0 (by omega)).mpr (by omega)),
      fun p=>((u.rowB s (by omega) (by omega)).mp p.1.1).2 rfl,
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.c0,
      fun _ p=>u.bound s _ p.1.1,fun z p l=>by have := roof z p;omega⟩
  · have := u.oddB s
    have := duoCount (a:=a) (l:=a) (r:=2*a) p g (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) c
    unfold Q above at *;omega
  · unfold F;rw [popSingle (by omega) (by omega) q (by intro z l h p;have := roof z p;omega)]
  rintro ⟨b,x,m,n,⟨j,w,z⟩,o,a',t⟩
  have ne : b≠1 := fun e=>w.1.2 (.inl (by omega))
  by_cases ii : i=2
  · subst i
    have := v rfl
    have := u.highCount s m
    unfold H at *;unfold Q duo at t
    rw [cPop (by omega) (by omega),cPop (by omega) (by omega)] at t
    have e := u.startCount s (x:=x) (by omega)
    have k' := duoCount (a:=a) (l:=a) (r:=a+x) p g
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
    unfold Q U at *;omega
  have h := (u.row 2 (by omega)).mpr (by omega)
  exact z 2 (by omega) (by omega) ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr h)

#print axioms tailOne
end
end NearPass.SpineBand
