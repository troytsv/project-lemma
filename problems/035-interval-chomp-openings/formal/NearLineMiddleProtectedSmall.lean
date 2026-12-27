import NearLineMiddleProtectedShield
namespace NearPass.Guarded.Shield
open Interval NearRim Band Hall
noncomputable section
variable {a c i j t b l m r x y z : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem pairLow (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (u : Shield a c j l P) (v : t<c-2) (w : t≤l) (e : t%2=0) :
    ¬Loss a c off (cut a c P (a+t)) := by
  have := s.width;have := s.offset;have := s.even; have := u.start; have := u.stop
  obtain ⟨i,q,g,o,r,b⟩ := chooseU s u.stop v e
  apply done (survives (u.low (i:=i) (by omega) (by omega)) (by omega) (by omega))
  change Loss a c off (duo a c P (a+t) (a+i))
  refine Shift.play s ll hl (shifted s u.start u.stop v e q g o r b
    (duoFrame u.toFrame (by omega) (by omega)) ?_ ?_ ?_)
  · intro z p
    obtain ⟨⟨p1,p2⟩,p3⟩ := p;have := u.bound z p1;unfold D at p2 p3;unfold k at r;omega
  · intro z h d;rw [duoSame (by omega) (by omega) (by omega) (by omega)]
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le h; exact u.before (by omega)
  intro z h d;rw [duoBefore (by omega) (by omega),u.line h d];omega

theorem smallOdd (s : Size a c) (ll : LowLaw a c) (u : Shield a c j l P)
    (v : t<c-2) (w : 0<t) (e : T a P t%2=1) :
    ¬Loss a c off (cut a c P (a+t)) := by
  have := s.width;have := s.offset;have := s.even; have := u.start; have := u.stop
  apply fun r => (recursion.mp r).2 ⟨c-2,?_⟩
  apply winP s ll (u.toFrame.keep (by omega))
  · exact survives ((u.line (by omega) (by omega)).mpr (by omega)) (by omega) (by omega)
  · have m := dPop (a:=a) (c:=c) (l:=a) (r:=a+(c-2)) (by omega) (by omega) (by omega)
      (u.low (i:=t) (by omega) (by omega))
    have b := u.prefixB s (i:=c-2) (by omega);unfold U at *;omega
  · unfold T at *
    rw [Gap.add _ (j:=2*a+t) (by omega) (by omega),pop0 (l:=2*a+t)
      (by intro z d h p;have := p.2;unfold D at this;omega),Nat.add_zero]
    rw [popEq (Q:=P) (by intro z h d;exact ⟨fun q=>q.1,fun q=>survives q (by omega) (by omega)⟩)]
    exact e
  exact survives (u.before u.pos) (by omega) (by omega)

theorem penult (s : Size a c) (ll : LowLaw a c) (u : Shield a c j l P) :
    ¬Loss a c off (cut a c P (2*a-2)) := by
  have := s.width;have := s.offset;have := s.even;have := u.stop
  have w : cut a c P (2*a-2) (2*a-1) :=
    survives ((u.line (by omega) (by omega)).mpr (by omega)) (by omega) (by omega)
  have h : H a c (cut a c P (2*a-2)) (c-3)=1 := by
    unfold H k; exact popSingle (by omega) (by omega) w
      (by intro z l r p;have := p.2;unfold D at this;omega)
  intro L
  apply (recursion.mp L).2
  refine ⟨c-3,(ll _ (u.toFrame.keep (by omega)) _ (by omega)).mpr ⟨?_,by omega,
    .inr ⟨survives (u.before u.pos) (by omega) (by omega),?_,h,w⟩⟩⟩
  · have b := u.prefixB s (i:=c-3) (by omega);unfold U at *;rw [cPop (by omega) (by omega)];omega
  have b := (u.parity s).2; unfold T at *;rw [cPop (by omega) (by omega)];exact b

#print axioms pairLow
#print axioms smallOdd
#print axioms penult
end
end NearPass.Guarded.Shield
