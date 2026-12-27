import NearLineMiddleProtectedHingeMid
namespace NearPass.Hinge
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem Split.cutP (s : Size a c) (pl : PlainLaw a c)
    (u : Split a c r P) (p : P (a+(c-2))) : ¬Loss a c off (cut a c P (a+(c-2))) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd;have := u.top;have := u.odd
  have ke : k a c=a+1-c := rfl
  let Q := duo a c P (a+(c-2)) (a+k a c)
  have q := u.high (a+k a c) (by omega) (by omega)
  have n : above a Q+2=above a P :=
      duoCount p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := u.total s
  have near (z : Nat) (j : 2*a≤z) : Q z ↔ P z ∧ z<2*a+(c-2) := by
    unfold Q;rw [duoEq];exact and_congr_right (fun h=>by have := u.bound _ h;unfold D;omega)
  refine done (survives q (by omega) (by omega)) (pl (P:=Q)
    ⟨duoFrame u.toFrame (by omega) (by omega),u.pos,u.odd,u.top,
      fun _ h=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.row _ h),
      u.bp.byEq (by omega) (fun _ _ _=>duoSame (by omega) (by omega) (by omega) (by omega)),
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.high _ (by omega) (by omega)),
      (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.high _ (by omega) (by omega)),
      by omega,fun _ h=>(near _ (by omega)).mpr ⟨u.cols _ h,by omega⟩,fun v=>u.gap v.1.1,
      u.cp.restrict (i:=2*a+(c-2)) (by omega) (fun _ _ _=>near _ (by omega)) (by omega),?_⟩)
  intro z y;by_cases d : z<2*a
  · omega
  have := (near _ (by omega)).mp y;omega

theorem Split.middleB (s : Size a c) (pl : PlainLaw a c)
    (u : Split a c r P) (g : Neutral a c P) (p : P (a+i)) (b : c-2≤i) (h : i<k a c)
    (e : T a (cut a c P (a+i)) a%2≠1) :
    Answer a c (GuardedSplit a c r) (cut a c P (a+i)) := by
  have := s.width;have := s.offset;have := u.top;have := s.even
  have ke : k a c=a+1-c := rfl
  by_cases y : i=c-2
  · subst i;exact .inl (u.cutP s pl p)
  have n : T a (cut a c P (a+i)) a=T a P i := by
    unfold T;rw [Gap.add _ (j:=2*a+i) (by omega) (by omega),
      pop0 (l:=2*a+i) (by intro z l v p;have := p.2;unfold D at this;omega),Nat.add_zero]
    exact cPop (by omega) (by omega)
  rw [n] at e
  obtain ⟨_,j,_,q⟩:=u.partner s (by omega) (by omega) e
  rw [show a+i=a+(i-1)+1 by omega] at p ⊢
  exact u.mirror s pl g (by omega) (by omega) (by omega) q p

#print axioms Split.middleB
end
end NearPass.Hinge
