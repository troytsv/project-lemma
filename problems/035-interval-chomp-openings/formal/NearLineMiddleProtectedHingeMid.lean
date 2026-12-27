import NearLineMiddleProtectedHingeCommon
namespace NearPass.Hinge
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem Split.mirror (s : Size a c) (pl : PlainLaw a c)
    (u : Split a c r P) (g : Neutral a c P) (h : c-2≤i) (v : i+1<k a c)
    (e : i%2=0) (p : P (a+i)) (t : P (a+i+1)) :
    Answer a c (GuardedSplit a c r) (cut a c P (a+i+1)) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd;have := u.top;have := u.odd
  have ke : k a c=a+1-c := rfl
  let Q := duo a c P (a+i) (a+i+1)
  have near (z : Nat) (j : 2*a≤z) (d : z<3*a) : Q z ↔ P z ∧ z<2*a+i := by
    unfold Q;rw [duoEq];exact and_congr_right (fun _=>by unfold D;omega)
  have before (z : Nat) (j : z<a+(c-2)) : Q z ↔ P z :=
    duoSame (by omega) (by omega) (by omega) (by omega)
  have full : ∀ z, z<2*a → a+k a c≤z → Q z :=
    fun _ m n=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.high _ (by omega) m)
  have F : Frame a c Q := duoFrame u.toFrame (by omega) (by omega)
  have B : pairs Q (a+(r+1)) (a+(c-2)) := u.bp.byEq (by omega) (fun _ _ l=>before _ l)
  have C : pairs Q (2*a+(r+1)) (2*a+k a c) :=
    u.cp.restrict (by omega) (i:=2*a+i) (fun _ _ _=>near _ (by omega) (by omega)) (by omega)
  have R : ∀ j,j≤r → Q (a+j) := fun _ h=>(before _ (by omega)).mpr (u.row _ h)
  have L : ∀ j,j<r → Q (2*a+j) :=
    fun _ h=>(near _ (by omega) (by omega)).mpr ⟨u.cols _ h,by omega⟩
  have G : ¬Q (2*a+r) := fun p=>u.gap p.1.1
  by_cases d : 2*(c-1)≤i
  · have n : above a Q+2=above a P :=
      duoCount p t (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
    have := u.total s
    have f : PlainW a c r Q := by
      refine ⟨F,u.pos,u.odd,u.top,R,B,full _ (by omega) (by omega),full _ (by omega) (by omega),
        by omega,L,G,C,?_⟩
      intro z y;by_cases j : z<2*a
      · omega
      by_cases w : z<3*a
      · have := (near z (by omega) w).mp y;omega
      have := u.bound _ y.1.1;have := y.2;unfold D at this;omega
    have := both p t (by omega) (by omega) (by omega) (pl f)
    exact .inl (fun l=>(recursion.mp l).2 ⟨_,this.2⟩)
  have n : pop Q (a+(c-2)) (a+2*(c-1))+2=pop P (a+(c-2)) (a+2*(c-1)) :=
    duoCount p t (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := u.center
  have f : Split a c r Q := by
    refine ⟨F,u.pos,u.odd,u.top,R,B,?_,by omega,L,G,C,?_,fun _ p=>u.bound _ p.1.1,.inl ?_⟩
    · intro z j k;exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.high _ j k)
    · intro z j k w;unfold Q;rw [duoEq,duoEq,u.strip _ j k w]
      exact and_congr_right (fun _=>by unfold D;omega)
    intro z j k q;have := (near _ (by omega) k).mp q;omega
  exact Anchor.again p t (by omega) (by omega) (by omega) (.inr rfl)
    ⟨f,g.drop s h (by omega) e p t⟩

#print axioms Split.mirror
end
end NearPass.Hinge
