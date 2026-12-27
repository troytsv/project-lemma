import NearLineMiddleRidgeOneAligned
namespace NearPass.Index
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem Ridge.transition (s : Size a c) (u : Ridge a c h P) (xg : 2*a+k a c+2≤x)
    (yg : 2*a+k a c+2≤y) : Cover a c (duo a c P x y) := by
  have := s.width;have := s.offset;have ke : k a c=a+1-c := rfl
  refine ⟨duoFrame u.toFrame (by omega) (by omega),
    fun _ l r=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.row _ l r),
    fun z l r=>?_,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.start,
    fun z p=>u.high z p.1.1⟩
  rw [duoSame (by omega) (by omega) (by omega) (by omega),u.left _ l r]

theorem Ridge.can (s : Size a c) (u : Ridge a c h P) (p : P z) (l : 3*a≤z) :
    Canopy a c (duo a c P (3*a-2) z) := by
  have := s.width;have := s.offset;have := s.odd;have := s.even;have ke : k a c=a+1-c := rfl
  have := u.lo;have := u.hi;have := u.even
  have := (u.rest _ l).mp p
  let Q:=duo a c P (3*a-2) z
  have f (w : Nat) (d : w<3*a-2) : Q w ↔ P w:=duoSame (by omega) (by omega) (by omega) (by omega)
  have m (w : Nat) (d : 3*a-2≤w) (e : w<3*a) (g : Q w) : False := by
    have := g.1.2;exact u.no ((show w=3*a-1 by unfold D at this;omega) ▸ g.1.1)
  refine ⟨u.transition s (by omega) (by omega),m,?_,?_,?_⟩
  · intro x y;exact (f _ (by omega)).mpr (u.guard s x.1.1 y.1.1)
  · change pop Q (2*a+k a c) (3*a)%2=0
    rw [Gap.add _ (j:=3*a-2) (by omega) (by omega),pop0 m,
      popEq (l:=2*a+k a c) (r:=3*a-2) (fun w _ r=>f w r),Nat.add_zero]
    exact u.parity s
  have n : pop Q (3*a) (4*a-3)+1=pop P (3*a) (4*a-3):=by
    apply popDrop (by omega) (by omega) p
    intro w b r;unfold Q;rw [duoBefore (by omega) (by omega)];simp [show w≠3*a-2 by omega]
  have t : pop P (3*a) (4*a-3)=h-1 := by
    rw [Gap.add _ (j:=3*a+k a c+1) (by omega) (by omega),
      Gap.add _ (l:=3*a+k a c+1) (j:=3*a+k a c+h) (by omega) (by omega),
      pop0 (l:=3*a) (by intro w l r;rw [u.rest w l];omega),
      pop0 (l:=3*a+k a c+h) (by intro w l r;rw [u.rest w (by omega)];omega),
      popfull (l:=3*a+k a c+1) (by intro w l r;rw [u.rest w (by omega)];omega)]
    omega
  change pop Q (3*a) (4*a-3)%2=0;omega

#print axioms Ridge.can
end
end NearPass.Index
