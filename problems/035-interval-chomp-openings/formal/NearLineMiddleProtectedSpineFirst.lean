import NearLineMiddleProtectedSpineSpec
import NearLineMiddleProtectedTwoClose
import NearLineMiddleProtectedTarget
import NearLineMiddlePassOrigin
import NearLineMiddleHallClose
namespace NearPass.SpineBand
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

namespace Tail

theorem limits (s : Size a c) (u : Tail a c h r P) :
    5≤h ∧ h%2=1 ∧ h≤r ∧ r≤c-3 ∧ (h=c-3 ∨ r≤c-4) := by
  have := s.even;have := s.offset;have := u.kind;omega

theorem bound (s : Size a c) (u : Tail a c h r P) : ∀ z, P z → z<3*a := by
  have := s.width; have := s.offset;have := u.limits s
  intro z p;have := u.roof z p;unfold k at *;omega

theorem rowB (s : Size a c) (u : Tail a c h r P) (l : a≤z) (w : z<2*a) :
    P z ↔ z≠a+h ∧ z≠2*a-1 := by
  have := s.width;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l;rw [u.row i (by omega)];omega

theorem oddB (s : Size a c) (u : Tail a c h r P) : above a P%2=1 := by
  have := s.width; have := s.offset;have := s.odd;have := u.limits s
  have d : pop P a (2*a)+2=2*a-a := Guarded.twoGaps (by omega) (by omega) (by omega) (fun z=>u.rowB s (z:=z))
  unfold above;omega

theorem free (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (u : Tail a c h r P) :
    AFree a c P := by
  have := s.width;have := s.offset;have := u.limits s
  have zero := (u.row 0 (by omega)).mpr (by omega)
  apply classify s ll hl u.toFrame
  · rintro x v ⟨_,_,⟨_,m,_,mi,o⟩|⟨_,_,_,w⟩⟩
    · exact mi.2 0 (by omega) zero
    have := ((u.rowB s (by omega) (by omega)).mp w).2;omega
  intro y _ h
  obtain ⟨b,_,v,o,_⟩:=h.minOdd
  exact v.2 0 (by omega) zero

theorem oddNear (s : Size a c) (u : Tail a c h r P) : T a P h%2=1 := by
  have := u.limits s
  have := u.aligned.even (by omega)
  unfold T;rw [show 2*a+h=2*a+(h-1)+1 by omega,pop,ite_eq_left (by omega),bit1 u.tip,
    Gap.add _ (j:=2*a+2) (by omega) (by omega),
    popfull (r:=2*a+2) (by
      intro z l v;rcases show z=2*a ∨ z=2*a+1 by omega with rfl|rfl
      · exact u.c0
      exact u.c1)]
  omega

theorem paired (s : Size a c) (u : Tail a c h r P) (l : 2*a+2≤z) (w : z+1<2*a+(h-1))
    (o : z%2=0) : Tail a c h r (duo a c P z (z+1)) := by
  have := s.width;have := s.offset;have := u.limits s;have := u.bound s _ u.far
  refine ⟨duoFrame u.toFrame (by omega) (by omega),u.kind,?_,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.c0,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.c1,
    u.aligned.drop (i:=z) (by omega) (fun _ _ _=>duoBefore (by omega) (by omega)) (by omega),
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.tip,
    (duoSame (by omega) (by omega) (by unfold k at *;omega) (by unfold k at *;omega)).mpr u.far,
    fun _ p=>u.roof _ p.1.1⟩
  intro i m;rw [duoSame (by omega) (by omega) (by omega) (by omega),u.row _ m]

end Tail
#print axioms Tail.free
#print axioms Tail.paired
end
end NearPass.SpineBand
