import NearLineMiddleProtectedHingeExchange
import NearLineMiddleProtectedHingeNeutral
namespace NearPass.Hinge
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem Panel.neutral (s : Size a c) (u : Panel a c l w t P)
    (b : c-2≤i) (v : i<t) (e : i%2=0) : Neutral a c (duo a c P (a+i) (3*a+w)) := by
  have := s.width;have := s.offset;have := s.even;have := u.pair;have := u.below
  have := u.lt;have := u.span;have := u.near
  let Q := duo a c P (a+i) (3*a+w)
  have post (z : Nat) (h : a+(c-1+w+1)≤z) (r : z<a+2*(c-1)) : Q z := by
    obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le (show a≤z by omega)
    exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.post _ (by omega) (by omega))
  have n : pop Q (a+(c-2)) (a+2*(c-1))%2=0 := (u.exchange s b v e).center
  rw [Gap.add _ (j:=a+(c-1+w+1)) (by omega) (by omega),popfull post] at n
  change Neutral a c Q
  refine ⟨c-1+w+1,by omega,by omega,by omega,by omega,?_,?_⟩
  · intro z h r m;exact iff_of_true (post _ h r) (post _ (by omega) (by omega))
  intro z h q;have := u.fourth _ h q.1.1;have := q.2;unfold D at this;omega

#print axioms Panel.neutral
end
end NearPass.Hinge
