import NearLineMiddleRidgeOneTail
import NearLineMiddlePassIndexRidge
namespace NearPass.Index
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem LastTwo.cross (s : Size a c) (u : LastTwo a c P)
    (k' : (x=a ∧ y=2*a+k a c) ∨ (x=a+1 ∧ y=2*a)) :
    Band.pair a c P x y := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have ke : k a c=a+1-c := rfl
  have p := (u.row x (by omega) (by omega)).mpr (by omega)
  have q : P y := by rcases k' with ⟨_,rfl⟩|⟨_,rfl⟩; exact u.tip; exact u.zero
  let Q:=duo a c P x y
  have low (z : Nat) (l : a≤z) (r : z<2*a) :
      Q z ↔ (z≠2*a-1 ∧ z≠a+k a c+1) ∧ z≠x := by
    unfold Q;rw [duoBefore (by omega) (by omega),u.row _ l r];omega
  have n : above a Q=above a (cut a c P x) := cPop (by omega) (by omega)
  have m : above a (cut a c P x)+1=above a P := dPop (by omega) (by omega) (by omega) p
  have := u.n s
  have f := duoFrame (x:=x) (y:=y) u.toFrame (by omega) (by omega)
  have bound : ∀ z,Q z → z<2*a := by
    intro z j;have := u.roof _ j.1.1;have := j.1.2;have := j.2;unfold D at *;omega
  change above a (duo a c P x y)=_ at n
  refine linked p q (by unfold D;omega) (by unfold D;omega) ?_
  apply (hallLaw s (lowLaw s) (Table.highRule s)).pure f bound |>.mpr
  refine ⟨by omega,classify s (lowLaw s) (Table.highRule s) f ?_ ?_⟩
  · rintro i j ⟨b,h,⟨_,v,l,w,_⟩|⟨p,_⟩⟩
    · have t : x=a := by
        by_cases g : x=a
        · exact g
        have b : v>0 := by have := w.1;omega
        exact False.elim (w.2 0 b ((low _ (by omega) (by omega)).mpr (by omega)))
      have d : U a Q i+1=a+i-a := cutCount (x:=a) (by omega) (by omega)
        (by intro z h r;rw [low _ h (by omega)];omega)
      have e : H a c Q i+1=2*a-(a+k a c+i) := cutCount (x:=2*a-1)
        (by omega) (by omega) (by intro z h r;rw [low _ (by omega) r];omega)
      unfold Q at d e;omega
    have := bound _ p;omega
  intro i j h
  exact h.middle (c-1) (by omega) (by unfold d;omega)
    ((low _ (by omega) (by omega)).mpr (by omega))

#print axioms LastTwo.cross
end
end NearPass.Index
