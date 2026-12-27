import NearLineMiddleProtectedHingeRestoreLow
namespace NearPass.Hinge
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open OddFar

theorem Split.lowerB (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (bl : FinalBurstLaw a c) (u : Split a c r P) (g : Neutral a c P) (p : P (a+i)) (h : i<c-2) :
    Answer a c (GuardedSplit a c r) (cut a c P (a+i)) := by
  have := s.width;have := s.offset;have := s.even;have := u.top;have := u.odd;have := u.pos
  have ke : k a c=a+1-c := rfl
  by_cases o : i=0 ∨ T a P i%2=1
  · have last := u.high (2*a-1) (by omega) (by omega)
    exact .inl (LowC.hitLow s ll u.toFrame (bEven s u) (by omega)
      (Guarded.lastH s last) last h p (u.row _ (by omega)) (u.cols 0 u.pos) o)
  by_cases d : r≤i
  · obtain ⟨b,e,x,q⟩:=u.partner s d (by omega) (by omega)
    rw [show a+i=a+(i-1)+1 by omega] at p ⊢
    exact Anchor.again q p (by omega) (by omega) (by omega) (.inr rfl)
      (u.restore s g x (by omega) (by omega) (by omega))
  have n : T a P i=i := by
    unfold T;rw [popfull (by intro z j v;obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le j;exact u.cols _ (by omega))]
    omega
  by_cases e : Anchor.far a c (cut a c P (a+i))%2=0
  · exact .inl (fun w=>u.burst s ll hl bl g (by omega) (by omega) (by omega) e ⟨p,w⟩)
  exact .inl (u.farOdd s (twoRowsLaw s ll hl) (by omega) (by omega) (by omega) (by omega))

#print axioms Split.lowerB
end
end NearPass.Hinge
