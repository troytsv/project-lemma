import NearLineMiddleProtectedHingeLowReply
import NearLineMiddleProtectedHingeLaw
namespace NearPass.Hinge
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open OddFar

theorem guardedLaw (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (pu : PunctureLaw a c) (bl : FinalBurstLaw a c) : GuardedLaw a c := by
  have := s.width;have := s.offset
  have pl : PlainLaw a c := plainLaw s ll hl
  have tl : TwoRowsLaw a c := twoRowsLaw s ll hl
  intro P r u g
  induction e : count P (4*a) using Nat.strongRecOn generalizing P with
  | ind n ih =>
    have := u.top
    have prev := u.high (2*a-2) (by omega) (by omega)
    have free := LowC.lowQuiet s ll hl u.toFrame (u.row 0 (by omega)) (fun _=>prev) (bEven s u)
    have answer (x : Nat) (p : P x) (k : Answer a c (GuardedSplit a c r) (cut a c P x)) :
        ¬goodAt a c off P x := by
      intro l
      rcases k with m|⟨y,q,f,h⟩
      · exact m l.2
      have := dropSize a c p (4*a) (by have := u.bound _ p;omega)
      have := dropSize a c q (4*a) (by have := u.bound _ q.1;omega)
      exact (recursion.mp l.2).2 ⟨y,q,ih _ (by omega) f h rfl⟩
    apply recursion.mpr
    refine ⟨id,?_⟩
    rintro ⟨x,p,l⟩
    by_cases d : x<a
    · exact free _ d ⟨p,l⟩
    by_cases t : x<2*a
    · by_cases b : a+(c-2)≤x
      · exact u.highB s ll hl pl
          (fun j p m k e=>answer _ p (u.middleB s pl g p m k e)) p b t ⟨p,l⟩
      obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_gt d)
      exact answer _ p (u.lowerB s ll hl bl g p (by omega)) ⟨p,l⟩
    by_cases y : 2*a+r<x
    · exact answer _ p (u.upper s g p y) ⟨p,l⟩
    by_cases k : x=2*a
    · subst x;exact u.zero s tl l
    have ne : x≠2*a+r := fun v=>u.gap (v ▸ p)
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_gt t)
    exact pu u (x:=i) (by omega) (by omega) ⟨p,l⟩

theorem allShift (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (pu : PunctureLaw a c) (bl : FinalBurstLaw a c) : ShiftLaw a c :=
  shiftLaw s ll hl (guardedLaw s ll hl pu bl)

#print axioms guardedLaw
#print axioms allShift
end
end NearPass.Hinge
