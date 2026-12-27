import NearLineMiddleProtectedHingeLastClose
import NearLineMiddleProtectedHingeCenter
namespace NearPass.Hinge
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open LowC

theorem shiftLaw (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (sw : GuardedLaw a c) : ShiftLaw a c := by
  intro P l w u
  have := s.width;have := s.offset;have := s.odd;have := s.even
  have ke : k a c=a+1-c := rfl
  refine run s ll hl (I:=fun _=>True)
    ⟨by intros; trivial,fun v _ b k e=>sw (v.exchange s b k e) (v.neutral s b k e),?_⟩ u trivial
  intro Q t i v _ b _k
  by_cases d : k a c≤i
  · have hh:=hallLaw s ll hl
    have pl:=protectedLaw s ll hl hh
    have y:=v.higher (v:=t-1) (x:=2*a+(t-1)) s d (v.post _ b (by omega)) (.inr (by omega))
    exact done y.2.1 (wideGood s ll hl hh pl y.2.2)
  have := v.lt
  by_cases h : l=c-3
  · subst l
    refine done (survives (v.full (2*a-1) (by omega) (by omega)) (by omega) (by omega))
      (Last.good s ll hl ⟨v.dusk s b (by omega) (.inr rfl),fun p=>p.2 (.inl rfl),?_⟩)
    intro z h v' p
    exact iff_of_true ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr
      (v.full _ h (by omega))) ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr
      (v.full _ (by omega) (by omega)))
  refine done (survives (v.full (2*a-2) (by omega) (by omega)) (by omega) (by omega))
    (Prev.good s ll hl ⟨v.dusk s b (by omega) (.inl rfl),by omega,?_⟩)
  intro z h q;change duo a c Q (a+i) (2*a-2) z ↔ _;rw [duoBefore (by omega) (by omega),and_iff_right (v.full _ h q)];omega

#print axioms shiftLaw
end
end NearPass.Hinge
