import EightHeadNextTerm
import EightEndGate
namespace Interval.Eight.Next
open Rim
noncomputable section
variable {a b i j l n u x y z e m r t : Nat} {P Q : Board}
set_option maxHeartbeats 1600000

open Cube

theorem term (lo:31≤a) (odd:a%2=1): TerminalLaw a := by
  intro P m s v h
  rw [terminal_iff lo v]
  constructor
  · rintro ⟨g,t|t⟩
    · obtain ⟨z,i,j,p⟩:=(live_iff lo v).mp h
      have q:=s.f.2.2 z p 13 (.inl (by omega)) (by unfold D;omega)
      refine ⟨13,.inl ⟨by omega,by omega⟩,q,(midOutcome lo s (by omega) (by omega) q).mpr ⟨g,t,?_⟩⟩
      rw [pop0 (by intro y l r w;have :=w.2;unfold D at this;omega)]
    exact ⟨a-6,.inr ⟨by omega,by omega⟩,(edgeOutcome lo odd s (by omega) (by omega)).mpr ⟨rfl,g,t⟩⟩
  rintro ⟨x,⟨l,r⟩|⟨l,r⟩,p⟩
  · obtain ⟨g,t,_⟩:=(midOutcome lo s l r p.1).mp p.2
    exact ⟨g,.inl t⟩
  obtain ⟨_,g,t⟩:=(edgeOutcome lo odd s l r).mp p
  exact ⟨g,.inr t⟩

theorem law (lo:31≤a) (odd:a%2=1) : Law a := lawOf lo odd (term lo odd)

theorem localLaw (lo:31≤a) (odd:a%2=1) :
    Local a 8 (Fedge a) (track a) a allPts (gTrig a) :=
  localFrom lo odd (law lo odd)

#print axioms term
#print axioms law
#print axioms localLaw
end
end Interval.Eight.Next
