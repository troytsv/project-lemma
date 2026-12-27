import NearLineMiddleLowCExitSmall
import NearLineMiddlePassCritical

namespace NearPass
open Interval NearRim LowC
variable {a c : Nat}
set_option maxHeartbeats 1000000

theorem exit2Law (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (pr : ProtectedLaw a c) (tw : TwoRowsLaw a c) : Exit2Law a c := by
  intro P h i f b q r d
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have km : k a c=a+1-c := rfl
  refine startGood (i:=i) (h:=h-k a c) s ll hl pr tw ⟨f,by omega,by omega,by omega,by omega,b,?_⟩
    (by omega)
  intro z l;rw [q _ l];omega

theorem exit2Small (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (pr : ProtectedLaw a c) (tw : TwoRowsLaw a c) {P : Board} (f : Frame a c P)
    (b : ∀ z, a≤z → z<2*a → (P z ↔ z≠2*a-1))
    (q : ∀ z, 2*a≤z → (P z ↔ z<2*a+(a-4) ∧ z≠2*a+(c-3))) : Loss a c off P := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have km : k a c=a+1-c := rfl
  refine startGood (i:=c-3) (h:=c-5) s ll hl pr tw ⟨f,by omega,by omega,by omega,by omega,b,?_⟩
    (by omega)
  intro z l;rw [q _ l];omega

namespace Band
theorem exitLast (s : Size a c) (ex : Exit2Law a c) :
    ∀ P, After a c true P → ∀ i, i=k a c-3 ∨ i=k a c-1 →
    Loss a c off (duo a c P (2*a-1) (2*a+i)) := by
  intro P h i d
  have := s.width;have := s.offset
  have km : k a c=a+1-c := rfl
  have t : move a true=3*a-2 := rfl
  have f : Frame a c P := by
    refine ⟨h.stays,fun z b p => (h.base _ (by omega)).mpr ⟨p,by unfold D;omega⟩⟩
  refine ex (duoFrame f (by omega) (by omega)) ?_ ?_ (.inl rfl) d
  · intro z b r;rw [duoBefore (by omega) (by omega),h.base _ (by omega)]
    unfold cut D; refine ⟨by omega,fun q => ⟨⟨.inr (by omega),by omega⟩,by omega⟩⟩
  intro z b
  rw [duoEq]
  refine ⟨fun p => ?_,fun q => ?_⟩
  · have := h.clip z p.1
    unfold D at *;omega
  exact ⟨(h.base z (by omega)).mpr ⟨.inr (by omega),by unfold D;omega⟩,by unfold D;omega⟩

#print axioms exitLast
#print axioms exit2Small
#print axioms exit2Law
end Band
end NearPass
