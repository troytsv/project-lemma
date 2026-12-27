import GapPassGuard
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000


theorem capTwo (s : Bounds a c k n) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : P (3*a+1)) (q2 : ¬P (3*a+2))
    (h : ∀ i, 1≤i → i≤n → P (3*a+k+i)) : ¬goodAt a c off P (2*a+(k+n)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  apply Answer.reject (y:=2*a+3)
  refine CrestRead.start s.toSize s.e f (by omega) (by omega) (by omega) (by omega)
    (by unfold D;omega) (by intro z b;unfold D;omega) ?_
  intro r m k₀ n₀
  let R := duo a c P (2*a+(k+n)) (2*a+3)
  have tp : tip a R=right := by
    simp only [tip,right,Tip.mk.injEq,onB,offB]
    refine ⟨⟨⟨f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩,
      ⟨⟨q0,by unfold D;omega⟩,by unfold D;omega⟩,fun p=>p.1.2 (by unfold D;omega)⟩
  have z : ∀ j, n<j → j≤n+(1+2*r) → Profile.slot a R j=lit := by
    intro j p q
    refine slotLit.mpr ⟨?_,⟨⟨f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩⟩
    intro v; exact v.2 (by unfold D;omega)
  rw [normal r z,tp]
  apply lastWord
  all_goals
    intros
    simp only [joint,lastN,first,pair,dropD,behindH,Joint.mk.injEq,onB,offB]
    refine ⟨?_,?_,?_,?_⟩
    all_goals first
      | exact fun p=>q2 p.1.1
      | exact fun p=>p.2 (by unfold D;omega)
      | exact fun p=>p.1.2 (by unfold D;omega)
      | exact ⟨⟨q1,by unfold D;omega⟩,by unfold D;omega⟩
      | exact ⟨⟨h _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
      | exact ⟨⟨f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩

#print axioms capTwo
end
end Screen.Coast.GapPass
