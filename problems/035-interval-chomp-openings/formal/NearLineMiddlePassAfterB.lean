import NearLineMiddlePassCritical
namespace NearPass.Band
open Interval NearRim
noncomputable section
variable {a c x i j l r : Nat} {y : Bool} {P Q : Board}
set_option maxHeartbeats 1300000


theorem afterRange (s : Size a c) (f : After a c y P)
    (l : a≤x) (r : x<4*a-3) (d : x≠move a y) : P x := by
  have := s.width;have := s.offset
  apply (f.base _ r).mpr
  exact ⟨.inr (by omega),by unfold D move at *;cases y <;> simp at * <;> omega⟩

theorem pointPair (s : Size a c) (ch : Critical a c) (f : After a c y P) :
    pair a c P (3*a-4) (3*a+(c-2)) := by
  have := s.width;have := s.offset
  have t : move a y=3*a-2 ∨ move a y=3*a := by unfold move;split <;> omega
  exact both (afterRange s f (by omega) (by omega) (by omega))
    (afterRange s f (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
    (ch.point y P f)

theorem lPair (s : Size a c) (ch : Critical a c) (f : After a c true P)
    (l : i=k a c-3 ∨ i=k a c-1) : pair a c P (2*a-1) (2*a+i) := by
  have := s.width; have := s.offset;unfold k at l
  exact both (afterRange s f (by omega) (by omega) (show 2*a-1≠3*a-2 by omega))
    (afterRange s f (by omega) (by omega) (show 2*a+i≠3*a-2 by omega))
    (by omega) (by omega) (by omega) (ch.last P f i l)

theorem oPair (s : Size a c) (ch : Critical a c) (f : After a c false P)
    (l : i=k a c-1 ∨ i=k a c+1) : pair a c P (2*a+1) (2*a+i) := by
  have := s.width; have := s.offset;unfold k at l
  exact both (afterRange s f (by omega) (by omega) (show 2*a+1≠3*a by omega))
    (afterRange s f (by omega) (by omega) (show 2*a+i≠3*a by omega))
    (by omega) (by omega) (by omega) (ch.holes P f i l)

theorem xAfterY (s : Size a c) (com : Common a c) (f : After a c true P) :
    ¬goodAt a c off P (lastC a) := by
  have := s.width;have := s.offset
  exact refute ((afterZone s f).xPair s com.mid
    (afterRange s f (by omega) (by omega) (show 3*a≠3*a-2 by omega))
    (afterRange s f (by omega) (by omega) (show 3*a-1≠3*a-2 by omega))).2

theorem bAfter (s : Size a c) (com : Common a c) (ch : Critical a c) (packet : PacketLaw a c)
    (f : After a c y P) (j : i<a) : ¬goodAt a c off P (a+i) := by
  have := s.width;have := s.offset
  have t : move a y=3*a-2 ∨ move a y=3*a := by unfold move;split <;> omega
  have e := afterZone s f
  have p := e.bWins s com j (afterRange s f (by omega) (by omega) (by omega))
    (afterRange s f (by omega) (by omega) (by omega))
  cases y
  · exact p (.inl (afterRange s f (by omega) (by omega) (show 3*a-2≠3*a by omega)))
  by_cases w : i=a-1
  · rw [show a+i=2*a-1 by omega]
    exact refute (lPair s ch f (.inr rfl)).1
  by_cases u : 0<i ∧ i<c-2 ∧ i%2=0
  · apply refute (y:=3*a+(i-1))
    refine packet e.toFrame (by omega) u.2.1 u.2.2
      (fun _ l r=> e.C _ l (by omega)) ?_
      (fun _ l r=> afterRange s f (by omega) (by omega) (show _ ≠3*a-2 by omega))
    intro z l r
    exact ⟨fun v d=>f.clip z v (.inl d.symm),afterRange s f (by omega) (by omega)⟩
  exact p (.inr ⟨u,w⟩)

end
end NearPass.Band
