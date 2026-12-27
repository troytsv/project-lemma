import NearLineMiddlePassIndexThird
namespace NearPass.Table
open Interval NearRim Band Index
noncomputable section
variable {a c x y i j l r z : Nat} {P Q : Board} {n : Name}
set_option maxHeartbeats 1300000
open Name


theorem State.lowOne (s : Size a c) (cover : CoverLaw a c) (law : ThirdLaw a c)
    (v : State a c n P) : Index.Quiet a c P (2*a+1) := by
  have := s.width;have := s.offset
  by_cases z : n=n1 ∨ n=n49
  · exact refute (v.zero s cover z (Index.high s) (by unfold k;omega)).2
  have o : ¬P (3*a) := by rw [v.pin.2.2.2.1];cases n <;> decide
  obtain ⟨h1,h2⟩ := not_or.mp z
  apply v.third s law (v.pin.2.2.1.mpr (by cases n <;> first | rfl | contradiction)) o
  rw [v.pin.1,v.pin.2.1]
  cases n <;> first | contradiction | decide

theorem base (s : Size a c) (cutLaw : Early.CloseCut a c) (pr : Anchor.Pen.Law a c) (sh : Short a c)
    (peak : Peak a c) (cover : CoverLaw a c) (law : ThirdLaw a c) : Base a c where
  cap v := v.cap s pr peak cover
  begin v _ x h := by
    have := s.width;have := s.offset;have := s.odd;have := s.even
    have ke : k a c=a+1-c := rfl
    by_cases t : x<2*a
    · exact v.front s t
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_gt t)
    by_cases d : i=1
    · subst i;exact v.lowOne s cover law
    by_cases b : i<c-2
    · exact v.lowC s b d
    by_cases m : i≤k a c-4 ∨ i%2=0
    · exact v.midC s (by omega) (by omega) m
    by_cases w : i=k a c-3
    · exact v.rare s ⟨by omega,by omega⟩ (by omega)
    exact v.offside s pr sh cover (by unfold Wide;omega) (by omega)
  next v _ _ l u h := v.restD s pr l u h
  dp := by
    intro P n v _ l g
    have := s.width;have := s.offset;have := s.odd;have := s.even
    exact refute (v.pMatch s pr sh (i:=k a c+3) (by unfold Wide k;omega)
      (by unfold k;omega) (.inl (by omega)) (v.pin.2.2.2.2.1.mp g.1) l).2 g
  z := by
    intro P n v
    have := s.width;have := s.offset;have := s.odd;have := s.even
    by_cases e : n=n49
    · subst n
      exact refute (v.gate.back s cutLaw v.stamp .z (.inl rfl) rfl (m:=16) rfl (by decide)).1
    exact refute (v.zMatch s pr (i:=k a c-1) (by unfold Wide k;omega)
      (by unfold k;omega) (by omega) (by cases n <;> rfl) e).2

end
end NearPass.Table
namespace NearPass
open Interval NearRim Index

theorem assembled {a c : Nat} (s : Size a c) (v : Early.CloseCut a c) (pr : Anchor.Pen.Law a c)
    (sh : Short a c) (peak : Peak a c) (cover : CoverLaw a c) (law : ThirdLaw a c) :
    Local a c off (first a c) (4*a-3) (second a c) (fan a) :=
  Band.join s (Index.critical s v pr sh peak) (Table.base s v pr sh peak cover law) (Table.packet s) (tips s v)
#print axioms assembled
end NearPass
