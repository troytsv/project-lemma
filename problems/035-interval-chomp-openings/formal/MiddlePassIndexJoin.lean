import MiddlePassIndexThird
namespace MiddlePass.Table
open Interval Rim Band Index
noncomputable section
variable {a c x y i j l r z : Nat} {P Q : Board} {n : Name}
set_option maxHeartbeats 1300000
open Name


theorem State.lowOne (s : Size a c) (cover : CoverLaw a c) (law : ThirdLaw a c)
    (v : State a c n P) : Index.Quiet a c P (2*a+1) := by
  have := s.width;have := s.offset
  by_cases z : n=n1 ∨ n=n49
  · exact refute (v.zero s cover z (Index.high s) (by unfold k;omega)).2
  by_cases d : n=n28
  · exact v.lowC s (by omega) (.inr d)
  have t := not_or.mp z
  have o : ¬P (3*a) := by rw [v.pin.2.2.2.1];cases n <;> first | contradiction | decide
  by_cases x : P (3*a-1)
  · apply v.third s law x o
    rw [v.pin.1,v.pin.2.1]
    rw [v.pin.2.2.1] at x
    cases n <;> first | contradiction | decide
  by_cases m : n=n16
  · subst n
    apply v.one s cover o x (x:=4*a-4)
    rw [v.pin.1,v.pin.2.1,v.pin.2.2.2.2.2.1,v.pin.2.2.2.2.2.2]
    exact .inr ⟨rfl,by decide⟩
  apply v.one s cover o x (x:=3*a-3)
  rw [v.pin.1,v.pin.2.1]
  rw [v.pin.2.2.1] at x
  cases n <;> first | contradiction | exact .inl ⟨rfl,rfl,rfl⟩

theorem base (s : Size a c) (pr : Anchor.Pen.Law a c) (sh : Short a c)
    (peak : Peak a c) (cover : CoverLaw a c) (law : ThirdLaw a c) : Base a c where
  cap v := v.cap s pr peak cover
  begin v _ x h := by
    have := s.width;have := s.offset;have := s.odd
    by_cases t : x<2*a
    · exact v.front s t
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_gt t)
    by_cases d : i=1
    · subst i;exact v.lowOne s cover law
    by_cases b : i<c-2
    · exact v.lowC s b (.inl d)
    by_cases m : i≤k a c-4 ∨ i%2=0
    · exact v.midC s (by omega) (by omega) m
    exact v.offside s pr sh cover (by unfold Wide;omega) (by omega)
  next v _ _ l u h := v.restD s pr l u h
  dp := by
    intro P n v _ l _ g
    have := s.width;have := s.offset;have := s.odd;have := s.even
    exact refute (v.pMatch s pr sh (i:=k a c+3) (by unfold Wide k;omega)
      (by unfold k;omega) (.inl (by omega)) (v.pin.2.2.2.2.1.mp g.1) l).2 g
  z := by
    intro P n v _ l
    have := s.width;have := s.offset;have := s.odd;have := s.even
    apply refute (v.zMatch s pr (i:=k a c-3) (by unfold Wide k;omega)
      (by unfold k;omega) (by omega) _ _).2
    · rcases l with rfl|rfl|rfl|rfl <;> rfl
    rcases l with rfl|rfl|rfl|rfl <;> decide
  x v _ := refute ((v.zone (by decide)).xPair s (common s).mid (v.pin.2.2.2.1.mpr rfl)
    (v.pin.2.2.1.mpr rfl)).2

end
end MiddlePass.Table
namespace MiddlePass
open Interval Rim Index

theorem assembled {a c : Nat} (s : Size a c) (pr : Anchor.Pen.Law a c)
    (sh : Short a c) (peak : Peak a c) (cover : CoverLaw a c) (law : ThirdLaw a c) :
    Local a c off (first a c) (4*a-3) (second a c) (fan a) :=
  Band.join s (Index.critical s pr sh peak) (Table.base s pr sh peak cover law) (Table.packet s)
#print axioms assembled
end MiddlePass
