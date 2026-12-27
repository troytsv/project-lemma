import MiddlePassIndexCritical
namespace MiddlePass.Table
open Interval Rim Band Index
noncomputable section
variable {a c x y i j l r z : Nat} {P Q : Board} {n : Name}
set_option maxHeartbeats 1300000
open Name

def rank : Name → Nat
  | n1=>1 | n16=>16 | n19=>19 | n21=>21 | n22=>22 | n28=>28 | n49=>17
  | n51=>19 | n53=>21 | n83=>19 | n115=>19

theorem State.stamp (v : State a c n P) : Stamp a c P (rank n) := by
  have g := v.pin
  unfold Stamp
  rw [g.1,g.2.1,g.2.2.1,g.2.2.2.1,g.2.2.2.2.1]
  cases n <;> decide

theorem State.gate (v : State a c n P) : Gate a c P := ⟨v.toFrame,v.prefixC,v.prefixD⟩

theorem State.lHigh (s : Size a c) (v : State a c n P)
    (t : 4*a≤x) (w : P x) : 4*a+(a-4-(c-1))≤x := by
  have := s.width;have := s.offset
  by_cases p : 4*a+(a-4-(c-1))≤x
  · exact p
  have y := v.field.2.2 _ w (3*a-2) (.inr (by omega)) (by unfold D;omega)
  have d := v.field.2.2 _ w (3*a) (.inr (by omega)) (by unfold D;omega)
  have z := v.pin.2.1.mp y;have k := v.pin.2.2.2.1.mp d
  cases n <;> contradiction

theorem State.apex (s : Size a c) (v : State a c n P)
    (d : n≠n1) (t : n≠n49) (law : Index.Law a c (a-4) (rank n)) :
    goodAt a c off P (3*a-4) ↔ side n (tail a P) := by
  have := s.width; have := s.offset
  have m : pop P (4*a) (5*a-4)=pop P (4*a+(a-4-(c-1))) (4*a+(a-4)) := by
    rw [show 4*a+(a-4)=5*a-4 by omega,
      Gap.add _ (l:=4*a) (j:=4*a+(a-4-(c-1))) (by omega) (by omega),
      pop0 (l:=4*a) (by intro x j u p;have := v.lHigh s j p;omega),
      Nat.zero_add]
  rw [show 3*a-4=2*a+(a-4) by omega,v.gate.pass s (Index.high s) v.stamp law,←m,
    side,and_iff_right d,and_iff_right t]
  simp [tail]

theorem State.opening (s : Size a c) (v : State a c n P)
    (r : Wide a c i) (b : Flag) (m : Nat) (l : on (rank n) b)
    (g : cleared (rank n) m b)
    (e : on m .p=false ∨ i≤k a c ∧ (n≠n28 ∨ b=.o)) (law : Index.Law a c i m) :
    pair a c P (2*a+i) (atPoint a c b) := by
  have := s.width;have := s.offset
  have j := r.1;have := r.2.1;unfold k at j
  have w := atBound s b
  apply both (v.gate.pick s r) (v.stamp.has b l) (by omega) (by omega) (by omega)
  rcases e with e|e
  · exact v.gate.free s r v.stamp b g e law
  have z := v.gate.wide s r
  obtain ⟨e,no⟩:=e
  have q : ∀ z, duo a c P (2*a+i) (atPoint a c b) z → 4*a≤z → 4*a+k a c≤z := by
    intro z p h
    by_cases l : 4*a+k a c≤z
    · exact l
    have o := v.field.2.2 _ p.1.1 (3*a) (.inr (by omega)) (by unfold D k at *;omega)
    have m := v.pin.2.2.2.1.mp o
    have w : n=n28 := by cases n <;> first | rfl | contradiction
    have b0:=no.resolve_left (fun t=>t w)
    subst b;exact False.elim (p.2 (by simp only [atPoint];unfold D k at *;omega))
  apply v.gate.link s r v.stamp b g law
  unfold E
  rw [pop0 (by intro x h u p;have := z.1.roof _ p.1;have := q _ p h;omega)]

end
end MiddlePass.Table
