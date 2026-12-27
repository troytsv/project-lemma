import EdgeFinishHigh
namespace Rim.EdgeFinish
open Interval EdgePass EdgeEnds
noncomputable section
variable {a c x y z i j : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


theorem entry (s : Size a c) (l : 2*a≤x) (r : x≤2*a+1) :
    Endgame a c (duo a c (initial a c) x (a+c-1)) := by
  have := s.width; have := s.offset
  have ok : ∀ i, duo a c (initial a c) x (a+c-1) i ↔
      (i<2*a+c-1 ∧ initial a c i ∧ i≠a+c-1 ∧ i≠x) ∨ (i=3*a ∧ x=2*a+1) := by
    intro i; unfold duo cut D initial hole; omega
  refine ⟨((full s).after s _).after s _,?_,?_,?_,?_,?_,?_⟩
  · intro i h; rw [ok]; unfold initial hole; omega
  · intro i pi; rw [ok] at pi; omega
  · rw [ok,ok]; unfold initial hole; omega
  · rw [ok,ok]; omega
  · rw [ok,ok,ok]; unfold initial hole; omega
  intro i j v; unfold HP Adj at v; rw [ok,ok]; unfold initial hole; omega

theorem exclude (s : Size a c) (st : Strips a c) (e : Support a c)
    (l : 2*a≤x) (r : x≤2*a+1) : ¬goodAt a c (mark a c) (initial a c) x := by
  have := s.width; have := s.offset
  intro w
  exact (recursion.mp w.2).2 ⟨a+c-1,survives (.inr (by omega)) (by omega) (by omega),
    endGood s st e (entry s l r)⟩

theorem wrongB (s : Size a c) :
    ¬Endgame a c (duo a c (initial a c) x (a+c)) := by
  have := s.width; have := s.offset
  intro v
  have h := v.mid (x:=a+c) s (by omega) (by omega) (by omega)
  exact h.2 (.inl rfl)

theorem wrongH (s : Size a c) :
    ¬Endgame a c (duo a c (initial a c) (2*a+2) (a+c-1)) := by
  have := s.width; have := s.offset
  intro v
  apply v.alt
  constructor <;> unfold duo cut D initial hole <;> omega

#print axioms exclude
#print axioms wrongB
#print axioms wrongH

end
end Rim.EdgeFinish
