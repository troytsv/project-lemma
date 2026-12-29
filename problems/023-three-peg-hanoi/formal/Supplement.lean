import Gate
import Liveness
import Switch

namespace EC5

/-- Three pegs on the normal EC5 opening. Even a switch of disks remembers
    the whole board before that move. Any legal ongoing position can continue. -/
theorem manuscript :
    Contract.Exact ∧
    (∀ (n : Nat) (s : State n) (a : Move n), s.last ≠ some a.1 →
      (step s a).before = [s.pos] ∧ ¬ legal true (step s a) (a.1,s.pos a.1)) ∧
    (∀ (n : Nat), 0 < n → ∀ s : State n, Reach true s →
      ¬finished s.pos s.started → ∃ a, legal true s a) :=
  ⟨Contract.verified,Supplement.contract.2,Supplement.contract.1⟩

theorem contrast :
    Game.draw 5 ∧ Game.draw 6 ∧
    SwitchTest.Tree false (opening 5) ∧ SwitchTest.Tree false (opening 6) :=
  ⟨((Game.classification 5 (by decide)).2.2).mpr (by decide),
   ((Game.classification 6 (by decide)).2.2).mpr (by decide),SwitchTest.two_controls⟩

end EC5

#print axioms EC5.manuscript
#print axioms EC5.contrast
#print axioms EC5.Contract.Exact
