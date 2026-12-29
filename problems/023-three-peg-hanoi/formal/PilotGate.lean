import Boundary
open EC5
namespace EC5.Gate

theorem small :
    Force true true (opening 1) ∧ Force true false (opening 2) ∧
    Force true false (opening 3) ∧ Force true false (opening 4) ∧
    Force false true (opening 2) ∧ ¬ Force false false (opening 2) :=
  ⟨first_one,second_two,second_three,second_four,changed_two,mutation.2⟩

theorem choices {n : Nat} (s : State n) (r : Reach true s) (a : Move n) :
    a ∈ actions true (view s) ↔
    ¬finished s.pos s.started ∧
    (fits s.pos a ∧ (s.last = some a.1 → True ∧ put s.pos a ∉ s.before)) ∧
    (priority s.pos a ∨ ¬∃ b, raw true s b ∧ priority s.pos b) := by
  simpa only [legal,raw,true_and,eq_self] using exact_moves r.coherent true a

theorem live {n : Nat} (hn : 0 < n) (s : State n) (sep : ¬aligned s.pos) :
    ¬finished s.pos s.started ∧ ∃ a, legal true s a := separated_live hn sep

theorem reenter {n : Nat} (hn : 5 < n) (s : State n) (a : Move n)
    (r : Reach true s) (sep : ¬aligned s.pos) (l : legal true s a)
    (ret : aligned (step s a).pos) :
    a.1.val = 4 ∧ s.last ≠ some a.1 ∧ (step s a).before = [s.pos] ∧
    Arrived (project hn (view (step s a))) ∧
    ∃ dst, (project hn (view (step s a)),dst) ∈ Sample.sampled ∧
       row (project hn (view (step s a))) dst = true := by
  obtain ⟨d,f,_,h,_⟩ := return_shape hn r sep l ret
  exact ⟨d,f,h,Sample.reentry_reachable hn r sep l ret,Sample.all_returns hn r sep l ret⟩

theorem conditional_draw :
    (∀ t : State 5, Reach true t → view t ∈ Sample.frontier → Draw true t) →
    Draw true (opening 5) ∧
    ∀ x y z : Peg, x ≠ y → x ≠ z → y ≠ z →
      Arrived (arrival x y z) ∧
      ∀ s, Reach true s → view s = arrival x y z → Draw true s := Sample.target_if

end EC5.Gate

#print axioms EC5.Gate.small
#print axioms EC5.Gate.choices
#print axioms EC5.Gate.live
#print axioms EC5.Gate.reenter
#print axioms EC5.Gate.conditional_draw
#print axioms EC5.Sample.reachable
#print axioms EC5.Draw.neither
#print axioms EC5.guard_lift
