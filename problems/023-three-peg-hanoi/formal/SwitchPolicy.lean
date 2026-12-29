import Transfer

namespace EC5.SwitchTest
open Game
variable {n : Nat}

/-- Same policy type and legal-move semantics as in Game. Only the
    history update in the successor uses the changed convention. -/
def play (x : Node n) (a : Move n) : Node n :=
  ⟨switchStep x.state a,!x.first,a :: x.history⟩

inductive Follows (p : Policy n) : Node n → Prop
  | start : Follows p (beginAt n)
  | more {x a} : Follows p x → permits false p x a → Follows p (play x a)

def wonBySix (n : Nat) : Prop :=
  ∃ p : Policy n, ∀ x : Node n, Follows p x →
    x.history.length ≤ 6 ∧
    ((finished x.state.pos x.state.started ∧ x.first = true) ∨
     (x.history.length < 6 ∧ ∃ a, permits false p x a)) ∧
    ∀ a, permits false p x a → a.1.val < 2 ∧
       (x.first = false → prescribed (6-x.history.length) x.state a = true)

private theorem pick {k} {s : State n} (z : Short k true s) :
    ∃ a, legal true s a ∧ a.1.val < 2 ∧ prescribed k s a = true ∧
      Short (k-1) false (switchStep s a) := by
  cases z with
  | choose l m p u => exact ⟨_,l,m,p,u⟩

theorem realize (z : Short 6 false (opening n)) : wonBySix n := by
  classical
  let p : Policy n := fun hist s =>
    if h : Short (6-hist.length) true s then some (Classical.choose (pick h)) else none
  have bound (x : Node n) (k : Nat) (a : Move n)
      (m : Short k (!x.first) x.state) (r : k = 6-x.history.length)
      (u : permits false p x a) :
      0 < k ∧ Short (k-1) x.first (switchStep x.state a) ∧ a.1.val < 2 ∧
      (x.first = false → prescribed k x.state a = true) := by
    cases e : x.first
    · rw [e] at m
      change Short k true _ at m
      have nonzero : 0 < k := by cases m; omega
      subst k
      have chosen := u.2 e
      simp only [p,dite_eq_left m,Option.some.injEq] at chosen
      have spec := Classical.choose_spec (pick m)
      rw [chosen] at spec
      exact ⟨nonzero,spec.2.2.2,spec.2.1,fun _ => spec.2.2.1⟩
    · rw [e] at m
      change Short k false _ at m
      cases m with
      | terminal f => exact (u.1.1 f).elim
      | reply _ low all => exact ⟨by omega,all a u.1,low a u.1,by simp⟩
  have keep (x : Node n) (u : Follows p x) :
      x.history.length ≤ 6 ∧ Short (6-x.history.length) (!x.first) x.state := by
    induction u with
    | start => exact ⟨by simp [beginAt],z⟩
    | @more x a _ m ih =>
      obtain ⟨pos,step,_,_⟩ := bound x _ a ih.2 rfl m
      simp only [play,List.length_cons,Bool.not_not]
      refine ⟨by omega,?_⟩
      rwa [show 6 - (x.history.length + 1) = 6 - x.history.length - 1 by omega]
  refine ⟨p,?_⟩
  intro x u
  obtain ⟨k,m⟩ := keep _ u
  refine ⟨k,?_,fun a h => (bound _ _ _ m rfl h).2.2⟩
  generalize e : 6 - x.history.length = left at m
  cases t : x.first
  · rw [t] at m
    change Short left true _ at m
    have pos : 0 < left := by cases m; omega
    rw [←e] at m
    exact Or.inr ⟨by omega,_,(Classical.choose_spec (pick m)).1,
      fun _ => by simp only [p,dite_eq_left m]⟩
  · rw [t] at m
    change Short left false _ at m
    cases m with
    | terminal f => exact Or.inl ⟨f,rfl⟩
    | reply ex _ _ =>
      obtain ⟨a,l⟩ := ex
      exact Or.inr ⟨by omega,a,l,fun h => (by simp [t] at h)⟩

theorem all_sizes (n : Nat) (large : 5 ≤ n) : Game.draw n ∧ wonBySix n :=
  ⟨((Game.classification n (by omega)).2.2).mpr large,realize (uniform large)⟩

end EC5.SwitchTest
#print axioms EC5.SwitchTest.Short.tree
#print axioms EC5.SwitchTest.realize
#print axioms EC5.SwitchTest.all_sizes
