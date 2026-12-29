import Classification

namespace EC5.Supplement
variable {n : Nat}

private theorem off_peg (p : Board n) (peg : Peg) (x : Fin n) (h : p x ≠ peg) :
    ∃ d, p d ≠ peg ∧ ∀ j : Fin n, j < d → p j = peg := by
  suffices aux : ∀ k : Nat, ∀ i : Fin n, i.val = k → p i ≠ peg →
      ∃ d, p d ≠ peg ∧ ∀ j : Fin n, j < d → p j = peg from aux _ x rfl h
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i e q
    by_cases all : ∀ j, j < i → p j = peg
    · exact ⟨i,q,all⟩
    · obtain ⟨j,lt,f⟩ : ∃ j, j < i ∧ p j ≠ peg :=
        Classical.byContradiction fun no => all fun j lt =>
          Classical.byContradiction fun f => no ⟨j,lt,f⟩
      exact ih _ (show j.val < k by omega) j rfl f

/-- Even a reachable aligned position cannot be a nonterminal dead end. -/
theorem unfinished_has_move (hn : 0 < n) (s : State n) (r : Reach true s)
    (active : ¬finished s.pos s.started) : ∃ a, legal true s a := by
  have spare : ∀ x y : Peg, ∃ z, x ≠ z ∧ y ≠ z := by decide
  let first : Fin n := ⟨0,hn⟩
  have possible : ∃ a, raw true s a := by
    by_cases h : s.last = some first
    · have started : s.started = true := by
        rcases initial_or_started r with rfl|u
        · contradiction
        · exact u
      obtain ⟨x,m⟩ : ∃ x, s.pos x ≠ s.pos first := Classical.byContradiction fun no =>
        active ⟨started,s.pos first,fun i => Classical.byContradiction fun e => no ⟨i,e⟩⟩
      obtain ⟨d,diff,small⟩ := off_peg _ _ x m
      obtain ⟨z,a,b⟩ := spare (s.pos d) (s.pos first)
      refine ⟨(d,z),⟨a,?_⟩,?_⟩
      · intro j lt
        change s.pos j ≠ s.pos d ∧ s.pos j ≠ z
        rw [small j lt]
        exact ⟨diff.symm,b⟩
      · intro k
        exact (diff (congrArg s.pos (Option.some.inj (k.symm.trans h)))).elim
    · obtain ⟨z,f,_⟩ := spare (s.pos first) (s.pos first)
      exact ⟨(first,z),⟨f,by intro i hi; exact (Nat.not_lt_zero i.val hi).elim⟩,
        fun e => (h e).elim⟩
  by_cases pr : ∃ a, raw true s a ∧ priority s.pos a
  · obtain ⟨a,l,p⟩ := pr
    exact ⟨a,active,l,Or.inl p⟩
  · obtain ⟨a,l⟩ := possible
    exact ⟨a,active,l,Or.inr pr⟩

/-- The board immediately before EVERY switch is the first board in
    the new round. A direct reversal of that move is forbidden. -/
theorem switch_rule (s : State n) (a : Move n) (change : s.last ≠ some a.1) :
    (step s a).before = [s.pos] ∧
    ¬ legal true (step s a) (a.1,s.pos a.1) := by
  have prev : (step s a).before = [s.pos] := by simp [step,change]
  refine ⟨prev,?_⟩
  intro l
  have rev : put (step s a).pos (a.1,s.pos a.1) = s.pos := by
    funext i
    by_cases h : i = a.1 <;> simp [step,put,h]
  apply (l.2.1.2 rfl).2
  rw [prev,rev]
  exact List.mem_cons_self

theorem contract :
    (∀ (n : Nat), 0 < n → ∀ s : State n, Reach true s →
       ¬ (s.started = true ∧ ∃ q : Fin 3, ∀ d, s.pos d = q) → ∃ a, legal true s a) ∧
    (∀ (n : Nat) (s : State n) (a : Move n), s.last ≠ some a.1 →
       (step s a).before = [s.pos] ∧ ¬ legal true (step s a) (a.1,s.pos a.1)) :=
  ⟨fun _ => unfinished_has_move,fun _ => switch_rule⟩

end EC5.Supplement

#print axioms EC5.Supplement.unfinished_has_move
#print axioms EC5.Supplement.switch_rule
#print axioms EC5.Supplement.contract
