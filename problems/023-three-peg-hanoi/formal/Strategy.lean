import Physical

namespace EC5
variable {n : Nat} {runs : Bool}

/-- Side true is on turn. A winning tree selects its own legal reply and covers
    every opponent reply. A leaf is a tower completed by the selected side. -/
inductive Force (runs : Bool) : Bool → State n → Prop
  | done {s} : finished s.pos s.started → Force runs false s
  | choose {s a} : legal runs s a → Force runs false (step s a) → Force runs true s
  | reply {s} : (∃ a, legal runs s a) →
      (∀ a, legal runs s a → Force runs true (step s a)) → Force runs false s

/-- A strategy invariant. Choose one safe move on our turn, handle every
    opponent move on theirs. Infinite paths are safe. -/
def Guards (runs : Bool) (R : Bool → State n → Prop) : Prop :=
  (∀ s, R true s → ∃ a, legal runs s a ∧ R false (step s a)) ∧
  (∀ s, R false s → finished s.pos s.started ∨
    ((∃ a, legal runs s a) ∧ ∀ a, legal runs s a → R true (step s a)))

def Safe (runs : Bool) (turn : Bool) (s : State n) : Prop :=
  ∃ R, Guards runs R ∧ R turn s

def Draw (runs : Bool) (s : State n) := Safe runs true s ∧ Safe runs false s

theorem Force.safe {s : State n} {turn} (h : Force runs turn s) : Safe runs turn s := by
  refine ⟨Force runs, ⟨?_,?_⟩,h⟩
  · intro t p
    cases p with
    | choose l w => exact ⟨_,l,w⟩
  · intro t p
    cases p with
    | done e => exact Or.inl e
    | reply ex f => exact Or.inr ⟨ex,f⟩

theorem Force.excludes {s : State n} {turn} (h : Force runs turn s) : ¬Safe runs (!turn) s := by
  rintro ⟨R,g,b⟩
  induction h with
  | done t =>
    obtain ⟨_,l,_⟩ := g.1 _ b
    exact l.1 t
  | choose l _ ih =>
    rcases g.2 _ b with e | ⟨_,f⟩
    · exact l.1 e
    · exact ih (f _ l)
  | reply _ _ ih =>
    obtain ⟨a,l,k⟩ := g.1 _ b
    exact ih _ l k

theorem Draw.neither {s : State n} (d : Draw runs s) :
    ¬Force runs true s ∧ ¬Force runs false s :=
  ⟨fun h => h.excludes d.2, fun h => h.excludes d.1⟩

theorem stopping (s : State n) :
    stop (view s) = true ↔ finished s.pos s.started := by
  unfold stop
  rw [Bool.and_eq_true, decide_eq_true_iff]
  rfl

def forceWithin (runs : Bool) : Nat → Bool → View n → Bool
  | 0, turn, v => !turn && stop v
  | k+1, turn, v =>
    if stop v then !turn else
      let choices := actions runs v
      if turn then choices.any fun a => forceWithin runs k false (after v a)
      else !choices.isEmpty && choices.all fun a => forceWithin runs k true (after v a)

theorem force_sound {k : Nat} {s : State n} {turn : Bool} (r : Reach runs s)
    (ok : forceWithin runs k turn (view s) = true) : Force runs turn s := by
  induction k generalizing s turn with
  | zero =>
    cases turn with
    | true => simp [forceWithin] at ok
    | false =>
      exact .done ((stopping s).mp (by simpa [forceWithin] using ok))
  | succ k ih =>
    rw [forceWithin] at ok
    split at ok
    · rename_i e
      cases turn
      · exact .done ((stopping s).mp e)
      · contradiction
    · cases turn with
      | true =>
        simp only [ite_true,List.any_eq_true] at ok
        obtain ⟨a,m,z⟩ := ok
        have l := (exact_moves r.coherent runs a).mp m
        apply Force.choose l
        apply ih (.play r l)
        rwa [step_view]
      | false =>
        simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.not_eq_true',
          List.all_eq_true] at ok
        apply Force.reply
        · have ex : ∃ a, a ∈ actions runs (view s) := by
            have m := ok.1
            cases e : actions runs (view s) with
            | nil => simp [e] at m
            | cons a as => exact ⟨a,List.mem_cons_self⟩
          obtain ⟨a,m⟩ := ex
          exact ⟨a,(exact_moves r.coherent runs a).mp m⟩
        · intro a l
          apply ih (.play r l)
          rw [step_view]
          exact ok.2 a ((exact_moves r.coherent runs a).mpr l)

/-- Lift any certified non-losing region to the physical game. Only reachable
    histories are included in the invariant. -/
theorem guard_lift {s : State n} {turn : Bool} (r : Reach runs s)
    (R : Bool → View n → Prop) (inside : R turn (view s))
    (own : ∀ v, R true v → ∃ a ∈ actions runs v, R false (after v a))
    (opp : ∀ v, R false v → stop v = true ∨
      ((∃ a, a ∈ actions runs v) ∧ ∀ a ∈ actions runs v, R true (after v a))) :
    Safe runs turn s := by
  refine ⟨fun b t => Reach runs t ∧ R b (view t), ⟨?_,?_⟩,r,inside⟩
  · rintro t ⟨ht,h⟩
    obtain ⟨a,m,u⟩ := own _ h
    have l := (exact_moves ht.coherent runs a).mp m
    exact ⟨a,l,.play ht l,by rwa [step_view]⟩
  · rintro t ⟨ht,h⟩
    rcases opp _ h with e | ⟨⟨a,m⟩,all⟩
    · exact Or.inl ((stopping t).mp e)
    · refine Or.inr ⟨⟨a,(exact_moves ht.coherent runs a).mp m⟩,?_⟩
      intro b l
      exact ⟨.play ht l,by rw [step_view]; exact all b ((exact_moves ht.coherent runs b).mpr l)⟩

theorem second_two : Force true false (opening 2) := by
  apply force_sound (k:=4) .initial
  decide +kernel

theorem changed_two : Force false true (opening 2) := by
  apply force_sound (k:=3) .initial
  decide +kernel

end EC5
