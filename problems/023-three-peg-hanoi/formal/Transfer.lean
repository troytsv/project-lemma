import Short

namespace EC5.SwitchTest
variable {n : Nat} {hn : 5 < n} {s : State n} {t : State 5}

/-- Do not use original-rule reachability for histories of the altered game. -/
structure Match (hn : 5 < n) (s : State n) (t : State 5) : Prop where
  big : Coherent s
  small : Coherent t
  stack : aligned s.pos
  same : project hn (view s) = view t
  init : s.last = none ↔ t.last = none

theorem Match.moves (h : Match hn s t) (a : Move n) :
    legal true s a ↔ ∃ c, legal true t c ∧ a = up hn c := by
  have same (c : Move 5) : legal true s (up hn c) ↔ legal true t c := by
    rw [←exact_moves h.big,←exact_moves h.small,action_up hn (v:=view s) h.stack,h.same]
  constructor
  · intro l
    have member := (exact_moves h.big true a).mpr l
    obtain ⟨c,rfl⟩ := small_base hn (v:=view s) h.stack ((action_iff _ _).mp member).2.1
    exact ⟨c,(same c).mp l,rfl⟩
  · rintro ⟨c,m,rfl⟩
    exact (same c).mpr m

theorem Match.over (h : Match hn s t) :
    finished s.pos s.started ↔ finished t.pos t.started := by
  rw [←stopping,←stopping,stop_eq hn (v:=view s) h.stack,h.same]

private theorem erase (s : State n) (a : Move n)
    (change : s.last ≠ none ∧ s.last ≠ some a.1) :
    view (switchStep s a) = {after (view s) a with ban := fun _ => false} := by
  rw [←step_view,switchStep,ite_eq_left change]
  rfl

theorem Match.next_four (h : Match hn s t) (c : Move 5) (low : c.1.val < 4) :
    Match hn (switchStep s (up hn c)) (switchStep t c) := by
  refine ⟨coherent h.big _,coherent h.small _,?_,?_,?_⟩
  · intro i j hi hj
    have k : (up hn c).1.val = c.1.val := rfl
    have li : i ≠ (up hn c).1 := by omega
    have lj : j ≠ (up hn c).1 := by omega
    simp only [switchStep]
    split <;> simp [step,put,li,lj,h.stack i j hi hj]
  · have prev : s.last = some (up hn c).1 ↔ t.last = some c.1 := by
      have q := (last_eq hn (view s) c.1).symm
      rw [h.same] at q
      exact q
    have test : (s.last ≠ none ∧ s.last ≠ some (up hn c).1) ↔
        (t.last ≠ none ∧ t.last ≠ some c.1) := and_congr (not_congr h.init) (not_congr prev)
    by_cases e : t.last ≠ none ∧ t.last ≠ some c.1
    · rw [erase _ _ (test.mpr e),erase _ _ e]
      change {project hn (after (view s) (up hn c)) with ban := fun _ => false} = _
      rw [project_after,h.same]
    · rw [switchStep,ite_eq_right (mt test.mp e),switchStep,ite_eq_right e,step_view,step_view,
        project_after,h.same]
  · unfold switchStep
    split <;> split <;> simp [step]

theorem Match.next (h : Match hn s t) (c : Move 5) (low : c.1.val < 2) :
    Match hn (switchStep s (up hn c)) (switchStep t c) :=
  h.next_four c (by omega)

theorem Short.transfer {k b} (p : Short k b t) (h : Match hn s t) : Short k b s := by
  induction p generalizing s with
  | terminal e => exact .terminal (h.over.mpr e)
  | @choose k t c l m z _ ih =>
    have eq : (s.last == some (up hn c).1) = (t.last == some c.1) := by
      rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]
      have q := (last_eq hn (view s) c.1).symm
      rw [h.same] at q
      exact q
    refine .choose ((h.moves _).mpr ⟨c,l,rfl⟩) m ?_ (ih (h.next _ m))
    unfold prescribed
    rw [eq]
    exact z
  | reply ex low _ ih =>
    apply Short.reply
    · obtain ⟨c,l⟩ := ex
      exact ⟨_,(h.moves _).mpr ⟨c,l,rfl⟩⟩
    · intro a m
      obtain ⟨c,l,rfl⟩ := (h.moves a).mp m
      exact low c l
    · intro a m
      obtain ⟨c,l,rfl⟩ := (h.moves a).mp m
      exact ih c l (h.next c (low c l))

theorem uniform (hn : 5 ≤ n) : Short 6 false (opening n) := by
  by_cases e : n = 5
  · subst n
    exact seed
  · have more : 5 < n := by omega
    exact seed.transfer (hn:=more) ⟨by simp [Coherent,opening],by simp [Coherent,opening],
      fun _ _ _ _ => rfl,rfl,by simp [opening]⟩

end EC5.SwitchTest
#print axioms EC5.SwitchTest.Match.moves
#print axioms EC5.SwitchTest.Match.next
#print axioms EC5.SwitchTest.uniform
