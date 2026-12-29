import Strategy

/- Sensitivity only. Retain the starting board on the first move.
   Omit the pre-move board precisely on changes of disk thereafter. -/
namespace EC5.SwitchTest
variable {n : Nat}

def switchStep (s : State n) (a : Move n) : State n :=
  if s.last ≠ none ∧ s.last ≠ some a.1 then
    { step s a with before := [] }
  else step s a

theorem coherent {s : State n} (h : Coherent s) (a : Move n) :
    Coherent (switchStep s a) := by
  unfold switchStep
  split
  · simp [Coherent]
  · exact coherent_step h a

/-- A finite tree with one chosen move on the designated player's turns
    and every possible reply on the opposing turns. No stalling leaf. -/
inductive Tree : Bool → State n → Prop
  | terminal {s} : finished s.pos s.started → Tree false s
  | choose {s a} : legal true s a → Tree false (switchStep s a) → Tree true s
  | reply {s} : (∃ a, legal true s a) →
      (∀ a, legal true s a → Tree true (switchStep s a)) → Tree false s

def check : Nat → Bool → State n → Bool
  | 0,b,s => !b && stop (view s)
  | k+1,b,s =>
    if stop (view s) then !b else
      let c := actions true (view s)
      if b then c.any fun a => check k false (switchStep s a)
      else !c.isEmpty && c.all fun a => check k true (switchStep s a)

theorem sound {k b} {s : State n} (h : Coherent s)
    (ok : check k b s = true) : Tree b s := by
  induction k generalizing s b with
  | zero =>
    cases b
    · exact .terminal ((stopping s).mp (by simpa [check] using ok))
    · simp [check] at ok
  | succ k ih =>
    rw [check] at ok
    split at ok
    · rename_i t
      cases b
      · exact .terminal ((stopping s).mp t)
      · contradiction
    cases b with
    | true =>
      simp only [ite_true,List.any_eq_true] at ok
      obtain ⟨a,m,z⟩ := ok
      exact .choose ((exact_moves h true a).mp m) (ih (coherent h a) z)
    | false =>
      simp only [Bool.false_eq_true,ite_false,Bool.and_eq_true,Bool.not_eq_true',
        List.all_eq_true] at ok
      apply Tree.reply
      · cases e : actions true (view s) with
        | nil => simp [e] at ok
        | cons a as =>
          exact ⟨a,(exact_moves h true a).mp (by rw [e];exact List.mem_cons_self)⟩
      · intro a l
        exact ih (coherent h a) (ok.2 a ((exact_moves h true a).mpr l))

set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

theorem two_controls : Tree false (opening 5) ∧ Tree false (opening 6) := by
  constructor
  · exact sound (k:=6) (by simp [Coherent,opening]) (by decide +kernel)
  · exact sound (k:=6) (by simp [Coherent,opening]) (by decide +kernel)

theorem switch_only (s : State n) (a : Move n) :
    (switchStep s a).before =
      if s.last = none then [s.pos] else
      if s.last = some a.1 then s.pos :: s.before else [] := by
  by_cases e : s.last = none
  · simp [switchStep,e,step]
  · by_cases f : s.last = some a.1 <;> simp [switchStep,e,step,f]

end EC5.SwitchTest
#print axioms EC5.SwitchTest.switch_only
#print axioms EC5.SwitchTest.sound
#print axioms EC5.SwitchTest.two_controls
