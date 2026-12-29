import Supplement

namespace EC5.SwitchTest
variable {n : Nat}

/-- On turn two move disk 2. Thereafter move disk 1, away from the
    starting peg precisely when reversing its just-switched move. -/
def prescribed (left : Nat) (s : State n) (a : Move n) : Bool :=
  if left == 5 then a.1.val == 1 else
    a.1.val == 0 && ((s.last == some a.1) == (a.2 != 0))

/-- At most k moves remain. The designated side chooses on true.
    On false every legal reply, without prefiltering, must be covered.
    Every edge actually used must move disk 1 or disk 2 (zero based here). -/
inductive Short : Nat → Bool → State n → Prop
  | terminal {k s} : finished s.pos s.started → Short k false s
  | choose {k s a} : legal true s a → a.1.val < 2 → prescribed (k+1) s a = true →
      Short k false (switchStep s a) → Short (k+1) true s
  | reply {k s} : (∃ a, legal true s a) →
      (∀ a, legal true s a → a.1.val < 2) →
      (∀ a, legal true s a → Short k true (switchStep s a)) →
      Short (k+1) false s

def scan : Nat → Bool → State n → Bool
  | 0,b,s => !b && stop (view s)
  | k+1,b,s =>
    if stop (view s) then !b else
    let c := actions true (view s)
    let next := fun a : Move n => decide (a.1.val < 2) && scan k (!b) (switchStep s a)
    if b then c.any (fun a => prescribed (k+1) s a && next a) else !c.isEmpty && c.all next

theorem scan_sound {k b} {s : State n} (h : Coherent s)
    (ok : scan k b s = true) : Short k b s := by
  induction k generalizing s b with
  | zero =>
    cases b
    · exact .terminal ((stopping s).mp (by simpa [scan] using ok))
    · simp [scan] at ok
  | succ k ih =>
    rw [scan] at ok
    split at ok
    · rename_i t
      cases b
      · exact .terminal ((stopping s).mp t)
      · contradiction
    cases b
    · simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.not_eq_true',
        List.all_eq_true, decide_eq_true_iff] at ok
      apply Short.reply
      · cases e : actions true (view s) with
        | nil => simp [e] at ok
        | cons a as =>
          exact ⟨a,(exact_moves h true a).mp (by rw [e];exact List.mem_cons_self)⟩
      · exact fun a l => (ok.2 a ((exact_moves h true a).mpr l)).1
      · exact fun a l => ih (coherent h a) (ok.2 a ((exact_moves h true a).mpr l)).2
    · simp only [ite_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_iff] at ok
      obtain ⟨a,m,v,q,z⟩ := ok
      exact .choose ((exact_moves h true a).mp m) q v (ih (coherent h a) z)

theorem Short.tree {b k} {s : State n} (h : Short k b s) : Tree b s := by
  induction h with
  | terminal e => exact .terminal e
  | choose l _ _ _ ih => exact .choose l ih
  | reply e _ _ ih => exact .reply e ih

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem seed : Short 6 false (opening 5) :=
  scan_sound (by simp [Coherent,opening]) (by decide +kernel)

end EC5.SwitchTest
#print axioms EC5.SwitchTest.seed
#print axioms EC5.SwitchTest.scan_sound
