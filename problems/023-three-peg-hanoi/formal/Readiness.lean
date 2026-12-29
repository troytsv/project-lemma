import HistoryGate

namespace EC5.Audit
open Game SwitchTest
variable {n : Nat}

/-- Both roles are protected for each reachable representative of the stated arrival. -/
theorem arrivals (a b c : Peg) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    (∃ s : State 5, Reach true s ∧ view s = arrival a b c) ∧
    ∀ s : State 5, Reach true s → view s = arrival a b c → Draw true s := by
  refine ⟨Sample.reachable a b c ab ac bc,?_⟩
  intro s r e
  have safe (t : Bool) : Safe true t s :=
    guard_lift r Cert.table.region (by rw [e]; exact Cert.atReturn a b c ab ac bc t)
      Cert.closed.1 Cert.closed.2
  exact ⟨safe true,safe false⟩

/-- All opposing moves are permitted. An absent selection cannot protect the player. -/
theorem faithful (b : Bool) (p : Policy n) (x : Node n)
    (h : survives b p) (u : Game.Prefix b p x)
    (active : ¬finished x.state.pos x.state.started) :
    (x.first ≠ b → ∀ a, permits b p x a ↔ legal true x.state a) ∧
    (x.first = b → ∃ a, p x.history x.state = some a ∧ legal true x.state a ∧
        ∀ c, permits b p x c → c = a) := by
  refine ⟨fun off a => ⟨fun v => v.1, fun l => ⟨l,fun e => (off e).elim⟩⟩,?_⟩
  intro onTurn
  rcases h x u with win|⟨a,l,v⟩
  · exact (active win.1).elim
  exact ⟨a,v onTurn,l,fun _ r => Option.some.inj ((r.2 onTurn).symm.trans (v onTurn))⟩

theorem changed (hn : 5 ≤ n) :
    ∃ p : Policy n, (∀ x, HistorySpec.Prefix p x →
       x.history.length ≤ 6 ∧
       (¬Contract.over x.state → ∃ a, HistorySpec.permitted p x a) ∧
       (Contract.over x.state → x.first = true)) ∧
      ¬∃ f : Nat → Node n, f 0 = beginAt n ∧
        ∀ k, ∃ a, HistorySpec.permitted p (f k) a ∧ f (k+1) = HistorySpec.next (f k) a := by
  obtain ⟨p,h⟩ := (HistorySpec.verified n hn).2
  refine ⟨p,?_,?_⟩
  · intro x u
    obtain ⟨bound,out,_⟩ := h x u
    refine ⟨bound,?_⟩
    rcases out with ⟨d,e⟩ | ⟨_,a,m⟩
    · exact ⟨fun k => (k d).elim,fun _ => e⟩
    · exact ⟨fun _ => ⟨a,m⟩,fun z => (m.1.1 z).elim⟩
  · rintro ⟨f,start,each⟩
    have all (k : Nat) : HistorySpec.Prefix p (f k) ∧ (f k).history.length = k := by
      induction k with
      | zero => rw [start]; exact ⟨.first,rfl⟩
      | succ k ih =>
        obtain ⟨a,m,e⟩ := each k
        rw [e]
        exact ⟨.add ih.1 m,by simp [HistorySpec.next,ih.2]⟩
    obtain ⟨u,len⟩ := all 7
    have le := (h _ u).1
    omega

def one := step (opening 5) (0,1)
def keep := step one (1,2)
def omitHistory := switchStep one (1,2)
def onto := switchStep omitHistory (0,2)
def back := switchStep onto (0,1)

theorem diagram :
    legal true (opening 5) (0,1) ∧
    legal true one (1,2) ∧ switchStep (opening 5) (0,1) = one ∧
    keep.before = [one.pos] ∧ omitHistory.before = [] ∧
    actions true (view keep) = [(0,2)] ∧
    actions true (view omitHistory) = [(0,2),(1,0)] ∧
    (0,1) ∈ actions true (view onto) ∧ (2,1) ∈ actions true (view onto) ∧
    back.before = [onto.pos] ∧ actions true (view back) = [(1,0)] := by
  have z := (Reach.initial (runs:=true) (n:=5)).coherent
  rw [←exact_moves z, ←exact_moves (show Coherent one from coherent_step z (0,1))]
  refine ⟨by decide +kernel,by decide +kernel,rfl,rfl,rfl,?_⟩
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,rfl,by decide +kernel⟩

def beforeFive := step (step (step (step (opening 3) (0,1)) (0,2)) (1,1)) (0,1)
def beforeEight := step (step (step beforeFive (2,2)) (0,0)) (1,2)

private theorem visit {s : State 3} (r : Reach true s) {a : Move 3}
    (m : a ∈ actions true (view s)) : Reach true (step s a) :=
  .play r ((exact_moves r.coherent true a).mp m)

theorem threeCorrection :
    Reach true beforeFive ∧ Reach true beforeEight ∧
    (∀ a, legal true beforeFive a ↔ a = (0,0) ∨ a = (2,2)) ∧
    (∀ a, legal true beforeEight a ↔ a = (0,2)) ∧
    Contract.over (step beforeEight (0,2)) ∧ ¬Contract.over (step beforeEight (0,1)) := by
  have h : Reach true beforeFive :=
    visit (visit (visit (visit .initial (by decide +kernel)) (by decide +kernel))
      (by decide +kernel)) (by decide +kernel)
  have g : Reach true beforeEight :=
    visit (visit (visit h (by decide +kernel)) (by decide +kernel)) (by decide +kernel)
  refine ⟨h,g,?_,?_,?_,?_⟩
  · have moves : actions true (view beforeFive) = [(0,0),(2,2)] := by decide +kernel
    intro a
    rw [←exact_moves h.coherent,moves]
    simp
  · have moves : actions true (view beforeEight) = [(0,2)] := by decide +kernel
    intro a
    rw [←exact_moves g.coherent,moves]
    simp
  · exact ⟨rfl,2,by decide +kernel⟩
  · rintro ⟨_,x,t⟩
    have w := (t 0).trans (t 1).symm
    exact (show (1 : Fin 3) ≠ 2 by decide) w

def byTurn (n : Nat) (side : Bool) (k : Nat) : Prop :=
  ∃ p : Policy n, Contract.protects side p ∧ ∀ x, Game.Prefix side p x → x.history.length ≤ k

private theorem clock {b : Bool} {k : Nat}
    (ok : forceWithin true k b (view (opening n)) = true) : byTurn n b k := by
  have start : clocked k 0 b (opening n) := ⟨Nat.zero_le _,.initial,ok⟩
  obtain ⟨p,s,h⟩ := policy_of (timer k) start
  exact ⟨p,s,fun x m => (h x m).1⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem smallBounds :
    byTurn 1 true 1 ∧ byTurn 2 false 4 ∧ byTurn 3 false 10 ∧ byTurn 4 false 20 :=
  ⟨clock (by decide +kernel),clock (by decide +kernel),clock (by decide +kernel),
    clock (by decide +kernel)⟩

end EC5.Audit
#print axioms EC5.Audit.arrivals
#print axioms EC5.Audit.faithful
#print axioms EC5.Audit.changed
#print axioms EC5.Audit.diagram
#print axioms EC5.Audit.threeCorrection
#print axioms EC5.Audit.smallBounds
