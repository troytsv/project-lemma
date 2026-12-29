import Classification
import Boundary

/- Independent contract over physical policies, turns, histories and boards.
   No use of labels, strategies from the certificate, or projected moves in
   the statement. The endpoint predicate below is expanded from EC5. -/
namespace EC5.Contract
open EC5.Game
variable {n : Nat}

def option (s : State n) (a : Move n) : Prop :=
  s.pos a.1 ≠ a.2 ∧
  (∀ i, i < a.1 → s.pos i ≠ s.pos a.1 ∧ s.pos i ≠ a.2) ∧
  (s.last = some a.1 → (fun i => if i = a.1 then a.2 else s.pos i) ∉ s.before)

def adjacent (s : State n) (a : Move n) : Prop :=
  ∃ d : Fin n, d.val = a.1.val+1 ∧ s.pos d = a.2

def over (s : State n) : Prop :=
  s.started = true ∧ ∃ x : Fin 3, ∀ d, s.pos d = x

theorem rules (s : State n) (a : Move n) :
    legal true s a ↔ ¬over s ∧ option s a ∧
    (adjacent s a ∨ ¬∃ b, option s b ∧ adjacent s b) := by
  simp only [legal,over,raw,option,adjacent,fits,priority,finished,true_and,eq_self,and_assoc]
  rfl

theorem neighbor_exposed {s : State n} {a : Move n} (ok : option s a)
    {d : Fin n} (k : d.val = a.1.val+1) (onto : s.pos d = a.2) :
    ∀ i : Fin n, i < d → s.pos i ≠ s.pos d := by
  intro i lt
  rw [onto]
  by_cases e : i = a.1
  · exact e.symm ▸ ok.1
  · exact (ok.2.1 i (by omega)).2

theorem transition (x : Node n) (a : Move n) :
    advance x a =
      ⟨⟨(fun i => if i = a.1 then a.2 else x.state.pos i),some a.1,
          x.state.pos :: (if x.state.last = some a.1 then x.state.before else []),
          x.state.started || decide (a.1.val = 0)⟩,
        !x.first,a :: x.history⟩ := rfl

theorem physical {b} {p : Policy n} {x : Node n} (u : Prefix b p x) :
    Reach true x.state := by
  induction u with
  | start => exact .initial
  | more _ h ih => exact .play ih h.1

def complies (b : Bool) (p : Policy n) (x : Node n) (a : Move n) :=
  legal true x.state a ∧ (x.first = b → p x.history x.state = some a)

def protects (b : Bool) (p : Policy n) :=
  ∀ x : Node n, Prefix b p x →
    (over x.state ∧ x.first ≠ b) ∨ ∃ a, complies b p x a

def forever (b : Bool) (p : Policy n) (f : Nat → Node n) :=
  f 0 = (⟨⟨fun _ => 0,none,[],false⟩,true,[]⟩ : Node n) ∧
  ∀ k, ∃ a, complies b p (f k) a ∧ f (k+1) = advance (f k) a

def forces (n : Nat) (b : Bool) :=
  ∃ p : Policy n, protects b p ∧ ¬∃ f, forever b p f

def Exact : Prop :=
  ∀ n : Nat, 0 < n →
    (forces n true ↔ n = 1) ∧
    (forces n false ↔ 2 ≤ n ∧ n ≤ 4) ∧
    ((¬forces n true ∧ ¬forces n false) ∧
        (∃ (p q : Policy n) (f : Nat → Node n), protects true p ∧ protects false q ∧
          forever true p f ∧ forever false q f) ↔ 5 ≤ n)

theorem verified : Exact := EC5.Game.classification

/-- An attempted immediate return to the initial tower is banned by the
    pre-run history. Crossing to the third peg stays legal. -/
def after_open : State 2 := step (opening 2) (0,1)

theorem return_ban :
    ¬legal true after_open (0,0) ∧ legal true after_open (0,2) := by
  have h : Reach true after_open :=
    .play .initial ((exact_moves (Reach.initial (runs:=true) (n:=2)).coherent true (0,1)).mp (by decide +kernel))
  rw [←exact_moves h.coherent,←exact_moves h.coherent]
  decide +kernel

-- Both priority options survive in this test position. No reachability assumed.
def tied : State 3 := ⟨fun i => i,none,[],true⟩

theorem priority_ties :
    legal true tied (0,1) ∧ legal true tied (1,2) ∧ ¬legal true tied (0,2) := by
  have c : Coherent tied := by simp [Coherent,tied]
  rw [←exact_moves c,←exact_moves c,←exact_moves c]
  decide +kernel

end EC5.Contract

#print axioms EC5.Contract.rules
#print axioms EC5.Contract.transition
#print axioms EC5.Contract.neighbor_exposed
#print axioms EC5.Contract.physical
#print axioms EC5.Contract.return_ban
#print axioms EC5.Contract.priority_ties
#print axioms EC5.exact_moves
#print axioms EC5.Cert.five
#print axioms EC5.Cert.atReturn
#print axioms EC5.projection_reached
#print axioms EC5.physical_project
#print axioms EC5.large_guard
#print axioms EC5.draw_large
#print axioms EC5.Game.common
#print axioms EC5.Game.infinite_prefix
#print axioms EC5.Game.classification
#print axioms EC5.Contract.verified
