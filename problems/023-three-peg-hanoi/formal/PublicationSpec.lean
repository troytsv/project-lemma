import Readiness
import Tempo

namespace PublicationSpec
open EC5 EC5.Game

def bothSafe (n : Nat) : Prop :=
  (¬Contract.forces n true ∧ ¬Contract.forces n false) ∧
    ∃ (p q : Policy n) (f : Nat → Node n), Contract.protects true p ∧ Contract.protects false q ∧
      Contract.forever true p f ∧ Contract.forever false q f

def theoremOne : Prop :=
  ∀ n : Nat, 0 < n →
    (Contract.forces n true ↔ n = 1) ∧
    (Contract.forces n false ↔ 2 ≤ n ∧ n ≤ 4) ∧
    (bothSafe n ↔ 5 ≤ n)

def theoremTwo : Prop :=
  ∀ n : Nat, 5 ≤ n → bothSafe n ∧
    ∃ p : Policy n, ∀ x : Node n, HistorySpec.Prefix p x →
      x.history.length ≤ 6 ∧
      ((Contract.over x.state ∧ x.first = true) ∨
       (x.history.length < 6 ∧ ∃ a, HistorySpec.permitted p x a)) ∧
      ∀ a, HistorySpec.permitted p x a → a.1.val < 2

/-- A deadline covers every allowed first-player response. Every compatible prefix
    must end in the right victory or leave a move and time to play it. -/
def onTime {n : Nat} (p : Policy n) (d : Nat) : Prop :=
  ∀ x : Node n, HistorySpec.Prefix p x →
    x.history.length ≤ d ∧
      ((Contract.over x.state ∧ x.first = true) ∨
       (x.history.length < d ∧ ∃ a, HistorySpec.permitted p x a))

def switchTempo : Prop :=
  ∀ {n : Nat}, 2 ≤ n → ∀ d : Nat,
    (∃ p : Policy n, onTime p d) ↔ (if n = 2 then 4 else 6) ≤ d

def switchSingle : Prop :=
  (∃ a : Move 1, legal true (opening 1) a) ∧
  ∀ a : Move 1, legal true (opening 1) a →
    Contract.over (HistorySpec.next (beginAt 1) a).state

def deadlinePlay : Prop :=
  ∀ {n d : Nat} (p : Policy n), onTime p d →
    (∀ x : Node n, HistorySpec.Prefix p x →
      (Contract.over x.state → x.first = true) ∧
      (¬ Contract.over x.state → ∃ a, HistorySpec.permitted p x a) ∧
      (x.first = true → ∀ a, HistorySpec.permitted p x a ↔ legal true x.state a)) ∧
    ¬ ∃ f : Nat → Node n, f 0 = beginAt n ∧
      ∀ k, ∃ a, HistorySpec.permitted p (f k) a ∧ f (k+1) = HistorySpec.next (f k) a

def lemmaThree : Prop :=
  ∀ {n : Nat}, 0 < n → ∀ s : State n, Reach true s →
    ¬Contract.over s → ∃ a, legal true s a

def lemmaFourOpening : Prop :=
  Safe true true (opening 5) ∧ Safe true false (opening 5)

def lemmaFourReturns : Prop :=
  ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
    (∃ s : State 5, Reach true s ∧ view s = arrival a b c) ∧
    ∀ s : State 5, Reach true s → view s = arrival a b c →
      Safe true true s ∧ Safe true false s

def physicalLegality : Prop :=
  ∀ {n : Nat} (s : State n) (a : Move n), legal true s a ↔
    ¬Contract.over s ∧ Contract.option s a ∧ (Contract.adjacent s a ∨
    ¬∃ c, Contract.option s c ∧ Contract.adjacent s c)

def actualPriority : Prop :=
  ∀ {n : Nat} {s : State n} {a : Move n}, Contract.option s a →
    ∀ {i : Fin n}, i.val = a.1.val + 1 → s.pos i = a.2 →
    ∀ j, j < i → s.pos j ≠ s.pos i

def wholeHistory : Prop :=
  ∀ {n : Nat} (x : Node n) (a : Move n), Game.advance x a =
    ⟨⟨fun j => if j = a.1 then a.2 else x.state.pos j, some a.1,
       x.state.pos :: (if x.state.last = some a.1 then x.state.before else []),
       x.state.started || decide (a.1.val = 0)⟩,!x.first,a :: x.history⟩

def switchRetention : Prop :=
  ∀ {n : Nat} (s : State n) (a : Move n), s.last ≠ some a.1 →
    (step s a).before = [s.pos] ∧ ¬legal true (step s a) (a.1,s.pos a.1)

def switchDeletion : Prop :=
  ∀ {n : Nat} (s : State n) (a : Move n), (SwitchTest.switchStep s a).before =
    if s.last = none then [s.pos] else if s.last = some a.1 then s.pos :: s.before else []

def physicalAlteredPrefix : Prop :=
  ∀ {n : Nat} (p : Policy n) (x : Node n),
    HistorySpec.Prefix p x ↔ SwitchTest.Follows p x

def noPass : Prop :=
  ∀ {n : Nat} (b : Bool) (p : Policy n) (x : Node n), Contract.protects b p →
    Game.Prefix b p x → ¬Contract.over x.state →
    (x.first ≠ b → ∀ a, Contract.complies b p x a ↔ legal true x.state a) ∧
    (x.first = b → ∃ a, p x.history x.state = some a ∧ legal true x.state a ∧
     ∀ c, Contract.complies b p x c → c = a)

def commonPlay : Prop :=
  ∀ {n : Nat} {p q : Policy n}, Contract.protects true p → Contract.protects false q →
    ∃ f, Contract.forever true p f ∧ Contract.forever false q f

def sixNoInfinite : Prop :=
  ∀ {n : Nat}, 5 ≤ n → ∃ p : Policy n, (∀ x, HistorySpec.Prefix p x →
    x.history.length ≤ 6 ∧
    (¬Contract.over x.state → ∃ a, HistorySpec.permitted p x a) ∧
    (Contract.over x.state → x.first = true)) ∧
    ¬∃ f : Nat → Node n, f 0 = beginAt n ∧
       ∀ k, ∃ a, HistorySpec.permitted p (f k) a ∧ f (k+1) = HistorySpec.next (f k) a

def physicalActions : Prop :=
  ∀ {n : Nat} {s : State n}, Coherent s → ∀ runs (a : Move n),
     a ∈ actions runs (view s) ↔ legal runs s a

def projectAll : Prop :=
  ∀ {n : Nat} (hn : 5 < n) {s : State n}, Reach true s → aligned s.pos →
    ∀ a, legal true s a ↔ ∃ c ∈ actions true (project hn (view s)), a = up hn c

def freshReturn : Prop :=
  ∀ {n : Nat}, 5 < n → ∀ {s : State n} {a : Move n}, Reach true s → ¬aligned s.pos →
    legal true s a → aligned (step s a).pos →
    a.1.val = 4 ∧ s.last ≠ some a.1 ∧ s.pos a.1 ≠ a.2 ∧
    (step s a).before = [s.pos] ∧
    ∃ z : Peg, z ≠ s.pos a.1 ∧ z ≠ a.2 ∧
       ∀ i : Fin n, i.val < 4 → (step s a).pos i = z

def returnProjection : Prop :=
  ∀ {n : Nat} (hn : 5 < n) {s : State n} {a : Move n},
    Reach true s → ¬aligned s.pos → legal true s a → aligned (step s a).pos →
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ project hn (view (step s a)) = arrival x y z

def closure : Prop :=
  Closed Cert.table.region

def openingRefusal : Prop :=
  ¬legal true (step (opening 2) (0,1)) (0,0) ∧ legal true (step (opening 2) (0,1)) (0,2)

def switchDiagram : Prop :=
  legal true (opening 5) (0,1) ∧ legal true Audit.one (1,2) ∧
   SwitchTest.switchStep (opening 5) (0,1) = Audit.one ∧
   Audit.keep.before = [Audit.one.pos] ∧ Audit.omitHistory.before = [] ∧
   actions true (view Audit.keep) = [(0,2)] ∧
   actions true (view Audit.omitHistory) = [(0,2),(1,0)] ∧
   (0,1) ∈ actions true (view Audit.onto) ∧ (2,1) ∈ actions true (view Audit.onto) ∧
   Audit.back.before = [Audit.onto.pos] ∧ actions true (view Audit.back) = [(1,0)]

def threeCorrection : Prop :=
  Reach true Audit.beforeFive ∧ Reach true Audit.beforeEight ∧
   (∀ a, legal true Audit.beforeFive a ↔ a = (0,0) ∨ a = (2,2)) ∧
   (∀ a, legal true Audit.beforeEight a ↔ a = (0,2)) ∧
   Contract.over (step Audit.beforeEight (0,2)) ∧ ¬Contract.over (step Audit.beforeEight (0,1))

def smallBounds : Prop :=
  (∃ p : Policy 1, Contract.protects true p ∧ ∀ x, Game.Prefix true p x → x.history.length ≤ 1) ∧
   (∃ p : Policy 2, Contract.protects false p ∧ ∀ x, Game.Prefix false p x → x.history.length ≤ 4) ∧
   (∃ p : Policy 3, Contract.protects false p ∧ ∀ x, Game.Prefix false p x → x.history.length ≤ 10) ∧
   (∃ p : Policy 4, Contract.protects false p ∧ ∀ x, Game.Prefix false p x → x.history.length ≤ 20)

def mainBundle : Prop :=
  theoremOne ∧ switchRetention ∧ lemmaThree

end PublicationSpec
