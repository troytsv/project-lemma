import SwitchPolicy

/- Literal independent statement of the switch-only experiment.
   Disk numbers and pegs start at zero in Lean. -/
namespace EC5.HistorySpec
open Game
variable {n : Nat}

def permitted (p : Policy n) (x : Node n) (a : Move n) : Prop :=
  (¬Contract.over x.state ∧ Contract.option x.state a ∧
    (Contract.adjacent x.state a ∨
      ¬∃ b, Contract.option x.state b ∧ Contract.adjacent x.state b)) ∧
  (x.first = false → p x.history x.state = some a)

def next (x : Node n) (a : Move n) : Node n :=
  let s := x.state
  ⟨⟨fun i => if i = a.1 then a.2 else s.pos i, some a.1,
    if s.last = none then [s.pos] else if s.last = some a.1 then s.pos :: s.before else [],
    s.started || decide (a.1.val = 0)⟩, !x.first, a :: x.history⟩

inductive Prefix (p : Policy n) : Node n → Prop
  | first : Prefix p ⟨⟨fun _ => 0, none, [],false⟩,true,[]⟩
  | add {x a} : Prefix p x → permitted p x a → Prefix p (next x a)

theorem transfer (x : Node n) (a : Move n) :
    next x a = SwitchTest.play x a := by
  by_cases h : x.state.last = none
  · simp [next,SwitchTest.play,SwitchTest.switchStep,step,h]
    rfl
  · by_cases e : x.state.last = some a.1
    · simp [next,SwitchTest.play,SwitchTest.switchStep,step,e]
      rfl
    · simp [next,SwitchTest.play,SwitchTest.switchStep,step,h,e]
      rfl

theorem allowed (p : Policy n) (x : Node n) (a : Move n) :
    permitted p x a ↔ Game.permits false p x a := by
  rw [Game.permits,Contract.rules]
  rfl

theorem history (p : Policy n) (x : Node n) :
    Prefix p x ↔ SwitchTest.Follows p x := by
  constructor
  · intro z
    induction z with
    | first => exact .start
    | add _ a ih => rw [transfer]; exact .more ih ((allowed _ _ _).mp a)
  · intro z
    induction z with
    | start => exact .first
    | more _ a ih => rw [←transfer]; exact .add ih ((allowed _ _ _).mpr a)

def Contrast : Prop :=
  ∀ n : Nat, 5 ≤ n →
    ((¬Contract.forces n true ∧ ¬Contract.forces n false) ∧
      ∃ (p q : Policy n) (f : Nat → Node n), Contract.protects true p ∧
        Contract.protects false q ∧ Contract.forever true p f ∧ Contract.forever false q f) ∧
    ∃ r : Policy n, ∀ x : Node n, Prefix r x →
      x.history.length ≤ 6 ∧
      ((Contract.over x.state ∧ x.first = true) ∨
        (x.history.length < 6 ∧ ∃ a, permitted r x a)) ∧
      (∀ a, permitted r x a → a.1.val < 2)

theorem verified : Contrast := by
  intro n hn
  obtain ⟨draw,p,u⟩ := SwitchTest.all_sizes n hn
  refine ⟨draw,p,?_⟩
  intro x h
  obtain ⟨le,ok,m⟩ := u x ((history p x).mp h)
  refine ⟨le,?_,fun a k => (m a ((allowed _ _ _).mp k)).1⟩
  rcases ok with win|⟨lt,a,l⟩
  · exact Or.inl win
  · exact Or.inr ⟨lt,a,(allowed _ _ _).mpr l⟩

theorem both : Contract.Exact ∧ Contrast := ⟨Contract.verified, verified⟩

end EC5.HistorySpec
#print axioms EC5.HistorySpec.history
#print axioms EC5.HistorySpec.Contrast
#print axioms EC5.HistorySpec.verified
#print axioms EC5.HistorySpec.both
