import CFanFlag
import CFanWalk
namespace Current.Fan
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}

structure Legal (a p : Nat) (P : Pos) : Prop where
  low : 4≤p
  wide : 4*p+14≤a
  inside : ∀ x, P x → ground a p x
  closed : ∀ x y, ground a p x → P y → D a (p+4) x y → P x
  gap : ∀ j, j<p → P (2*a-(p+3)+j) → ∃ k, k<p ∧ ¬P k

theorem Legal.cut (h : Legal a p P) (x : Nat) :
    Legal a p (Interval.cut a (p+4) P x) := by
  refine ⟨h.low,h.wide,fun _ z=>h.inside _ z.1,?_,?_⟩
  · intro i j g y d
    refine ⟨h.closed _ _ g y.1 d,fun f=>y.2 ?_⟩
    unfold D at *; omega
  intro i r z
  obtain ⟨v,b,c⟩ := h.gap i r z.1
  exact ⟨v,b,fun u=>c u.1⟩

open Classical in
def present (P : Pos) (x : Nat) := decide (P x)
@[simp] theorem present_iff : present P x = true ↔ P x := by simp [present]
@[simp] theorem absent_iff : present P x = false ↔ ¬P x := by simp [present]

def entry (a p i : Nat) (P : Pos) : Round :=
  ⟨present P i,present P (a+i),present P (2*a+i),present P (p+4+i),present P (2*a-(p+3)+i)⟩
def init9 (a p : Nat) (P : Pos) : FState :=
  newState (present P (a-3)) (present P (2*a-3)) (present P (p+1))
    (present P (a-3+1)) (present P (2*a-3+1)) (present P (p+1+1))
    (present P (a-3+2)) (present P (2*a-3+2)) (present P (p+1+2))
def phase (a p : Nat) (P : Pos) : Nat → FState
  | 0 => init9 a p P
  | i+1 => (phase a p P i).next (entry a p i P) (decide (i%2=1))

def witness (a t : Nat) (P : Pos) :=
  (t+pop P (a-3) (a-1))%2=1 ∧
  pop P a (a+t)%2=0 ∧ pop P 0 t%2=bit P (a-1)

structure Reads (a p i : Nat) (P : Pos) (s : FState) : Prop where
  seen : s.seenE=true → ∃ j, j<i+3 ∧ P (2*a-3+j)
  miss : s.gapR=true → ∃ j, j<i+3 ∧ ¬P (p+1+j)
  someF : s.seenF=true → ∃ j, j<i ∧ P (2*a-(p+3)+j)
  gone : s.gapX=true ↔ ∃ j, j<i ∧ ¬P j
  lost : s.gapW=true → ∃ j, j<i+3 ∧ ¬P (a-3+j)
  par : s.parity=true ↔ pop P (a-3) (a-1)%2=1
  hi : s.high=true ↔ pop P 0 i%2≠bit P (a-1)
  bot : s.low=true ↔ pop P a (a+i)%2=1
  earlier : s.hit=true ↔ ∃ t, 1≤t ∧ t≤i ∧ witness a t P

end
end Current.Fan
