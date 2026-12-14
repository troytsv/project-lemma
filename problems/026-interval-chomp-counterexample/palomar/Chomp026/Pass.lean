module

public import Chomp026.Local

@[expose] public section

namespace Six.Verify

def node (k q : Nat) (A T : Matrix) (R : Nat → Space) (J : Nat → Hop) (j : Nat) : Prop :=
  gate k q j (A j) (T j) (R (norm j)) (R (norm (j+1))) (J j) = true

structure Pass (k q : Nat) (A T : Matrix) (d p : Nat)
    (R : Nat → Space) (J : Nat → Hop) : Prop where
  root : validM 0 (R 0) 0 d p (fun _ => 1) = true
  ok : ∀ j, j < 41 → node k q A T R J j

def Done (k q : Nat) (A T : Matrix) (d p : Nat) : Prop :=
  ∃ R J, Pass k q A T d p R J

theorem upto {n : Nat} {P : Nat → Prop} (start : ∀ j, j < n → P j) (endPt : P n) :
    ∀ j, j < n+1 → P j := by
  intro j hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|h
  · exact start j h
  · exact h.symm ▸ endPt

theorem base {P : Nat → Prop} : ∀ j, j < 0 → P j := fun j h => False.elim (Nat.not_lt_zero j h)

end Six.Verify
