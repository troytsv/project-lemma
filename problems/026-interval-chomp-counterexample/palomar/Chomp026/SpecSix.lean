module

@[expose] public section

/- García-Marco and Knauer, Chomp on numerical semigroups (2018),
   doi:10.5802/alco.16, pp. 371–372 and Conjecture 8.1, p. 393. -/
namespace JournalSix

/-- Generate the additive monoid by appending one interval generator at a time.
The empty sum supplies the poison. -/
inductive S (a c : Nat) : Nat → Prop where
  | empty : S a c 0
  | append {n g} : S a c n → a ≤ g → g + c ≤ 2 * a → S a c (n + g)

/-- The order is computed in the original semigroup even after deletions.
Writing y = x + d avoids truncating a negative difference to zero. -/
def remaining (a c : Nat) (P : Nat → Prop) (x y : Nat) : Prop :=
  P y ∧ ¬ ∃ d, S a c d ∧ y = x + d

inductive Turn where
  | A | B

/-- A winning strategy tree for A, indexed by whose turn it is. A must
pick a surviving nonzero element. Every B choice is accounted for, with
zero losing immediately. Requiring poison present prevents a vacuous B
node on an empty board. Inductivity excludes infinite branches. -/
inductive Wins (a c : Nat) : Turn → (Nat → Prop) → Prop where
  | choose {P : Nat → Prop} (x : Nat) : P x → x ≠ 0 →
      Wins a c .B (remaining a c P x) → Wins a c .A P
  | answer {P : Nat → Prop} : P 0 →
      (∀ x, P x → x ≠ 0 → Wins a c .A (remaining a c P x)) → Wins a c .B P

def opening (a c x : Nat) : Prop :=
  S a c x ∧ x ≠ 0 ∧ Wins a c .B (remaining a c (S a c) x)

def conjecture81 : Prop :=
  ∀ c : Nat, 0 < c → ∃ bound : Nat, ∀ a : Nat, bound ≤ a →
    (Wins a c .A (S a c) ↔ a % 2 = 1 ∧ c % 2 = 1)

def claim : Prop :=
  (∀ a : Nat, 39 ≤ a → a % 2 = 1 → opening a 6 (11 * a - 8)) ∧ ¬ conjecture81

end JournalSix
