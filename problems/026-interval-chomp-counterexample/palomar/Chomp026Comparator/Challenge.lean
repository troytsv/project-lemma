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

/-- The player to move. A is the first player, B the second. -/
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

/-- A can legally choose the positive opening x and win against every subsequent reply by B. -/
def opening (a c x : Nat) : Prop :=
  S a c x ∧ x ≠ 0 ∧ Wins a c .B (remaining a c (S a c) x)

/-- For each positive offset c there is a threshold on a at or above which A wins
exactly when both a and c are odd (García-Marco and Knauer, Conjecture 8.1). -/
def conjecture81 : Prop :=
  ∀ c : Nat, 0 < c → ∃ bound : Nat, ∀ a : Nat, bound ≤ a →
    (Wins a c .A (S a c) ↔ a % 2 = 1 ∧ c % 2 = 1)

/-- For offset six and every odd a at least 39, A wins by choosing 11a − 8.
Consequently the proposed eventual parity rule is false. -/
def claim : Prop :=
  (∀ a : Nat, 39 ≤ a → a % 2 = 1 → opening a 6 (11 * a - 8)) ∧ ¬ conjecture81

end JournalSix

/-- The prescribed opening wins for every odd a ≥ 39 at c = 6, refuting Conjecture 8.1. -/
theorem Chomp026Comparator.interval_chomp_counterexample :
    (∀ a : Nat, 39 ≤ a → a % 2 = 1 → JournalSix.opening a 6 (11 * a - 8)) ∧
    ¬ (∀ c : Nat, 0 < c → ∃ N : Nat, ∀ a : Nat, N ≤ a →
      (JournalSix.Wins a c .A (JournalSix.S a c) ↔ a % 2 = 1 ∧ c % 2 = 1)) :=
  by sorry
