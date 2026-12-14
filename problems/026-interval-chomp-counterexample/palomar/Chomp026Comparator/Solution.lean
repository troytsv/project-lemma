module

public import Chomp026.LinkSix

@[expose] public section

/-- The prescribed opening wins for every odd a ≥ 39 at c = 6, refuting Conjecture 8.1. -/
theorem Chomp026Comparator.interval_chomp_counterexample :
    (∀ a : Nat, 39 ≤ a → a % 2 = 1 → JournalSix.opening a 6 (11 * a - 8)) ∧
    ¬ (∀ c : Nat, 0 < c → ∃ N : Nat, ∀ a : Nat, N ≤ a →
      (JournalSix.Wins a c .A (JournalSix.S a c) ↔ a % 2 = 1 ∧ c % 2 = 1)) :=
  JournalSix.verified
