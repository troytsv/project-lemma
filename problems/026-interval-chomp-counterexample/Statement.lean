import LinkSix

/-!
# Problem 026 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

Model definitions are in the imports above.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `JournalSix.verified`. -/
def claim_journal : Prop :=
  (∀ a : Nat, 39 ≤ a → a % 2 = 1 → JournalSix.opening a 6 (11 * a - 8)) ∧ ¬ (∀ c : Nat, 0 < c → ∃ N
    : Nat, ∀ a : Nat, N ≤ a → (JournalSix.Wins a c .A (JournalSix.S a c) ↔ a % 2 = 1 ∧ c % 2 = 1))

/-- Proof: `JournalSix.strategy`. -/
def claim_play : Prop :=
  ∀ a : Nat, 39 ≤ a → a % 2 = 1 → let x := 11*a-8; JournalSix.S a 6 x ∧ x ≠ 0 ∧ JournalSix.Wins a 6
    .B (JournalSix.remaining a 6 (JournalSix.S a 6) x)

/-- Proof: `JournalSix.sameOpening`. -/
def claim_same_opening : Prop :=
  ∀ {a c : Nat}, c < a → ∀ x : Nat, JournalSix.opening a c x ↔ Six.wins a c x

/-- Proof: `JournalSix.sameWinner`. -/
def claim_same_winner : Prop :=
  ∀ {a c : Nat}, c < a → (JournalSix.Wins a c .A (JournalSix.S a c) ↔ ∃ x, Six.wins a c x)

/-- Proof: `JournalSix.sameConjecture`. -/
def claim_same_target : Prop :=
  JournalSix.conjecture81 ↔ Six.conjecture

/-- Proof: `Six.intervals`. -/
def claim_interval : Prop :=
  ∀ a : Nat, 11 ≤ a → ∀ n : Nat, Six.generated a 6 n ↔ n = 0 ∨ (a ≤ n ∧ n ≤ 2*a-6) ∨ 2*a ≤ n

/-- Proof: `Six.physical`. -/
def claim_deletions : Prop :=
  ∀ a i j q t : Nat, 11 ≤ a → i < a → j < a → (Six.cuts a 6 (q*a+i) (t*a+j) ↔ q + (if j=i then 0
    else if j<i then (if i-j≤5 then 3 else 2) else (if a+i≤j+5 then 2 else 1)) ≤ t)

/-- Proof: `Six.openingOK`. -/
def claim_opening_cycle : Prop :=
  Six.openingBlock Six.B10 0 15 1 = 171 ∧ Six.openingBlock Six.B10 15 2 171 = 171 ∧ Six.openingBlock
    Six.B10 17 24 171 = 1

/-- Proof: `Six.sweep`. -/
def claim_sweep : Prop :=
  ∀ {a k q p : Nat} {H : Nat → Nat}, 39 ≤ a → a%2=1 → Six.Good a k H → Six.eval (Six.dfa (Six.family
    k) a) k H a 2 = 1 → Six.Sweep k q p → q ≤ k+2 → (Six.eval (Six.dfa (Six.family k) a) k H a p = 1
    ↔ ¬ ∃ r i, 1 ≤ r ∧ r ≤ q ∧ i < a ∧ (r=1 → i+6≤a) ∧ r < H i ∧ Six.predicts a (min k r)
    (Six.clipped a r i H))

/-- Proof: `Six.all_attacks`. -/
def claim_rows : Prop :=
  ∀ k : Nat, 1 ≤ k → k ≤ 10 → Six.Sweep k (k+2) 1

/-- Proof: `Six.certified`. -/
def claim_classifier : Prop :=
  ∀ a : Nat, 39 ≤ a → a%2=1 → ∃ L : (Nat → Prop) → Prop, L (Six.move a 6 (11*a-8) (Six.initial a 6))
    ∧ ∀ s, Six.Reach a s → (L s ↔ ∀ x, s x → ¬L (Six.move a 6 x s))

/-- Proof: `Six.offset_six`. -/
def claim_opening : Prop :=
  ∀ a : Nat, 39 ≤ a → a % 2 = 1 → Six.wins a 6 (11 * a - 8)

/-- Proof: `Six.unbounded`. -/
def claim_arbitrary_cutoff : Prop :=
  ∀ N : Nat, ∃ a : Nat, N < a ∧ a % 2 = 1 ∧ Six.wins a 6 (11*a-8)

/-- Proof: `Six.counterexample`. -/
def claim_refutation : Prop :=
  ¬ (∀ c : Nat, 1 ≤ c → ∃ N : Nat, ∀ a : Nat, N < a → ((∃ x, Six.wins a c x) ↔ a % 2 = 1 ∧ c % 2 =
    1))

end RefereeStatement
