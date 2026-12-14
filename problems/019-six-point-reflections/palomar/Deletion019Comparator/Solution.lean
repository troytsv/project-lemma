module

public import Deletion019.ExactContract

/-!
# Sharp uniform deletion for six progression-free points

Take all ordered pairs in a set A, including equal pairs, and count
the distinct values 2a − b. Deletion means erasing an actual point
from A before forming the new set of values. The optimality claims
are uniform over the primes. No integer optimality is asserted.
-/

@[expose] public section

/-- The 27 to 21 deletion guarantee for six progression-free integers. -/
theorem Deletion019Comparator.integer_deletion :
  ∀ A : Finset (ℤ), A.card = 6 → (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = b) →
    ((Finset.product A A).image (fun q : ℤ × ℤ => 2 * q.1 - q.2)).card ≤ 27 →
    ∃ z ∈ A, ((Finset.product (A.erase z) (A.erase z)).image (fun q : ℤ × ℤ => 2 * q.1 - q.2)).card ≤ 21 :=
  SharpDeletion.integer_deletion

/-- The same guarantee over every prime field. -/
theorem Deletion019Comparator.prime_deletion :
  ∀ p : ℕ, ∀ [_hp : Fact p.Prime], ∀ A : Finset (ZMod p), A.card = 6 → (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = b) →
    ((Finset.product A A).image (fun q : ZMod p × ZMod p => 2 * q.1 - q.2)).card ≤ 27 →
    ∃ z ∈ A, ((Finset.product (A.erase z) (A.erase z)).image (fun q : ZMod p × ZMod p => 2 * q.1 - q.2)).card ≤ 21 :=
  SharpDeletion.prime_deletion

/-- With output cap 21 the largest uniform prime-field input cap is 27. -/
theorem Deletion019Comparator.sharp_input :
  ∀ m : ℕ, (∀ p : ℕ, ∀ [_hp : Fact p.Prime], ∀ A : Finset (ZMod p), A.card = 6 → (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = b) →
    ((Finset.product A A).image (fun q : ZMod p × ZMod p => 2 * q.1 - q.2)).card ≤ m →
    ∃ z ∈ A, ((Finset.product (A.erase z) (A.erase z)).image (fun q : ZMod p × ZMod p => 2 * q.1 - q.2)).card ≤ 21) ↔ m ≤ 27 :=
  SharpDeletion.sharp_input

/-- With input cap 27 the smallest uniform prime-field output cap is 21. -/
theorem Deletion019Comparator.sharp_output :
  ∀ n : ℕ, (∀ p : ℕ, ∀ [_hp : Fact p.Prime], ∀ A : Finset (ZMod p), A.card = 6 → (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = b) →
    ((Finset.product A A).image (fun q : ZMod p × ZMod p => 2 * q.1 - q.2)).card ≤ 27 →
    ∃ z ∈ A, ((Finset.product (A.erase z) (A.erase z)).image (fun q : ZMod p × ZMod p => 2 * q.1 - q.2)).card ≤ n) ↔ 21 ≤ n :=
  SharpDeletion.sharp_output

/-- Neither one-step improvement works uniformly over prime fields. -/
theorem Deletion019Comparator.sharp_limits :
  ¬ (∀ p : ℕ, ∀ [_hp : Fact p.Prime], ∀ A : Finset (ZMod p), A.card = 6 → (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = b) →
    ((Finset.product A A).image (fun q : ZMod p × ZMod p => 2 * q.1 - q.2)).card ≤ 28 →
    ∃ z ∈ A, ((Finset.product (A.erase z) (A.erase z)).image (fun q : ZMod p × ZMod p => 2 * q.1 - q.2)).card ≤ 21) ∧ ¬ (∀ p : ℕ, ∀ [_hp : Fact p.Prime], ∀ A : Finset (ZMod p), A.card = 6 → (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = b) →
    ((Finset.product A A).image (fun q : ZMod p × ZMod p => 2 * q.1 - q.2)).card ≤ 27 →
    ∃ z ∈ A, ((Finset.product (A.erase z) (A.erase z)).image (fun q : ZMod p × ZMod p => 2 * q.1 - q.2)).card ≤ 20) :=
  CheckedDeletion.sharp_limits

/-- Two explicit witnesses with the scores after every deletion, modulo 37 and 43. -/
theorem Deletion019Comparator.endpoints :
  (let B : Finset (ZMod 37) := {14, 17, 26, 19, 25, 0}
   B.card = 6 ∧ (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a + c = 2 * b → a = b) ∧ ((Finset.product B B).image (fun q : ZMod 37 × ZMod 37 => 2 * q.1 - q.2)).card = 27 ∧
   (∀ z ∈ B, 21 ≤ ((Finset.product (B.erase z) (B.erase z)).image (fun q : ZMod 37 × ZMod 37 => 2 * q.1 - q.2)).card) ∧
   ([14, 17, 26, 19, 25, 0] : List (ZMod 37)).map (fun z => ((Finset.product (B.erase z) (B.erase z)).image (fun q : ZMod 37 × ZMod 37 => 2 * q.1 - q.2)).card) = [21,21,22,23,21,22]) ∧
  (let B : Finset (ZMod 43) := {0, 3, 12, 5, 11, 25}
   B.card = 6 ∧ (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a + c = 2 * b → a = b) ∧ ((Finset.product B B).image (fun q : ZMod 43 × ZMod 43 => 2 * q.1 - q.2)).card = 28 ∧
   ∀ z ∈ B, ((Finset.product (B.erase z) (B.erase z)).image (fun q : ZMod 43 × ZMod 43 => 2 * q.1 - q.2)).card = 22) :=
  CheckedDeletion.endpoints
