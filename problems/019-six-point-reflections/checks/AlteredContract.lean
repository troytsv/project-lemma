import ExactContract
open CheckedDeletion

-- Deliberate type changes. The diagnostic harness requires four errors.
example : uniform 28 21 := SharpDeletion.prime_deletion
example : uniform 27 20 := SharpDeletion.prime_deletion
example : target ℤ 28 21 := SharpDeletion.integer_deletion
example : ∀ p : ℕ, ∀ [Fact p.Prime], ∀ S : Finset (ZMod p), S.card = 6 →
    score S ≤ 27 → ∃ z ∈ S, score (S.erase z) ≤ 21 := SharpDeletion.prime_deletion
