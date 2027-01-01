import FinalCover

/-!
# Problem 050 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

Model definitions are in the imports above.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `Paper050.indexed_cover`. -/
def claim_indexed_cover : Prop :=
  ∀ {X J : Type} [DecidableEq X] (S : Finset X) (I : Finset J) (A : J → Finset X),
  S.card = 25 →
  (∀ i ∈ I, A i ∈ S.powersetCard 9) →
  (∀ T ∈ S.powersetCard 6, ∃ i ∈ I, T ⊆ A i) →
  2213 ≤ I.card

end RefereeStatement
