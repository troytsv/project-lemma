import Physical
import CharacterDefs

/-!
# Problem 016 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

See `formal/Physical.lean` for `petersen`, `Admissible` and
`HasGapLabeling`, and `formal/CharacterDefs.lean` for `Outer` and `Inner`.
Vertices have a cyclic index and a rim flag. For example, the two
rims in P(10,2) step by 1 and 2, and spokes join equal indices.
Admissibility compares neighbor-label gaps along every edge.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `PetersenGap.Classification.gapNumber`. -/
def claim_complete_classification : Prop :=
  ∀ {n k : ℕ}, 0 < k → 2*k < n → IsLeast {q : ℕ | PetersenGap.HasGapLabeling (PetersenGap.petersen n
    k) q} (if (n,k) = (3,1) ∨ (n,k) = (6,2) then 4 else if Even n ∧ Odd k then 2 else 3)

/-- Proof: `PetersenGap.Classification.nonbipartite`. -/
def claim_full_nonbipartite_branch : Prop :=
  ∀ {n k : ℕ}, 0 < k → 2*k < n → (Odd n ∨ Even k) → (n,k) ≠ (3,1) → (n,k) ≠ (6,2) → IsLeast {q : ℕ |
    PetersenGap.HasGapLabeling (PetersenGap.petersen n k) q} 3

/-- Proof: `PetersenGap.bipartite_exact`. -/
def claim_bipartite_branch : Prop :=
  ∀ {n k : ℕ}, 0 < k → 2*k < n → Even n → Odd k → IsLeast {q : ℕ | PetersenGap.HasGapLabeling
    (PetersenGap.petersen n k) q} 2

/-- Proof: `PetersenGap.exception_three_one_exact`. -/
def claim_exception_3_1 : Prop :=
  IsLeast {q : ℕ | PetersenGap.HasGapLabeling (PetersenGap.petersen 3 1) q} 4

/-- Proof: `PetersenGap.exception_six_two_exact`. -/
def claim_exception_6_2 : Prop :=
  IsLeast {q : ℕ | PetersenGap.HasGapLabeling (PetersenGap.petersen 6 2) q} 4

/-- Proof: `PetersenGap.Character.outer_transfer`. -/
def claim_outer_transfer : Prop :=
  ∀ {n k : ℕ}, 0 < k → 2*k < n → ∀ c : ℕ → Fin 3, (∀ i, c (i%n) = c i) → (∀ i, c i ≠ c (i+1)) → (∀
    i, c i ≠ c (i+k)) → (∀ i, c i ≠ c (i+3*k)) → ∃ l : PetersenGap.Vertex n → Fin 3,
    PetersenGap.Admissible (PetersenGap.petersen n k) (fun v => (l v).val) ∧ ∀ z : ZMod n, l
    (z,false) = 0

/-- Proof: `PetersenGap.Character.inner_transfer`. -/
def claim_inner_transfer : Prop :=
  ∀ {n k : ℕ}, 0 < k → 2*k < n → ∀ c : ℕ → Fin 3, (∀ i, c (i%n) = c i) → (∀ i, c i ≠ c (i+1)) → (∀
    i, c i ≠ c (i+k)) → (∀ i, c i ≠ c (i+3)) → ∃ l : PetersenGap.Vertex n → Fin 3,
    PetersenGap.Admissible (PetersenGap.petersen n k) (fun v => (l v).val) ∧ ∀ z : ZMod n, l
    (z,true) = 0

/-- Proof: `PetersenGap.Character.large_order`. -/
def claim_large_order_character : Prop :=
  ∀ {n k : ℕ}, 90 ≤ n → 12 ≤ k → 2*k < n → n ≠ 2*k+1 → PetersenGap.Character.Outer n k ∨
    PetersenGap.Character.Inner n k

/-- Proof: `PetersenGap.Certificates.step_two`. -/
def claim_all_step_two : Prop :=
  ∀ n : ℕ, 4 < n → n ≠ 6 → PetersenGap.HasGapLabeling (PetersenGap.petersen n 2) 3

/-- Proof: `PetersenGap.Character.diagonal_transfer`. -/
def claim_diagonal_transfer : Prop :=
  ∀ {k : ℕ}, 0 < k → PetersenGap.HasGapLabeling (PetersenGap.petersen (2*k+1) 2) 3 →
    PetersenGap.HasGapLabeling (PetersenGap.petersen (2*k+1) k) 3

/-- Proof: `PetersenGap.Certificates.finite_upper`. -/
def claim_finite_coverage : Prop :=
  ∀ {n k : ℕ}, n < 90 → 0 < k → 2*k < n → k ≠ 2 → n ≠ 2*k+1 → (Odd n ∨ Even k) →
    PetersenGap.HasGapLabeling (PetersenGap.petersen n k) 3

end RefereeStatement
