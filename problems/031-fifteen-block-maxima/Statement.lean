import Spectrum78
import Minimum78
import TransferOne78
import ExactGrid78
import Below78
import Sharp78

/-!
# Problem 031 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

Model definitions are in the imports above.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `Stars15.Small.from_thirteen`. -/
def claim_thirteen_up : Prop :=
  ∀ k v : ℕ, 13 ≤ k →
    ((∃ B : Fin 15 → Finset (Fin v), (∀ i, (B i).card ≤ k) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) ↔
      v ≤ (if k = 26 then 86 else max (3*k + 9*(5*k/24)/5) (4*k - 3*(5*k/24 + 1))))

/-- Proof: `Stars15.Small.least_start`. -/
def claim_first_tail : Prop :=
  ∀ K : ℕ, (∀ k : ℕ, K ≤ k → ∀ v : ℕ,
    (∃ B : Fin 15 → Finset (Fin v), (∀ i, (B i).card ≤ k) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) ↔
      v ≤ max (3*k + 9*(5*k/24)/5) (4*k - 3*(5*k/24 + 1))) ↔ 27 ≤ K

/-- Proof: `Stars15.Small.complete`. -/
def claim_small_inputs : Prop :=
  ¬ (∃ B : Fin 15 → Finset (Fin 40), (∀ i, (B i).card ≤ 12) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) →
  ¬ (∃ B : Fin 15 → Finset (Fin 23), (∀ i, (B i).card ≤ 7) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) →
  ∀ k v : ℕ, (∃ B : Fin 15 → Finset (Fin v), (∀ i, (B i).card ≤ k) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) ↔
      v ≤ (if k < 2 then 1 else if k = 26 then 86 else max (3*k + 9*(5*k/24)/5) (4*k - 3*(5*k/24 +
    1)))

/-- Proof: `Stars15.Small.spectrum`. -/
def claim_without_small_inputs : Prop :=
  ∀ k v : ℕ, k ≠ 3 → k ≠ 6 → k ≠ 7 → k ≠ 12 →
    ((∃ B : Fin 15 → Finset (Fin v), (∀ i, (B i).card ≤ k) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) ↔
      v ≤ (if k < 2 then 1 else if k = 26 then 86 else max (3*k + 9*(5*k/24)/5) (4*k - 3*(5*k/24 +
    1))))

/-- Proof: `Stars15.Small.lower`. -/
def claim_attain_every_capacity : Prop :=
  ∀ k : ℕ,
    (∃ B : Fin 15 → Finset (Fin (if k < 2 then 1 else if k = 26 then 86 else max (3*k +
    9*(5*k/24)/5) (4*k - 3*(5*k/24 + 1)))), (∀ i, (B i).card ≤ k) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i)

/-- Proof: `Stars15.Small.integer_bound`. -/
def claim_dense_integer_bound : Prop :=
  ∀ {k v : ℕ}, 0 < k → 87*k ≤ 26*v →
    (∃ B : Fin 15 → Finset (Fin v), (∀ i, (B i).card ≤ k) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) → v ≤ max (3*k + 9*(5*k/24)/5) (4*k - 3*(5*k/24 + 1))

/-- Proof: `Stars15.Small.exclude57`. -/
def claim_exclude_57 : Prop :=
  ¬ (∃ B : Fin 15 → Finset (Fin 57), (∀ i, (B i).card ≤ 17) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i)

/-- Proof: `Stars15.Small.attain56`. -/
def claim_attain_56 : Prop :=
  (∃ B : Fin 15 → Finset (Fin 56), (∀ i, (B i).card ≤ 17) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i)

/-- Proof: `Stars15.Small.sixteen57`. -/
def claim_indexed_57 : Prop :=
  ∀ m : ℕ, (∃ B : Fin m → Finset (Fin 57), (∀ i, (B i).card = 17) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) ↔ 16 ≤ m

/-- Proof: `Stars15.Small.minimum57`. -/
def claim_distinct_57 : Prop :=
  IsLeast {n : ℕ | ∃ A : Finset (Finset (Fin 57)), A.card = n ∧
    (∀ S ∈ A, S.card = 17) ∧ ∀ x y, x ≠ y → ∃ S ∈ A, x ∈ S ∧ y ∈ S} 16

/-- Proof: `Stars15.Small.shifted57`. -/
def claim_transfer_57 : Prop :=
  ∃ B : Fin 15 → Finset (Fin 57),
    (∀ i, (B i).card = if i = 0 then 18 else if i = 2 then 16 else 17) ∧
    ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i

/-- Proof: `Stars15.Small.exclude87`. -/
def claim_exclude_87 : Prop :=
  ¬ (∃ B : Fin 15 → Finset (Fin 87), (∀ i, (B i).card ≤ 26) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i)

/-- Proof: `Stars15.Small.attain86`. -/
def claim_attain_86 : Prop :=
  (∃ B : Fin 15 → Finset (Fin 86), (∀ i, (B i).card ≤ 26) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i)

/-- Proof: `Stars15.Small.sixteen87`. -/
def claim_indexed_87 : Prop :=
  ∀ m : ℕ, (∃ B : Fin m → Finset (Fin 87), (∀ i, (B i).card = 26) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) ↔ 16 ≤ m

/-- Proof: `Stars15.Small.minimum87`. -/
def claim_distinct_87 : Prop :=
  IsLeast {n : ℕ | ∃ A : Finset (Finset (Fin 87)), A.card = n ∧
    (∀ S ∈ A, S.card = 26) ∧ ∀ x y, x ≠ y → ∃ S ∈ A, x ∈ S ∧ y ∈ S} 16

/-- Proof: `Stars15.Small.shifted87`. -/
def claim_transfer_87 : Prop :=
  ∃ B : Fin 15 → Finset (Fin 87),
    (∀ i, (B i).card = if i = 12 then 27 else if i = 14 then 25 else 26) ∧
    ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i

/-- Proof: `Stars15.Small.shape`. -/
def claim_grid_completion : Prop :=
  ∀ (s : Finset (Finset (Fin 15))) (w : Finset (Fin 15) → ℝ) (k : ℝ), 0 < k →
    (∀ p ∈ s, 0 ≤ w p) →
    (∀ p ∈ s, 0 < w p → ∀ q ∈ s, 0 < w q → (p ∩ q).Nonempty) →
    (∀ i : Fin 15, (∑ p ∈ s.filter (fun p => i ∈ p), w p) ≤ k) →
    87*k ≤ 26*(∑ p ∈ s, w p) →
    ∃ F G : Finset (Finset (Fin 15)), F ⊆ s ∧ (∀ p ∈ F, 0 < w p) ∧ F.card = 8 ∧
      G = insert ((Finset.univ : Finset (Fin 15)).filter fun i => (F.filter fun p => i ∈ p).card =
    2) F ∧
      G.card = 9 ∧ (∀ p ∈ G, p.card = 4) ∧
      (∀ p ∈ G, ∀ q ∈ G, p ≠ q → (p ∩ q).card = 1) ∧
      ((Finset.univ : Finset (Fin 15)).filter fun i => 0 < (G.filter fun p => i ∈ p).card).card = 12
    ∧
      (∀ i ∈ ((Finset.univ : Finset (Fin 15)).filter fun i => 0 < (G.filter fun p => i ∈ p).card),
    (G.filter (fun p => i ∈ p)).card = 3) ∧
      ∀ p : Finset (Fin 15), p.card = 4 → (∀ q ∈ s, 0 < w q → (p ∩ q).Nonempty) → p ∈ G

/-- Proof: `Stars15.Small.exact_grid`. -/
def claim_full_compatibility : Prop :=
  ∀ (s : Finset (Finset (Fin 15))) (w : Finset (Fin 15) → ℝ) (k : ℝ), 0 < k →
    (∀ p ∈ s, 0 < w p) →
    (∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty) →
    (∀ i : Fin 15, (∑ p ∈ s.filter (fun p => i ∈ p), w p) ≤ k) →
    77*k ≤ 23*(∑ p ∈ s, w p) →
    ∃ G : Finset (Finset (Fin 15)), G.card = 9 ∧
      (∀ p ∈ G, ∀ q ∈ G, p ≠ q → (p ∩ q).card = 1) ∧
      ((Finset.univ : Finset (Fin 15)).filter fun i => 0 < (G.filter fun p => i ∈ p).card).card = 12
    ∧
      (∀ i ∈ ((Finset.univ : Finset (Fin 15)).filter fun i => 0 < (G.filter fun p => i ∈ p).card),
    (G.filter (fun p => i ∈ p)).card = 3) ∧
      ∀ p : Finset (Fin 15), p ∈ G ↔ p.card = 4 ∧ ∀ q ∈ s, (p ∩ q).Nonempty

/-- Proof: `Stars15.Small.nine_forced`. -/
def claim_full_occurrence : Prop :=
  ∀ (s : Finset (Finset (Fin 15))) (w : Finset (Fin 15) → ℝ) (k : ℝ), 0 < k →
    (∀ p ∈ s, 0 < w p) →
    (∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty) →
    (∀ i : Fin 15, (∑ p ∈ s.filter (fun p => i ∈ p), w p) ≤ k) →
    77*k < 23*(∑ p ∈ s, w p) →
    (s.filter (fun p => p.card = 4)).card = 9 ∧
      (∀ p ∈ (s.filter (fun p => p.card = 4)), ∀ q ∈ (s.filter (fun p => p.card = 4)), p ≠ q → (p ∩
    q).card = 1) ∧
      ((Finset.univ : Finset (Fin 15)).filter fun i => 0 < ((s.filter (fun p => p.card = 4)).filter
    fun p => i ∈ p).card).card = 12 ∧
      (∀ i ∈ ((Finset.univ : Finset (Fin 15)).filter fun i => 0 < ((s.filter (fun p => p.card =
    4)).filter fun p => i ∈ p).card), ((s.filter (fun p => p.card = 4)).filter (fun p => i ∈
    p)).card = 3) ∧
      ∀ p : Finset (Fin 15), p.card = 4 → (∀ q ∈ s, (p ∩ q).Nonempty) → p ∈ (s.filter (fun p =>
    p.card = 4))

/-- Proof: `Stars15.Small.cap_eight`. -/
def claim_eight_bound : Prop :=
  ∀ (s : Finset (Finset (Fin 15))) (w : Finset (Fin 15) → ℝ) (k : ℝ), 0 < k →
    (∀ p ∈ s, 0 ≤ w p) →
    (∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty) →
    (∀ i : Fin 15, (∑ p ∈ s.filter (fun p => i ∈ p), w p) ≤ k) →
    (s.filter (fun p => p.card = 4)).card ≤ 8 → 23*(∑ p ∈ s, w p) ≤ 77*k

/-- Proof: `Stars15.Small.at_eight`. -/
def claim_eight_equality : Prop :=
  ∀ (s : Finset (Finset (Fin 15))) (w : Finset (Fin 15) → ℝ) (k : ℝ), 0 < k →
    (∀ p ∈ s, 0 < w p) →
    (∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty) →
    (∀ i : Fin 15, (∑ p ∈ s.filter (fun p => i ∈ p), w p) ≤ k) →
    77*k ≤ 23*(∑ p ∈ s, w p) → (s.filter (fun p => p.card = 4)).card = 8 →
    23*(∑ p ∈ s, w p) = 77*k ∧
      ∀ p ∈ (s.filter (fun p => p.card = 4)), 23*w p = 5*k ∧ ∀ q ∈ s, q ≠ p → (p ∩ q).card = 1

/-- Proof: `Stars15.Small.degree_bound`. -/
def claim_nine_degree : Prop :=
  ∀ (s F : Finset (Finset (Fin 15))) (w : Finset (Fin 15) → ℝ) (k : ℝ),
    (∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty) → (∀ p ∈ s, 0 ≤ w p) →
    (∀ i : Fin 15, (∑ p ∈ s.filter (fun p => i ∈ p), w p) ≤ k) →
    0 < k → 10*k < 3*(∑ p ∈ s, w p) → F ⊆ s →
    F.card = 9 → (∀ p ∈ F, p.card = 4) →
    (∀ p ∈ F, ∀ q ∈ F, p ≠ q → (p ∩ q).card = 1) →
    ∀ x : Fin 15, (F.filter fun p => x ∈ p).card ≤ 3

/-- Proof: `Stars15.Small.border_witness`. -/
def claim_degree_boundary : Prop :=
  ∃ (r : Fin 14 → Finset (Fin 15)) (w : Fin 14 → ℕ),
    (∀ j, 0 < w j) ∧ (∀ j l, 0 < (r j ∩ r l).card) ∧ (∑ j, w j) = 30 ∧
    (∀ i : Fin 15, (∑ j ∈ Finset.univ.filter (fun j => i ∈ r j), w j) = 9) ∧
    (∀ j, (r j).card = if j.val < 9 then 4 else 5) ∧
    (∀ j l, j.val < 9 → l.val < 9 → j ≠ l → (r j ∩ r l).card = 1) ∧
    (Finset.univ.filter (fun j : Fin 14 => j.val < 9 ∧ (0 : Fin 15) ∈ r j)).card = 4

/-- Proof: `Stars15.Small.example77`. -/
def claim_eight_example : Prop :=
  ∃ (s : Finset (Finset (Fin 15))) (n : Finset (Fin 15) → ℕ) (U : Finset (Fin 15)),
    s.card = 15 ∧ (∀ p ∈ s, 0 < n p) ∧
    (∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty) ∧
    (∑ p ∈ s, n p) = 77 ∧ (∀ i : Fin 15, (∑ p ∈ s.filter (fun p => i ∈ p), n p) = 23) ∧
    (s.filter (fun p => p.card = 4)).card = 8 ∧ U.card = 6 ∧ U ∉ s ∧
    (∀ p ∈ s, (U ∩ p).Nonempty) ∧
    (∀ i ∈ U, ((s.filter (fun p => p.card = 4)).filter fun p => i ∈ p).card ≠ 2)

/-- Proof: `Stars15.Small.below77`. -/
def claim_missing_completion : Prop :=
  ∀ t : ℕ, 61 ≤ t →
    ∃ (s : Finset (Finset (Fin 15))) (n : Finset (Fin 15) → ℕ),
      (∀ p ∈ s, 0 < n p) ∧ (∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty) ∧
      (∑ p ∈ s, n p) = 77*t+1 ∧
      (∀ i : Fin 15, (∑ p ∈ s.filter (fun p => i ∈ p), n p) ≤ 23*t+1) ∧
      (s.filter (fun p => p.card = 4)).card = 8 ∧
      ∀ p : Finset (Fin 15), p.card = 4 → (∀ q ∈ s, (p ∩ q).Nonempty) → p ∈ s

end RefereeStatement
