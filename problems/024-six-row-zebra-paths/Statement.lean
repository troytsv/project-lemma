import Count

/-!
# Problem 024 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

Model definitions are in the imports above.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `ReadSix.sizes`. -/
def claim_possible_visits : Prop :=
  ∀ n m : ℕ,
    ((∃ f : Fin m → Fin 6 × Fin n,
      Function.Injective f ∧
        ∀ a b : Fin m, a.val + 1 = b.val →
          ((f a).1.val - ((f b).1.val : ℤ)) ^ 2 + ((f a).2.val - ((f b).2.val : ℤ)) ^ 2 = 13) ↔ m ≤
    (if n < 14 then
        (#[0, 1, 1, 2, 5, 26, 31, 36, 41, 48, 56, 62, 68, 74] : Array ℕ)[n]?.getD 0
      else (if n % 4 = 2 then 6 * n - 4 else 6 * n - 3))) ∧
    ((∃ f : Fin m → Fin n × Fin 6,
      Function.Injective f ∧
        ∀ a b : Fin m, a.val + 1 = b.val →
          ((f a).1.val - ((f b).1.val : ℤ)) ^ 2 + ((f a).2.val - ((f b).2.val : ℤ)) ^ 2 = 13) ↔ m ≤
    (if n < 14 then
        (#[0, 1, 1, 2, 5, 26, 31, 36, 41, 48, 56, 62, 68, 74] : Array ℕ)[n]?.getD 0
      else (if n % 4 = 2 then 6 * n - 4 else 6 * n - 3)))

/-- Proof: `SixRow.onset`. -/
def claim_least_threshold : Prop :=
  IsLeast {k : ℕ | ∀ n ≥ k, ∀ m : ℕ,
    (∃ f : Fin m → Fin 6 × Fin n,
      Function.Injective f ∧
        ∀ a b : Fin m, a.val + 1 = b.val →
          ((f a).1.val - ((f b).1.val : ℤ)) ^ 2 + ((f a).2.val - ((f b).2.val : ℤ)) ^ 2 = 13) ↔ m ≤
    (if n % 4 = 2 then 6 * n - 4 else 6 * n - 3)} 14

/-- Proof: `ReadSix.realized`. -/
def claim_exceptional_attainment : Prop :=
  ∀ n : ℕ, 10 ≤ n → n % 4 = 2 →
    (∃ f : Fin (6 * n - 4) → Fin 6 × Fin n,
      Function.Injective f ∧
        ∀ a b : Fin (6 * n - 4), a.val + 1 = b.val →
          ((f a).1.val - ((f b).1.val : ℤ)) ^ 2 + ((f a).2.val - ((f b).2.val : ℤ)) ^ 2 = 13)

/-- Proof: `ReadSix.schedule`. -/
def claim_marked_visits : Prop :=
  ∀ n : ℕ, n % 4 = 2 → ∀ f : Fin (6 * n - 4) → Fin 6 × Fin n,
    (Function.Injective f ∧
        ∀ a b : Fin (6 * n - 4), a.val + 1 = b.val →
          ((f a).1.val - ((f b).1.val : ℤ)) ^ 2 + ((f a).2.val - ((f b).2.val : ℤ)) ^ 2 = 13) →
    ∀ i : Fin (6 * n - 4),
    (((f i).1.val = 2 ∨ (f i).1.val = 3) ∨
       (((f i).1.val = 1 ∨ (f i).1.val = 4) ∧ (f i).2.val % 4 ≥ 2)) ↔
      if i.val + 1 ≤ 3 * n - 2 then (i.val + 1) % 2 = 0 else (i.val + 1) % 2 = 1

/-- Proof: `ReadSix.middle`. -/
def claim_middle_jump : Prop :=
  ∀ n : ℕ, n % 4 = 2 → ∀ f : Fin (6 * n - 4) → Fin 6 × Fin n,
    (Function.Injective f ∧
        ∀ a b : Fin (6 * n - 4), a.val + 1 = b.val →
          ((f a).1.val - ((f b).1.val : ℤ)) ^ 2 + ((f a).2.val - ((f b).2.val : ℤ)) ^ 2 = 13) →
    ∀ i j : Fin (6 * n - 4), j.val = i.val + 1 →
    ((((f i).1.val = 2 ∨ (f i).1.val = 3) ∨
       (((f i).1.val = 1 ∨ (f i).1.val = 4) ∧ (f i).2.val % 4 ≥ 2)) ∧
    (((f j).1.val = 2 ∨ (f j).1.val = 3) ∨
       (((f j).1.val = 1 ∨ (f j).1.val = 4) ∧ (f j).2.val % 4 ≥ 2)) ↔ i.val + 1 = 3 * n - 2)

/-- Proof: `SixCenter.joinRows`. -/
def claim_middle_rows : Prop :=
  ∀ {n m : ℕ}, n % 4 = 2 → m = 6 * n - 4 →
    ∀ {f : Fin m → Fin 6 × Fin n}, (Function.Injective f ∧
        ∀ a b : Fin m, a.val + 1 = b.val →
          ((f a).1.val - ((f b).1.val : ℤ)) ^ 2 + ((f a).2.val - ((f b).2.val : ℤ)) ^ 2 = 13) →
    ∀ i j : Fin m, i.val + 1 = j.val →
    ((((f i).1.val = 2 ∨ (f i).1.val = 3) ∧
       ((f j).1.val = 1 ∨ (f j).1.val = 4) ∧ 2 ≤ (f j).2.val % 4) ∨
    (((f j).1.val = 2 ∨ (f j).1.val = 3) ∧
       ((f i).1.val = 1 ∨ (f i).1.val = 4) ∧ 2 ≤ (f i).2.val % 4) ↔ j.val = 3 * n - 2)

/-- Proof: `Weave.many`. -/
def claim_many_optimal_routes : Prop :=
  ∀ n : ℕ, 20 ≤ n →
    ∃ paths : (Fin ((n - 20) / 12) → Fin 136) → List (ℕ × ℕ),
      Function.Injective paths ∧
      (∀ u, (paths u).length = (if n % 4 = 2 then 6*n - 4 else 6*n - 3) ∧
        (paths u).head? = some (1, 0) ∧ (paths u).Nodup ∧
        (∀ cell ∈ paths u, cell.1 < 6 ∧ cell.2 < n) ∧
        ∀ i : ℕ, ∀ h : i+1 < (paths u).length,
          ((paths u)[i].1 - ((paths u)[i+1].1 : ℤ))^2 +
          ((paths u)[i].2 - ((paths u)[i+1].2 : ℤ))^2 = 13) ∧
      ∀ u v, (paths u).getLast? = (paths v).getLast? ∧
        ∀ cell, cell ∈ paths u ↔ cell ∈ paths v

end RefereeStatement
