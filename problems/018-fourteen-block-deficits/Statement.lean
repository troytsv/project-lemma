import Mills018
import Mills018.Completion.Transition

/-!
# Problem 018 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

The covering model is a family of at most fourteen blocks, each of
size at most k, that covers every distinct pair. See `formal/Mills018/Cover.lean`
for `Admits` and `formal/L14/Witness.lean` for the labelled Barker witness.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `Mills018.eventual_max`. -/
def claim_eventual_maximum : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    IsGreatest {v : ℕ | ∃ b : ℕ, b ≤ 14 ∧ ∃ B : Fin b → Finset (Fin (v)),
    (∀ i, (B i).card ≤ k) ∧ ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i }
      (23 * k / 7 - (if k % 21 ∈ ({1, 2, 6, 7, 11, 14, 15, 18, 19} : Finset ℕ) then 1 else 0))

/-- Proof: `Mills018.Seeds.attainable`. -/
def claim_seed_attainment : Prop :=
  ∀ k : ℕ, 21 ≤ k →
    ∃ b : ℕ, b ≤ 14 ∧ ∃ B : Fin b → Finset (Fin (23 * k / 7 - (if k % 21 ∈ ({1, 2, 6, 7, 11, 14, 15,
    18, 19} : Finset ℕ) then 1 else 0))),
    (∀ i, (B i).card ≤ k) ∧ ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i

/-- Proof: `Mills018.price_residual`. -/
def claim_price_residual : Prop :=
  ∀ (s : Finset (Finset (Fin 14))) (n : Finset (Fin 14) → ℕ) (k : ℕ),
    (∀ p ∈ s, ∀ q ∈ L14.witness, (p ∩ q).Nonempty) →
    (∀ i : Fin 14, (∑ p ∈ s, if i ∈ p then n p else 0) ≤ k) →
    21 * (∑ p ∈ s, n p) + 9 * ((4 * k - (∑ p ∈ s, n p)) % 3) ≤ 69 * k

/-- Proof: `Mills018.eventual_copy`. -/
def claim_eventual_barker_copy : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ (s : Finset (Finset (Fin 14))) (n : Finset (Fin 14) → ℕ),
    (∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty) →
    (∀ i : Fin 14, (∑ p ∈ s, if i ∈ p then n p else 0) ≤ k) →
    23 * k ≤ 7 * (∑ p ∈ s, n p) + 7 →
    ∃ e : Equiv.Perm (Fin 14), ∀ p ∈ L14.witness, e.finsetCongr p ∈ s

/-- Proof: `Mills018.Threshold.maximum_at`. -/
def claim_explicit_maximum : Prop :=
  ∀ {k : ℕ}, 364 ≤ k →
    IsGreatest {v : ℕ | ∃ b : ℕ, b ≤ 14 ∧ ∃ B : Fin b → Finset (Fin v),
      (∀ i, (B i).card ≤ k) ∧ ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i }
      (23 * k / 7 - (if k % 21 ∈ ({1, 2, 6, 7, 11, 14, 15, 18, 19} : Finset ℕ) then 1 else 0))

/-- Proof: `Mills018.Threshold.target_attainable`. -/
def claim_attainment_from_six : Prop :=
  ∀ {k : ℕ}, 6 ≤ k →
    ∃ b : ℕ, b ≤ 14 ∧ ∃ B : Fin b → Finset (Fin (23 * k / 7 - (if k % 21 ∈ ({1, 2, 6, 7, 11, 14, 15,
    18, 19} : Finset ℕ) then 1 else 0))),
      (∀ i, (B i).card ≤ k) ∧ ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i

/-- Proof: `Mills018.Threshold.near_upper`. -/
def claim_near_physical_upper : Prop :=
  ∀ {k v : ℕ}, 2 ≤ v →
    (∃ b : ℕ, b ≤ 14 ∧ ∃ B : Fin b → Finset (Fin v),
      (∀ i, (B i).card ≤ k) ∧ ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) →
    1724 * k ≤ 525 * v →
    v ≤ 23 * k / 7 - (if k % 21 ∈ ({1, 2, 6, 7, 11, 14, 15, 18, 19} : Finset ℕ) then 1 else 0)

/-- Proof: `Mills018.Threshold.Near.barker`. -/
def claim_near_sparse_barker : Prop :=
  ∀ z : Mills018.Threshold.Near,
    ∃ e : Equiv.Perm (Fin 14), ∀ p ∈ L14.witness, e.finsetCongr p ∈ z.s

/-- Proof: `Mills018.Threshold.failure_conditions`. -/
def claim_exception_conditions : Prop :=
  let physical : ℕ → ℕ → Prop := fun k v =>
    ∃ b : ℕ, b ≤ 14 ∧ ∃ B : Fin b → Finset (Fin v),
      (∀ i, (B i).card ≤ k) ∧ ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i
  let classes : Finset ℕ := {1, 2, 6, 7, 11, 14, 15, 18, 19}
  ∀ {k v : ℕ}, 6 ≤ k → physical k v →
    23 * k / 7 - (if k % 21 ∈ classes then 1 else 0) < v →
    v = 23 * k / 7 ∧ k % 21 ∈ classes ∧ k < 75 * ((23 * k) % 7)

/-- Proof: `Mills018.Threshold.maximal_tests_card`. -/
def claim_maximal_test_count : Prop :=
  Mills018.Threshold.maximalTests.card = 48

/-- Proof: `Mills018.Threshold.test_list`. -/
def claim_maximal_test_list : Prop :=
  Mills018.Threshold.maximalTests = ({15, 19, 23, 27, 36, 40, 44, 48, 57, 61, 65, 69, 78, 82, 86,
    90, 99, 103, 107, 111, 120, 124, 128, 132, 141, 145, 149, 153, 166, 170, 174, 187, 191, 195,
    208, 212, 216, 233, 237, 254, 258, 275, 279, 296, 300, 321, 342, 363} : Finset ℕ)

/-- Proof: `Mills018.Threshold.tests_above`. -/
def claim_finite_tests_above : Prop :=
  let physical : ℕ → ℕ → Prop := fun k v =>
    ∃ b : ℕ, b ≤ 14 ∧ ∃ B : Fin b → Finset (Fin v),
      (∀ i, (B i).card ≤ k) ∧ ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i
  let order : ℕ → ℕ := fun k =>
    23 * k / 7 - (if k % 21 ∈ ({1, 2, 6, 7, 11, 14, 15, 18, 19} : Finset ℕ) then 1 else 0)
  ∀ {K : ℕ}, 7 ≤ K →
    ((∀ k : ℕ, K ≤ k → IsGreatest {v : ℕ | physical k v} (order k)) ↔
      ∀ t ∈ Mills018.Threshold.maximalTests, K ≤ t → ¬ physical t (23 * t / 7))

/-- Proof: `Mills018.Threshold.tests_at_six`. -/
def claim_finite_tests_at_six : Prop :=
  let physical : ℕ → ℕ → Prop := fun k v =>
    ∃ b : ℕ, b ≤ 14 ∧ ∃ B : Fin b → Finset (Fin v),
      (∀ i, (B i).card ≤ k) ∧ ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i
  let order : ℕ → ℕ := fun k =>
    23 * k / 7 - (if k % 21 ∈ ({1, 2, 6, 7, 11, 14, 15, 18, 19} : Finset ℕ) then 1 else 0)
  (∀ k : ℕ, 6 ≤ k → IsGreatest {v : ℕ | physical k v} (order k)) ↔
    (¬ physical 6 19) ∧ ∀ t ∈ Mills018.Threshold.maximalTests, ¬ physical t (23 * t / 7)

/-- Proof: `Mills018.Threshold.maximum_112`. -/
def claim_sharper_maximum : Prop :=
  ∀ {k : ℕ}, 112 ≤ k →
    IsGreatest {v : ℕ | ∃ b : ℕ, b ≤ 14 ∧ ∃ B : Fin b → Finset (Fin v),
      (∀ i, (B i).card ≤ k) ∧ ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i }
      (23 * k / 7 - (if k % 21 ∈ ({1, 2, 6, 7, 11, 14, 15, 18, 19} : Finset ℕ) then 1 else 0))

/-- Proof: `Mills018.Threshold.stronger_near_upper`. -/
def claim_sharper_physical_upper : Prop :=
  ∀ {k v : ℕ}, 2 ≤ v →
    (∃ b : ℕ, b ≤ 14 ∧ ∃ B : Fin b → Finset (Fin v),
      (∀ i, (B i).card ≤ k) ∧ ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) →
    1171 * k ≤ 357 * v →
    v ≤ 23 * k / 7 - (if k % 21 ∈ ({1, 2, 6, 7, 11, 14, 15, 18, 19} : Finset ℕ) then 1 else 0)

/-- Proof: `Mills018.Threshold.stronger_failure`. -/
def claim_sharper_failure : Prop :=
  let physical : ℕ → ℕ → Prop := fun k v =>
    ∃ b : ℕ, b ≤ 14 ∧ ∃ B : Fin b → Finset (Fin v),
      (∀ i, (B i).card ≤ k) ∧ ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i
  let classes : Finset ℕ := {1, 2, 6, 7, 11, 14, 15, 18, 19}
  ∀ {k v : ℕ}, 6 ≤ k → physical k v →
    23 * k / 7 - (if k % 21 ∈ classes then 1 else 0) < v →
    v = 23 * k / 7 ∧ k % 21 ∈ classes ∧ 2 * k < 51 * ((23 * k) % 7)

/-- Proof: `Mills018.Threshold.reduced_test_count`. -/
def claim_reduced_count : Prop :=
  Mills018.Threshold.reducedTests.card = 14

/-- Proof: `Mills018.Threshold.reduced_test_list`. -/
def claim_reduced_list : Prop :=
  Mills018.Threshold.reducedTests = ({15, 19, 23, 27, 36, 40, 44, 48, 61, 65, 69, 86, 90, 111} :
    Finset ℕ)

/-- Proof: `Mills018.Threshold.reduced_above`. -/
def claim_reduced_above : Prop :=
  let physical : ℕ → ℕ → Prop := fun k v =>
    ∃ b : ℕ, b ≤ 14 ∧ ∃ B : Fin b → Finset (Fin v),
      (∀ i, (B i).card ≤ k) ∧ ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i
  let order : ℕ → ℕ := fun k =>
    23 * k / 7 - (if k % 21 ∈ ({1, 2, 6, 7, 11, 14, 15, 18, 19} : Finset ℕ) then 1 else 0)
  ∀ {K : ℕ}, 7 ≤ K →
    ((∀ k : ℕ, K ≤ k → IsGreatest {v : ℕ | physical k v} (order k)) ↔
      ∀ t ∈ Mills018.Threshold.reducedTests, K ≤ t → ¬ physical t (23 * t / 7))

/-- Proof: `Mills018.Threshold.reduced_at_six`. -/
def claim_reduced_at_six : Prop :=
  let physical : ℕ → ℕ → Prop := fun k v =>
    ∃ b : ℕ, b ≤ 14 ∧ ∃ B : Fin b → Finset (Fin v),
      (∀ i, (B i).card ≤ k) ∧ ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i
  let order : ℕ → ℕ := fun k =>
    23 * k / 7 - (if k % 21 ∈ ({1, 2, 6, 7, 11, 14, 15, 18, 19} : Finset ℕ) then 1 else 0)
  (∀ k : ℕ, 6 ≤ k → IsGreatest {v : ℕ | physical k v} (order k)) ↔
    (¬ physical 6 19) ∧ ∀ t ∈ Mills018.Threshold.reducedTests, ¬ physical t (23 * t / 7)

/-- Proof: `Mills018.Threshold.density_copy`. -/
def claim_density_copy_given_support : Prop :=
  ∀ {k v : ℕ} (s : Finset (Finset (Fin 14))) (n : Finset (Fin 14) → ℕ), 2 ≤ v →
    (∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty) → (∑ p ∈ s, n p) = v →
    (∀ i : Fin 14, (∑ p ∈ s, if i ∈ p then n p else 0) ≤ k) → 1171*k ≤ 357*v →
    ∃ e : Equiv.Perm (Fin 14), ∀ p ∈ L14.witness, e.finsetCongr p ∈ s

/-- Proof: `Mills018.Threshold.near_upper_111`. -/
def claim_capacity111_density : Prop :=
  ∀ {k v : ℕ}, 2 ≤ v →
    (∃ b : ℕ, b ≤ 14 ∧ ∃ B : Fin b → Finset (Fin v),
      (∀ i, (B i).card ≤ k) ∧ ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) →
    364 * k ≤ 111 * v →
    v ≤ 23 * k / 7 - (if k % 21 ∈ ({1, 2, 6, 7, 11, 14, 15, 18, 19} : Finset ℕ) then 1 else 0)

/-- Proof: `Mills018.Threshold.density_copy_111`. -/
def claim_capacity111_support : Prop :=
  ∀ {k v : ℕ} (s : Finset (Finset (Fin 14))) (n : Finset (Fin 14) → ℕ), 2 ≤ v →
    (∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty) → (∑ p ∈ s, n p) = v →
    (∀ i : Fin 14, (∑ p ∈ s, if i ∈ p then n p else 0) ≤ k) → 364*k ≤ 111*v →
    ∃ e : Equiv.Perm (Fin 14), ∀ p ∈ L14.witness, e.finsetCongr p ∈ s

/-- Proof: `Mills018.Threshold.exact_364_111`. -/
def claim_exact_364_111 : Prop :=
  IsLeast {b : ℕ | ∃ B : Fin b → Finset (Fin 364), (∀ i, (B i).card = 111) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i} 15

/-- Proof: `Mills018.Threshold.no_fourteen_364`. -/
def claim_capacity111_impossible : Prop :=
  ¬ (∃ b : ℕ, b ≤ 14 ∧ ∃ B : Fin b → Finset (Fin 364), (∀ i, (B i).card ≤ 111) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i)

/-- Proof: `Mills018.Threshold.maximum_91`. -/
def claim_capacity91_maximum : Prop :=
  ∀ {k : ℕ}, 91 ≤ k →
    IsGreatest {v : ℕ | ∃ b : ℕ, b ≤ 14 ∧ ∃ B : Fin b → Finset (Fin v),
      (∀ i, (B i).card ≤ k) ∧ ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i }
      (23 * k / 7 - (if k % 21 ∈ ({1, 2, 6, 7, 11, 14, 15, 18, 19} : Finset ℕ) then 1 else 0))

/-- Proof: `Mills018.Threshold.remaining_list`. -/
def claim_remaining_list : Prop :=
  Mills018.Threshold.remainingTests = ({15, 19, 23, 27, 36, 40, 44, 48, 61, 65, 69, 86, 90} : Finset
    ℕ)

/-- Proof: `Mills018.Threshold.remaining_above`. -/
def claim_remaining_above : Prop :=
  let physical : ℕ → ℕ → Prop := fun k v =>
    ∃ b : ℕ, b ≤ 14 ∧ ∃ B : Fin b → Finset (Fin v),
      (∀ i, (B i).card ≤ k) ∧ ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i
  let order : ℕ → ℕ := fun k =>
    23 * k / 7 - (if k % 21 ∈ ({1, 2, 6, 7, 11, 14, 15, 18, 19} : Finset ℕ) then 1 else 0)
  ∀ {K : ℕ}, 7 ≤ K →
    ((∀ k : ℕ, K ≤ k → IsGreatest {v : ℕ | physical k v} (order k)) ↔
      ∀ t ∈ Mills018.Threshold.remainingTests, K ≤ t → ¬ physical t (23 * t / 7))

/-- Proof: `Mills018.Threshold.End27.tight_sparse`. -/
def claim_tightness : Prop :=
  ∀ {C : ℝ} (s : Finset (Finset (Fin 14))) (w : Finset (Fin 14) → ℝ),
    (∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty) → (∀ p ∈ s, 0 < w p) →
    C < (∑ p ∈ s, w p) → (∀ i : Fin 14, (∑ p ∈ s, if i ∈ p then w p else 0) ≤ C) →
    ∃ (t : Finset (Finset (Fin 14))) (v : Finset (Fin 14) → ℝ), t ⊆ s ∧ t.card ≤ 14 ∧
      (∀ p ∈ t, 0 < v p) ∧ (∑ p ∈ s, w p) ≤ (∑ p ∈ t, v p) ∧
      (∀ i : Fin 14, (∑ p ∈ t, if i ∈ p then v p else 0) ≤ C) ∧
      (t.card = 14 → ∀ i : Fin 14, (∑ p ∈ t, if i ∈ p then v p else 0) = C)

/-- Proof: `Mills018.Threshold.End27.real_copy`. -/
def claim_real_copy : Prop :=
  ∀ (s : Finset (Finset (Fin 14))) (w : Finset (Fin 14) → ℝ),
    (∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty) → (∀ p ∈ s, 0 < w p) →
    1320 ≤ (∑ p ∈ s, w p) → (∀ i : Fin 14, (∑ p ∈ s, if i ∈ p then w p else 0) ≤ 405) →
    ∃ e : Equiv.Perm (Fin 14), ∀ p ∈ L14.witness, e.finsetCongr p ∈ s

/-- Proof: `Mills018.Threshold.End27.positive_copy`. -/
def claim_positive_copy : Prop :=
  ∀ {k v : ℕ} (s : Finset (Finset (Fin 14))) (n : Finset (Fin 14) → ℕ), 2 ≤ v →
    (∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty) → (∑ p ∈ s, n p) = v →
    (∀ i : Fin 14, (∑ p ∈ s, if i ∈ p then n p else 0) ≤ k) → 88 * k ≤ 27 * v →
    ∃ e : Equiv.Perm (Fin 14), ∀ p ∈ L14.witness, e.finsetCongr p ∈ s ∧ 0 < n (e.finsetCongr p)

/-- Proof: `Mills018.Threshold.End27.near_upper`. -/
def claim_density_ceiling : Prop :=
  ∀ {k v : ℕ}, 2 ≤ v →
    (∃ b : ℕ, b ≤ 14 ∧ ∃ B : Fin b → Finset (Fin v),
      (∀ i, (B i).card ≤ k) ∧ ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) →
    88 * k ≤ 27 * v → v ≤ 23 * k / 7 - (if k % 21 ∈ ({1, 2, 6, 7, 11, 14, 15, 18, 19} : Finset ℕ)
    then 1 else 0)

/-- Proof: `Mills018.Threshold.End27.only_failure`. -/
def claim_only_failure : Prop :=
  ∀ {k v : ℕ}, 6 ≤ k →
    (∃ b : ℕ, b ≤ 14 ∧ ∃ B : Fin b → Finset (Fin v),
      (∀ i, (B i).card ≤ k) ∧ ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i) →
    23 * k / 7 - (if k % 21 ∈ ({1, 2, 6, 7, 11, 14, 15, 18, 19} : Finset ℕ) then 1 else 0) < v → k =
    6 ∧ v = 19

/-- Proof: `Mills018.Threshold.End27.maximum_7`. -/
def claim_cutoff : Prop :=
  ∀ {k : ℕ}, 7 ≤ k →
    IsGreatest {v : ℕ | ∃ b : ℕ, b ≤ 14 ∧ ∃ B : Fin b → Finset (Fin v),
      (∀ i, (B i).card ≤ k) ∧ ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i}
      (23 * k / 7 - (if k % 21 ∈ ({1, 2, 6, 7, 11, 14, 15, 18, 19} : Finset ℕ) then 1 else 0))

/-- Proof: `Mills018.Threshold.End27.least_cutoff`. -/
def claim_least : Prop :=
  let physical : ℕ → ℕ → Prop := fun k v =>
    ∃ b : ℕ, b ≤ 14 ∧ ∃ B : Fin b → Finset (Fin v),
      (∀ i, (B i).card ≤ k) ∧ ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i
  let order : ℕ → ℕ := fun k =>
    23 * k / 7 - (if k % 21 ∈ ({1, 2, 6, 7, 11, 14, 15, 18, 19} : Finset ℕ) then 1 else 0)
  (¬ physical 5 16) → (¬ physical 6 19) →
   IsLeast {K : ℕ | ∀ k : ℕ, K ≤ k → IsGreatest {v : ℕ | physical k v} (order k)} 6

/-- Proof: `Mills018.Threshold.End27.maximum_15`. -/
def claim_order_15 : Prop :=
  IsGreatest {v : ℕ | ∃ b : ℕ, b ≤ 14 ∧ ∃ B : Fin b → Finset (Fin v),
      (∀ i, (B i).card ≤ 15) ∧ ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i} 48

/-- Proof: `Mills018.Threshold.End27.maximum_19`. -/
def claim_order_19 : Prop :=
  IsGreatest {v : ℕ | ∃ b : ℕ, b ≤ 14 ∧ ∃ B : Fin b → Finset (Fin v),
      (∀ i, (B i).card ≤ 19) ∧ ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i} 61

/-- Proof: `Mills018.Threshold.End27.maximum_23`. -/
def claim_order_23 : Prop :=
  IsGreatest {v : ℕ | ∃ b : ℕ, b ≤ 14 ∧ ∃ B : Fin b → Finset (Fin v),
      (∀ i, (B i).card ≤ 23) ∧ ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i} 74

/-- Proof: `Mills018.Threshold.End27.maximum_27`. -/
def claim_order_27 : Prop :=
  IsGreatest {v : ℕ | ∃ b : ℕ, b ≤ 14 ∧ ∃ B : Fin b → Finset (Fin v),
      (∀ i, (B i).card ≤ 27) ∧ ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i} 87

/-- Proof: `Mills018.Threshold.End27.maximum_90`. -/
def claim_order_90 : Prop :=
  IsGreatest {v : ℕ | ∃ b : ℕ, b ≤ 14 ∧ ∃ B : Fin b → Finset (Fin v),
      (∀ i, (B i).card ≤ 90) ∧ ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i} 294

/-- Proof: `Mills018.Threshold.End27.fifteen_cover`. -/
def claim_construction : Prop :=
  ∀ {k v : ℕ}, 13 ≤ k → k ≤ v → v ≤ 10 * k / 3 - (if k = 16 ∨ k = 25 then 1 else 0) →
   ∃ B : Fin 15 → Finset (Fin v), (∀ i, (B i).card = k) ∧
    ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i

/-- Proof: `Mills018.Threshold.End27.band_nonempty`. -/
def claim_nonempty : Prop :=
  ∀ {k : ℕ}, 26 ≤ k → 23 * k / 7 - (if k % 21 ∈ ({1, 2, 6, 7, 11, 14, 15, 18, 19} : Finset ℕ) then 1
    else 0) < 10 * k / 3

/-- Proof: `Mills018.Threshold.End27.exact_band`. -/
def claim_exact_band : Prop :=
  ∀ {k v : ℕ}, 26 ≤ k → 23 * k / 7 - (if k % 21 ∈ ({1, 2, 6, 7, 11, 14, 15, 18, 19} : Finset ℕ) then
    1 else 0) < v → v ≤ 10 * k / 3 →
   IsLeast {b : ℕ | ∃ B : Fin b → Finset (Fin v), (∀ i, (B i).card = k) ∧
    ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i} 15

/-- Proof: `Mills018.Threshold.End27.exact_strip`. -/
def claim_exact_strip : Prop :=
  ∀ {k v : ℕ}, 13 ≤ k → 23 * k / 7 - (if k % 21 ∈ ({1, 2, 6, 7, 11, 14, 15, 18, 19} : Finset ℕ) then
    1 else 0) < v → v ≤ 10 * k / 3 - (if k = 16 ∨ k = 25 then 1 else 0) →
   IsLeast {b : ℕ | ∃ B : Fin b → Finset (Fin v), (∀ i, (B i).card = k) ∧
    ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i} 15

/-- Proof: `Mills018.Threshold.End27.exact_49_15`. -/
def claim_minimum_49 : Prop :=
  IsLeast {b : ℕ | ∃ B : Fin b → Finset (Fin 49), (∀ i, (B i).card = 15) ∧
    ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i} 15

/-- Proof: `Mills018.Threshold.End27.exact_62_19`. -/
def claim_minimum_62 : Prop :=
  IsLeast {b : ℕ | ∃ B : Fin b → Finset (Fin 62), (∀ i, (B i).card = 19) ∧
    ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i} 15

/-- Proof: `Mills018.Threshold.End27.exact_75_23`. -/
def claim_minimum_75 : Prop :=
  IsLeast {b : ℕ | ∃ B : Fin b → Finset (Fin 75), (∀ i, (B i).card = 23) ∧
    ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i} 15

/-- Proof: `Mills018.Threshold.End27.exact_88_27`. -/
def claim_minimum_88 : Prop :=
  IsLeast {b : ℕ | ∃ B : Fin b → Finset (Fin 88), (∀ i, (B i).card = 27) ∧
    ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i} 15

/-- Proof: `Mills018.Threshold.End27.exact_295_90`. -/
def claim_minimum_295 : Prop :=
  IsLeast {b : ℕ | ∃ B : Fin b → Finset (Fin 295), (∀ i, (B i).card = 90) ∧
    ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i} 15

/-- Proof: `Mills018.Threshold.End27.historical_exclusion`. -/
def claim_padding : Prop :=
  ∀ {v k : ℕ}, k ≤ v → IsLeast {b : ℕ | ∃ B : Fin b → Finset (Fin v), (∀ i, (B i).card = k) ∧
    ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i} 15 →
    ¬ (∃ b : ℕ, b ≤ 14 ∧ ∃ B : Fin b → Finset (Fin v), (∀ i, (B i).card ≤ k) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i)

/-- Proof: `Mills018.Threshold.End27.least_from_covering_numbers`. -/
def claim_historical : Prop :=
  let physical : ℕ → ℕ → Prop := fun k v =>
    ∃ b : ℕ, b ≤ 14 ∧ ∃ B : Fin b → Finset (Fin v),
      (∀ i, (B i).card ≤ k) ∧ ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i
  let order : ℕ → ℕ := fun k =>
    23 * k / 7 - (if k % 21 ∈ ({1, 2, 6, 7, 11, 14, 15, 18, 19} : Finset ℕ) then 1 else 0)
  IsLeast {b : ℕ | ∃ B : Fin b → Finset (Fin 16), (∀ i, (B i).card = 5) ∧
    ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i} 15 → IsLeast {b : ℕ | ∃ B : Fin b → Finset (Fin 19), (∀
    i, (B i).card = 6) ∧
    ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i} 15 →
   IsLeast {K : ℕ | ∀ k : ℕ, K ≤ k → IsGreatest {v : ℕ | physical k v} (order k)} 6

/-- Proof: `Mills018.Threshold.End27.transition`. -/
def claim_transition : Prop :=
  ∀ {k v : ℕ}, 13 ≤ k → 13 * k < 4 * v → 3 * v ≤ 10 * k →
    IsLeast {b : ℕ | ∃ B : Fin b → Finset (Fin v), (∀ i, (B i).card = k) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i}
      (if v ≤ 23 * k / 7 - (if k % 21 ∈ ({1, 2, 6, 7, 11, 14, 15, 18, 19} : Finset ℕ) then 1 else 0)
    then 14 else 15)

/-- Proof: `Mills018.Threshold.End27.first_fifteen`. -/
def claim_first_fifteen : Prop :=
  ∀ {k : ℕ}, 13 ≤ k →
    let m := 23 * k / 7 - (if k % 21 ∈ ({1, 2, 6, 7, 11, 14, 15, 18, 19} : Finset ℕ) then 1 else 0)
    + 1
    13 * k < 4 * m ∧ 3 * m ≤ 10 * k ∧
      IsLeast {v : ℕ | k ≤ v ∧
        IsLeast {b : ℕ | ∃ B : Fin b → Finset (Fin v), (∀ i, (B i).card = k) ∧
          ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i} 15} m

end RefereeStatement
