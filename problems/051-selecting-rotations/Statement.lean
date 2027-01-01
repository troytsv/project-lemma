import ShiftConclusion

/-!
# Problem 051 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

Model definitions are in the imports above.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `TriplePeriod.RotationCount.Stride.full_budget`. -/
def claim_full_budget : Prop :=
  ∀ a c h k : ℕ, 0 < c → 0 < h →
    ((∃ U : Submodule (ZMod 2) (ZMod (3 * 2 ^ a) → ZMod 2), ∃ S : Finset (Fin (3 * 2 ^ a)),
       Module.finrank (ZMod 2) U + c = 3 * 2 ^ a ∧ S.card ≤ k ∧
       (∀ s t : Fin (3 * 2 ^ a), s ≠ t → ∃ x : ZMod (3 * 2 ^ a) → ZMod 2,
         (fun i : ZMod (3 * 2 ^ a) => x (i + (s.val : ZMod (3 * 2 ^ a)))) ∈ U ∧
         (fun i : ZMod (3 * 2 ^ a) => x (i + (t.val : ZMod (3 * 2 ^ a)))) ∉ U) ∧
       ∀ E : Finset (Fin (3 * 2 ^ a)), E.card < h → ∀ x : ZMod (3 * 2 ^ a) → ZMod 2,
         ∃ s ∈ S, s ∉ E ∧ ∃ u ∈ U, ∀ i : ZMod (3 * 2 ^ a), x i =
           u (i - (s.val : ZMod (3 * 2 ^ a)))) ↔
     c ≤ min (2 ^ a) 3 ∧ h * (3 * 2 ^ (c - 1)) ≤ min k (3 * 2 ^ a))

/-- Proof: `TriplePeriod.Faults.budget`. -/
def claim_budget : Prop :=
  ∀ a c h k : ℕ, 0 < c → 0 < h →
    ((∃ U : Submodule (ZMod 2) (ZMod (3 * 2 ^ a) → ZMod 2), ∃ S : Finset (Fin (3 * 2 ^ a)),
       Module.finrank (ZMod 2) U + c = 3 * 2 ^ a ∧ S.card ≤ k ∧
       ∀ E : Finset (Fin (3 * 2 ^ a)), E.card < h → ∀ x : ZMod (3 * 2 ^ a) → ZMod 2,
         ∃ s ∈ S, s ∉ E ∧ ∃ u ∈ U, ∀ i : ZMod (3 * 2 ^ a), x i =
           u (i - (s.val : ZMod (3 * 2 ^ a)))) ↔
     c ≤ min (2 ^ a) 3 ∧ h * (3 * 2 ^ (c - 1)) ≤ min k (3 * 2 ^ a))

/-- Proof: `TriplePeriod.RotationCount.Stride.simultaneous`. -/
def claim_simultaneous : Prop :=
  ∀ a c : ℕ, 0 < c → c ≤ min (2 ^ a) 3 →
    ∃ U : Submodule (ZMod 2) (ZMod (3 * 2 ^ a) → ZMod 2),
      TriplePeriod.RotationCount.Stride.LossProfile U c (2 ^ (a - (c - 1))) (3 * 2 ^ (c - 1)) ∧
      ∀ h k : ℕ,
        (∃ S : Finset (Fin (3 * 2 ^ a)), S.card ≤ k ∧ TriplePeriod.Faults.Safe U S h) ↔
        h * (3 * 2 ^ (c - 1)) ≤ min k (3 * 2 ^ a)

/-- Proof: `TriplePeriod.RotationCount.Stride.loss_profile`. -/
def claim_all_sets : Prop :=
  ∀ {n d c q : ℕ}, n = d * (3 * q) → 0 < d →
    ((c = 1 ∧ q = 1) ∨ (c = 2 ∧ 2 ≤ q) ∨ (c = 3 ∧ 4 ≤ q ∧ 4 ∣ q)) →
    ∃ U : Submodule (ZMod 2) (ZMod n → ZMod 2),
      TriplePeriod.RotationCount.Stride.LossProfile U c d (3 * q)

/-- Proof: `TriplePeriod.RotationCount.Stride.literal`. -/
def claim_physical : Prop :=
  ∀ {n h q c : ℕ}, n = h * (3 * q) → 0 < h →
    ((c = 1 ∧ q = 1) ∨ (c = 2 ∧ 2 ≤ q) ∨ (c = 3 ∧ 4 ≤ q ∧ 4 ∣ q)) →
    ∃ U : Submodule (ZMod 2) (ZMod n → ZMod 2), Module.finrank (ZMod 2) U + c = n ∧
      (∀ S : Finset (Fin n), (∀ x : ZMod n → ZMod 2, ∃ s ∈ S, ∃ u ∈ U,
          ∀ i : ZMod n, x i = u (i - (s.val : ZMod n))) ↔
         ∃ r : Fin h, ∀ s : Fin n, s.val % h = r.val → s ∈ S) ∧
      (∃ S : Finset (Fin n), (∀ x : ZMod n → ZMod 2, ∃ s ∈ S, ∃ u ∈ U,
          ∀ i : ZMod n, x i = u (i - (s.val : ZMod n))) ∧ S.card = 3 * q) ∧
      (∀ S : Finset (Fin n), (∀ x : ZMod n → ZMod 2, ∃ s ∈ S, ∃ u ∈ U,
          ∀ i : ZMod n, x i = u (i - (s.val : ZMod n))) → 3 * q ≤ S.card) ∧
      ∀ a b : Fin n, a ≠ b → ∃ x : ZMod n → ZMod 2,
        (fun i : ZMod n => x (i + (a.val : ZMod n))) ∈ U ∧
        (fun i : ZMod n => x (i + (b.val : ZMod n))) ∉ U

/-- Proof: `TriplePeriod.RotationCount.Stride.Parity.triple_iff`. -/
def claim_parity_iff : Prop :=
  ∀ {n r d : ℕ}, n = 6 * r → d % 6 = 2 →
    (TriplePeriod.Covers
       (LinearMap.ker (TriplePeriod.RotationCount.Stride.Parity.tripleMap n r d)) ↔
     r % 2 = 0 ∧ ∃ w : ℕ, n ∣ (2 * w + 1) * d)

/-- Proof: `TriplePeriod.Faults.enough`. -/
def claim_hits : Prop :=
  ∀ {n h : ℕ} {U : Submodule (ZMod 2) (ZMod n → ZMod 2)} (S : Finset (Fin n)),
    TriplePeriod.Faults.Safe U S h ↔
    ∀ x : ZMod n → ZMod 2, ∃ f : Fin h ↪ ↥S, ∀ i, TriplePeriod.move (f i).val.val x ∈ U

/-- Proof: `TriplePeriod.Faults.per_phase`. -/
def claim_per_phase : Prop :=
  ∀ {n M c h : ℕ} {V : Submodule (ZMod 2) (ZMod n → ZMod 2)} [NeZero n], TriplePeriod.Period n M →
    ∀ S : Finset (Fin n), TriplePeriod.Faults.Safe V S h → 0 < h → 0 < c →
      Module.finrank (ZMod 2) V + c = n →
      ∀ r : ℕ, r < 3 → h * 2 ^ (c - 1) ≤ (S.filter (fun s => s.val % 3 = r)).card

/-- Proof: `TriplePeriod.Faults.total`. -/
def claim_total : Prop :=
  ∀ {n M c h : ℕ} {V : Submodule (ZMod 2) (ZMod n → ZMod 2)} [NeZero n], TriplePeriod.Period n M →
    ∀ S : Finset (Fin n), TriplePeriod.Faults.Safe V S h → 0 < h → 0 < c →
      Module.finrank (ZMod 2) V + c = n →
      h * (3 * 2 ^ (c - 1)) ≤ S.card

/-- Proof: `TriplePeriod.Faults.uniform`. -/
def claim_uniform : Prop :=
  ∀ {n m c : ℕ} [NeZero n] [NeZero m], m ∣ n →
    ∀ V : Submodule (ZMod 2) (ZMod m → ZMod 2), TriplePeriod.Covers V → Module.finrank (ZMod 2) V +
      c = m →
    ∃ U : Submodule (ZMod 2) (ZMod n → ZMod 2), Module.finrank (ZMod 2) U + c = n ∧
      ∀ h : ℕ, h * m ≤ n →
        TriplePeriod.Faults.Safe U (Finset.univ.filter (fun s : Fin n => s.val < h * m)) h

/-- Proof: `TriplePeriod.Faults.attain`. -/
def claim_prefix : Prop :=
  ∀ a c : ℕ, 0 < c → c ≤ min (2 ^ a) 3 →
    ∃ U : Submodule (ZMod 2) (ZMod (3 * 2 ^ a) → ZMod 2), Module.finrank (ZMod 2) U + c =
      3 * 2 ^ a ∧
      ∀ h : ℕ, h * (3 * 2 ^ (c - 1)) ≤ 3 * 2 ^ a →
        TriplePeriod.Faults.Safe U (Finset.univ.filter (fun s : Fin (3 * 2 ^ a) =>
          s.val < h * (3 * 2 ^ (c - 1)))) h

/-- Proof: `TriplePeriod.Faults.prefix_size`. -/
def claim_prefix_size : Prop :=
  ∀ n b : ℕ, b ≤ n → (Finset.univ.filter (fun s : Fin n => s.val < b)).card = b

/-- Proof: `TriplePeriod.Classes.resilient`. -/
def claim_class_deletion : Prop :=
  ∀ {A B X : Type} {m : ℕ} [DecidableEq A] [Fintype B]
    {e : B × Fin m ≃ A} {R : X → A → Prop}, TriplePeriod.Classes.Test e R →
    0 < m → ∀ (S : Finset A) (h : ℕ), TriplePeriod.Classes.Robust R S h ↔
      h ≤ (TriplePeriod.Classes.Whole e S).card

/-- Proof: `TriplePeriod.Classes.different`. -/
def claim_class_distinct : Prop :=
  ∀ {A B X : Type} {m : ℕ} {e : B × Fin m ≃ A} {R : X → A → Prop}, TriplePeriod.Classes.Test e R →
    2 ≤ m → Function.Injective (fun i : A => {x : X | R x i})

/-- Proof: `TriplePeriod.Classes.expense`. -/
def claim_class_cost : Prop :=
  ∀ {A B X : Type} {m : ℕ} [DecidableEq A] [Fintype B]
    {e : B × Fin m ≃ A} {R : X → A → Prop}, TriplePeriod.Classes.Test e R →
    0 < m → ∀ h k : ℕ,
      (∃ S : Finset A, S.card ≤ k ∧ TriplePeriod.Classes.Robust R S h) ↔ h ≤ Fintype.card B ∧
        h * m ≤ k

/-- Proof: `TriplePeriod.RotationCount.Stride.read_shift`. -/
def claim_read_shift : Prop :=
  ∀ {n : ℕ} (d a s : ℕ) (x : ZMod n → ZMod 2),
    TriplePeriod.RotationCount.Stride.chord n d a (TriplePeriod.move s x) =
      TriplePeriod.RotationCount.Stride.chord n d (s + a) x

/-- Proof: `TriplePeriod.RotationCount.Stride.pair_essential`. -/
def claim_pair_essential : Prop :=
  ∀ {n q : ℕ}, n = 3 * q → 0 < q →
    TriplePeriod.RotationCount.Stride.Essential (LinearMap.ker
      (TriplePeriod.RotationCount.Stride.pairMap n q))

/-- Proof: `TriplePeriod.RotationCount.Stride.pair_rank`. -/
def claim_pair_rank : Prop :=
  ∀ {n q : ℕ} [NeZero n], n = 3 * q → 2 ≤ q →
    Module.finrank (ZMod 2) (LinearMap.ker (TriplePeriod.RotationCount.Stride.pairMap n q)) + 2 = n

/-- Proof: `TriplePeriod.RotationCount.Stride.Parity.jump`. -/
def claim_jump : Prop :=
  ∀ n : ℕ, 0 < n → ∃ d : ℕ, d % 6 = 2 ∧ ∃ w : ℕ, n ∣ (2 * w + 1) * d

/-- Proof: `TriplePeriod.RotationCount.Stride.Parity.columns`. -/
def claim_columns : Prop :=
  ∀ {n r d : ℕ}, n = 6 * r → d % 6 = 2 →
    ∀ (x : ZMod n → ZMod 2) (s : ℕ),
      TriplePeriod.RotationCount.Stride.Parity.E n r d s x =
      TriplePeriod.RotationCount.Stride.Parity.sum6 r (fun j => x (j : ZMod n)) s +
      TriplePeriod.RotationCount.Stride.Parity.sum6 r (fun j => x (j : ZMod n)) (s + 2)

/-- Proof: `TriplePeriod.RotationCount.Stride.Parity.repeatE`. -/
def claim_period_six : Prop :=
  ∀ {n r d : ℕ}, n = 6 * r → d % 6 = 2 →
    ∀ (x : ZMod n → ZMod 2) (s : ℕ),
      TriplePeriod.RotationCount.Stride.Parity.E n r d (s + 6) x =
        TriplePeriod.RotationCount.Stride.Parity.E n r d s x

/-- Proof: `TriplePeriod.RotationCount.Stride.Parity.read_three`. -/
def claim_read_three : Prop :=
  ∀ {n : ℕ} (x : ZMod n → ZMod 2) (r d s : ℕ),
    TriplePeriod.RotationCount.Stride.Parity.tripleMap n r d (TriplePeriod.move s x) =
      (TriplePeriod.RotationCount.Stride.Parity.E n r d (s + 2) x +
        TriplePeriod.RotationCount.Stride.Parity.E n r d (s + 5) x,
       TriplePeriod.RotationCount.Stride.Parity.E n r d (s + 4) x,
       TriplePeriod.RotationCount.Stride.chord n d s x +
         TriplePeriod.RotationCount.Stride.chord n d (s + 3) x)

/-- Proof: `TriplePeriod.RotationCount.Stride.Parity.covers`. -/
def claim_three_cover : Prop :=
  ∀ {n r d : ℕ}, n = 6 * r → r % 2 = 0 → d % 6 = 2 →
    (∃ w : ℕ, n ∣ (2 * w + 1) * d) → TriplePeriod.Covers (LinearMap.ker
      (TriplePeriod.RotationCount.Stride.Parity.tripleMap n r d))

/-- Proof: `TriplePeriod.RotationCount.Stride.Parity.firstTwo`. -/
def claim_two_checks : Prop :=
  ∀ s : ℕ,
    TriplePeriod.RotationCount.Stride.Parity.bitAt (s + 2) +
      TriplePeriod.RotationCount.Stride.Parity.bitAt (s + 5) = 0 ∧
    TriplePeriod.RotationCount.Stride.Parity.bitAt (s + 4) = 0 ↔ s % 6 = 0

/-- Proof: `TriplePeriod.RotationCount.Stride.Parity.triple_essential`. -/
def claim_triple_essential : Prop :=
  ∀ {n r d : ℕ}, n = 6 * r → r % 2 = 0 →
    2 ≤ r → d % 6 = 2 → (∃ w : ℕ, n ∣ (2 * w + 1) * d) →
    TriplePeriod.RotationCount.Stride.Essential (LinearMap.ker
      (TriplePeriod.RotationCount.Stride.Parity.tripleMap n r d))

/-- Proof: `TriplePeriod.RotationCount.Stride.Parity.triple_rank`. -/
def claim_triple_rank : Prop :=
  ∀ {n r d : ℕ} [NeZero n], n = 6 * r → r % 2 = 0 → 2 ≤ r → d % 6 = 2 →
    Module.finrank (ZMod 2) (LinearMap.ker
      (TriplePeriod.RotationCount.Stride.Parity.tripleMap n r d)) + 3 = n

/-- Proof: `TriplePeriod.RotationCount.Stride.same_codim`. -/
def claim_same_codim : Prop :=
  ∀ {n h m c : ℕ} [NeZero n] [NeZero h] [NeZero m], n = h * m →
    ∀ (V : Submodule (ZMod 2) (ZMod m → ZMod 2)), Module.finrank (ZMod 2) V + c = m →
    Module.finrank (ZMod 2) (TriplePeriod.RotationCount.Stride.space n h V) + c = n

/-- Proof: `TriplePeriod.RotationCount.Stride.prescribed_hits`. -/
def claim_chosen_hits : Prop :=
  ∀ {n h m : ℕ} [NeZero h] [NeZero m] (e : n = h * m) {V : Submodule (ZMod 2) (ZMod m → ZMod 2)},
    TriplePeriod.RotationCount.Stride.Essential V →
    ∀ f : Fin h → Fin m, ∃ x : ZMod n → ZMod 2,
      ∀ (i : Fin h) (j : Fin m),
        TriplePeriod.move (TriplePeriod.RotationCount.Stride.slot e i j).val x ∈
          (TriplePeriod.RotationCount.Stride.space n h V) ↔ j = f i

/-- Proof: `TriplePeriod.RotationCount.Stride.row_hit`. -/
def claim_row_hit : Prop :=
  ∀ {n h m : ℕ} [NeZero m] (e : n = h * m) {V : Submodule (ZMod 2) (ZMod m → ZMod 2)},
    TriplePeriod.Covers V → ∀ (x : ZMod n → ZMod 2) (r : Fin h),
    ∃ t : Fin m, TriplePeriod.move (TriplePeriod.RotationCount.Stride.slot e r t).val x ∈
      (TriplePeriod.RotationCount.Stride.space n h V)

/-- Proof: `TriplePeriod.RotationCount.Stride.test`. -/
def claim_row_test : Prop :=
  ∀ {n h m : ℕ} [NeZero h] [NeZero m], n = h * m →
    ∀ {V : Submodule (ZMod 2) (ZMod m → ZMod 2)}, TriplePeriod.RotationCount.Stride.Essential V →
    ∀ S : Finset (Fin n), TriplePeriod.RotationCount.Stride.Selected
      (TriplePeriod.RotationCount.Stride.space n h V) S ↔
      ∃ r : Fin h, ∀ s : Fin n, s.val % h = r.val → s ∈ S

/-- Proof: `TriplePeriod.RotationCount.Stride.cost`. -/
def claim_row_cost : Prop :=
  ∀ {n h m : ℕ} [NeZero h] [NeZero m], n = h * m →
    ∀ {V : Submodule (ZMod 2) (ZMod m → ZMod 2)}, TriplePeriod.RotationCount.Stride.Essential V →
    (∃ S : Finset (Fin n), TriplePeriod.RotationCount.Stride.Selected
      (TriplePeriod.RotationCount.Stride.space n h V) S ∧ S.card = m) ∧
    ∀ S : Finset (Fin n), TriplePeriod.RotationCount.Stride.Selected
      (TriplePeriod.RotationCount.Stride.space n h V) S → m ≤ S.card

/-- Proof: `TriplePeriod.RotationCount.Stride.separates`. -/
def claim_oriented : Prop :=
  ∀ {n h m : ℕ} [NeZero h] [NeZero m], n = h * m → 2 ≤ m →
    ∀ {V : Submodule (ZMod 2) (ZMod m → ZMod 2)}, TriplePeriod.RotationCount.Stride.Essential V →
      ∀ a b : Fin n, a ≠ b →
      ∃ x : ZMod n → ZMod 2, TriplePeriod.move a.val x ∈
        (TriplePeriod.RotationCount.Stride.space n h V) ∧ TriplePeriod.move b.val x ∉
        (TriplePeriod.RotationCount.Stride.space n h V)

/-- Proof: `TriplePeriod.RotationCount.Stride.worst`. -/
def claim_minimum_hits : Prop :=
  ∀ {n h m : ℕ} [NeZero h] [NeZero m], n = h * m →
    ∀ {V : Submodule (ZMod 2) (ZMod m → ZMod 2)}, TriplePeriod.RotationCount.Stride.Essential V →
    ∀ S : Finset (Fin n),
      (∀ x : ZMod n → ZMod 2, (TriplePeriod.RotationCount.Stride.complete h S).card ≤
        (TriplePeriod.RotationCount.Stride.hits
          (TriplePeriod.RotationCount.Stride.space n h V) S x).card) ∧
      ∃ x : ZMod n → ZMod 2,
        (TriplePeriod.RotationCount.Stride.hits
          (TriplePeriod.RotationCount.Stride.space n h V) S x).card =
          (TriplePeriod.RotationCount.Stride.complete h S).card

/-- Proof: `TriplePeriod.RotationCount.Stride.realize`. -/
def claim_realize : Prop :=
  ∀ {n h m c : ℕ} [NeZero n] [NeZero h] [NeZero m], n = h * m → 2 ≤ m →
    ∀ {V : Submodule (ZMod 2) (ZMod m → ZMod 2)}, TriplePeriod.RotationCount.Stride.Essential V →
      Module.finrank (ZMod 2) V + c = m →
    TriplePeriod.RotationCount.Stride.Profile (TriplePeriod.RotationCount.Stride.space n h V) c h m

/-- Proof: `TriplePeriod.RotationCount.Stride.one`. -/
def claim_one : Prop :=
  ∀ {n h : ℕ} [NeZero n] [NeZero h], n = h * 3 →
    TriplePeriod.RotationCount.Stride.Profile
      (TriplePeriod.RotationCount.Stride.space n h (LinearMap.ker
        (TriplePeriod.RotationCount.Stride.chord 3 1 0))) 1 h 3

/-- Proof: `TriplePeriod.RotationCount.Stride.two`. -/
def claim_two : Prop :=
  ∀ {n h q : ℕ} [NeZero n] [NeZero h], n = h * (3 * q) → 2 ≤ q →
    TriplePeriod.RotationCount.Stride.Profile
      (TriplePeriod.RotationCount.Stride.space n h (LinearMap.ker
        (TriplePeriod.RotationCount.Stride.pairMap (3 * q) q))) 2 h (3 * q)

/-- Proof: `TriplePeriod.RotationCount.Stride.Parity.three`. -/
def claim_three : Prop :=
  ∀ {n h q : ℕ} [NeZero n] [NeZero h], n = h * (3 * q) → 4 ≤ q → 4 ∣ q →
    ∃ d : ℕ, d % 6 = 2 ∧ (∃ w : ℕ, 3 * q ∣ (2 * w + 1) * d) ∧
      TriplePeriod.RotationCount.Stride.Profile
        (TriplePeriod.RotationCount.Stride.space n h
          (LinearMap.ker
            (TriplePeriod.RotationCount.Stride.Parity.tripleMap (3 * q) (q / 2) d))) 3 h (3 * q)

/-- Proof: `TriplePeriod.RotationCount.Stride.prescribed`. -/
def claim_plan : Prop :=
  ∀ {n h q c : ℕ}, n = h * (3 * q) → 0 < h →
    ((c = 1 ∧ q = 1) ∨ (c = 2 ∧ 2 ≤ q) ∨ (c = 3 ∧ 4 ≤ q ∧ 4 ∣ q)) →
    ∃ U : Submodule (ZMod 2) (ZMod n → ZMod 2),
      TriplePeriod.RotationCount.Stride.Profile U c h (3 * q)

/-- Proof: `TriplePeriod.RotationCount.Stride.tower`. -/
def claim_tower : Prop :=
  ∀ a b c : ℕ, (c = 2 ∨ c = 3) → c - 1 ≤ b → b ≤ a →
    ∃ U : Submodule (ZMod 2) (ZMod (3 * 2 ^ a) → ZMod 2),
      TriplePeriod.RotationCount.Stride.Profile U c (2 ^ (a - b)) (3 * 2 ^ b)

/-- Proof: `TriplePeriod.RotationCount.Stride.counted`. -/
def claim_counted : Prop :=
  ∀ {n d m : ℕ} [NeZero d] (e : n = d * m) (S : Finset (Fin n)),
    TriplePeriod.Classes.Whole (TriplePeriod.RotationCount.Stride.chart e) S =
      TriplePeriod.RotationCount.Stride.complete d S

/-- Proof: `TriplePeriod.RotationCount.Stride.upgrade`. -/
def claim_upgrade : Prop :=
  ∀ {n d m c : ℕ} [NeZero d], n = d * m → 2 ≤ m →
    ∀ {U : Submodule (ZMod 2) (ZMod n → ZMod 2)},
      TriplePeriod.RotationCount.Stride.Profile U c d m →
      TriplePeriod.RotationCount.Stride.LossProfile U c d m

/-- Proof: `TriplePeriod.three_times_power`. -/
def claim_rotations : Prop :=
  ∀ a : ℕ,
    (∀ U : Submodule (ZMod 2) (ZMod (3 * 2 ^ a) → ZMod 2),
      (∀ x : ZMod (3 * 2 ^ a) → ZMod 2,
        ∃ j : ℕ, j < 3 * 2 ^ a ∧ ∃ u ∈ U,
          ∀ i : ZMod (3 * 2 ^ a), x i = u (i - (j : ZMod (3 * 2 ^ a)))) →
      3 * 2 ^ a ≤ Module.finrank (ZMod 2) U + min (2 ^ a) 3) ∧
    (∃ U : Submodule (ZMod 2) (ZMod (3 * 2 ^ a) → ZMod 2),
      (∀ x : ZMod (3 * 2 ^ a) → ZMod 2,
        ∃ j : ℕ, j < 3 * 2 ^ a ∧ ∃ u ∈ U,
          ∀ i : ZMod (3 * 2 ^ a), x i = u (i - (j : ZMod (3 * 2 ^ a)))) ∧
      Module.finrank (ZMod 2) U + min (2 ^ a) 3 = 3 * 2 ^ a)

/-- Proof: `TriplePeriod.target`. -/
def claim_original : Prop :=
  ∀ a : ℕ,
    (∀ U : Submodule (ZMod 2) (ZMod (3 * 2 ^ a) → ZMod 2),
      (∀ x : ZMod (3 * 2 ^ a) → ZMod 2,
        ∃ s : ℕ, (fun i : ZMod (3 * 2 ^ a) => x (i + (s : ZMod (3 * 2 ^ a)))) ∈ U) →
      3 * 2 ^ a ≤ Module.finrank (ZMod 2) U + min (2 ^ a) 3) ∧
    (∃ U : Submodule (ZMod 2) (ZMod (3 * 2 ^ a) → ZMod 2),
      (∀ x : ZMod (3 * 2 ^ a) → ZMod 2,
        ∃ s : ℕ, (fun i : ZMod (3 * 2 ^ a) => x (i + (s : ZMod (3 * 2 ^ a)))) ∈ U) ∧
      Module.finrank (ZMod 2) U + min (2 ^ a) 3 = 3 * 2 ^ a)

/-- Proof: `TriplePeriod.rotated_iff`. -/
def claim_rotation_iff : Prop :=
  ∀ {n : ℕ} [NeZero n] (U : Submodule (ZMod 2) (ZMod n → ZMod 2)),
    (∀ x : ZMod n → ZMod 2, ∃ j : ℕ, j < n ∧ ∃ u ∈ U,
      ∀ i : ZMod n, x i = u (i - (j : ZMod n))) ↔
    (∀ x : ZMod n → ZMod 2, ∃ s : ℕ, (fun i : ZMod n => x (i + (s : ZMod n))) ∈ U)

/-- Proof: `TriplePeriod.upper`. -/
def claim_upper : Prop :=
  ∀ {n M : ℕ} [NeZero n], TriplePeriod.Period n M →
    ∀ U : Submodule (ZMod 2) (ZMod n → ZMod 2),
      (∀ x : ZMod n → ZMod 2, ∃ s : ℕ, (fun i : ZMod n => x (i + (s : ZMod n))) ∈ U) →
      n ≤ Module.finrank (ZMod 2) U + min M 3

/-- Proof: `TriplePeriod.attained`. -/
def claim_witness : Prop :=
  ∀ a : ℕ, ∃ U : Submodule (ZMod 2) (ZMod (3 * 2 ^ a) → ZMod 2),
    (∀ x : ZMod (3 * 2 ^ a) → ZMod 2,
      ∃ s : ℕ, (fun i : ZMod (3 * 2 ^ a) => x (i + (s : ZMod (3 * 2 ^ a)))) ∈ U) ∧
    Module.finrank (ZMod 2) U + min (2 ^ a) 3 = 3 * 2 ^ a

/-- Proof: `TriplePeriod.periodPow`. -/
def claim_period : Prop :=
  ∀ a : ℕ, TriplePeriod.Period (3 * 2 ^ a) (2 ^ a)

/-- Proof: `TriplePeriod.diffPow`. -/
def claim_difference : Prop :=
  ∀ {n : ℕ} (a : ℕ) (x : ZMod n → ZMod 2),
    (TriplePeriod.D n ^ (2 ^ a)) x =
      (fun i : ZMod n => x (i + ((3 * 2 ^ a : ℕ) : ZMod n)) + x i)

/-- Proof: `TriplePeriod.lastIndex`. -/
def claim_height : Prop :=
  ∀ {n M : ℕ}, TriplePeriod.Period n M →
    ∀ f : (ZMod n → ZMod 2) →ₗ[ZMod 2] ZMod 2, f ≠ 0 →
      ∃ r : ℕ, r < M ∧ (∃ z : ZMod n → ZMod 2, f ((TriplePeriod.D n ^ r) z) ≠ 0) ∧
        ∀ s : ℕ, r < s → ∀ z : ZMod n → ZMod 2, f ((TriplePeriod.D n ^ s) z) = 0

/-- Proof: `TriplePeriod.period3`. -/
def claim_phase_period : Prop :=
  ∀ {n r : ℕ} {f : (ZMod n → ZMod 2) →ₗ[ZMod 2] ZMod 2},
    (∀ x : ZMod n → ZMod 2, f ((TriplePeriod.D n ^ (r + 1)) x) = 0) →
    ∀ s : ℕ, f (TriplePeriod.probe n r s) = f (TriplePeriod.probe n r (s % 3))

/-- Proof: `TriplePeriod.findHead`. -/
def claim_phase : Prop :=
  ∀ {n M : ℕ} [NeZero n], TriplePeriod.Period n M →
    ∀ {U : Submodule (ZMod 2) (ZMod n → ZMod 2)},
      (∀ x : ZMod n → ZMod 2, ∃ s : ℕ, (fun i : ZMod n => x (i + (s : ZMod n))) ∈ U) →
      ∀ {f : (ZMod n → ZMod 2) →ₗ[ZMod 2] ZMod 2},
        f ∈ U.dualAnnihilator → f ≠ 0 → ∃ r i : ℕ, r < M ∧ TriplePeriod.Head f r i

/-- Proof: `TriplePeriod.same_phase`. -/
def claim_same_phase : Prop :=
  ∀ {n r i k : ℕ} {f g : (ZMod n → ZMod 2) →ₗ[ZMod 2] ZMod 2}
      {U : Submodule (ZMod 2) (ZMod n → ZMod 2)},
    (∀ x : ZMod n → ZMod 2, ∃ s : ℕ, (fun j : ZMod n => x (j + (s : ZMod n))) ∈ U) →
    f ∈ U.dualAnnihilator → g ∈ U.dualAnnihilator →
    TriplePeriod.Head f r i → TriplePeriod.Head g r k → i = k

/-- Proof: `TriplePeriod.no_collision`. -/
def claim_collision : Prop :=
  ∀ {n r b i : ℕ} {f g : (ZMod n → ZMod 2) →ₗ[ZMod 2] ZMod 2}
      {U : Submodule (ZMod 2) (ZMod n → ZMod 2)},
    (∀ x : ZMod n → ZMod 2, ∃ s : ℕ, (fun j : ZMod n => x (j + (s : ZMod n))) ∈ U) →
    f ∈ U.dualAnnihilator → g ∈ U.dualAnnihilator →
    TriplePeriod.Head f r i → TriplePeriod.Head g b i → b < r → False

end RefereeStatement
