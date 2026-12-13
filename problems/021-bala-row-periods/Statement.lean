import Equivalence
import LiftBridge
import BySpacing
import Four

/-!
# Problem 021 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

Model definitions are in the imports above.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `Checked.all`. -/
def claim_all : Prop :=
  Independent.all

/-- Proof: `Checked.pos`. -/
def claim_positive : Prop :=
  Independent.pos

/-- Proof: `Checked.triangle`. -/
def claim_triangular : Prop :=
  Independent.triangle

/-- Proof: `Checked.square`. -/
def claim_square : Prop :=
  Independent.square

/-- Proof: `Checked.sharp`. -/
def claim_sharp : Prop :=
  ∀ (t N : ℕ) (c : ℤ), 0 < t → 0 < N →
    0 < Independent.D t N c ∧
    (∀ n : ℕ, Independent.S t N c < n → Independent.spacedSum t c (n + Independent.D t N c) ≡
    Independent.spacedSum t c n [ZMOD (N : ℤ)]) ∧
    (∀ m e : ℕ, 0 < e → (∀ n : ℕ, m < n → Independent.spacedSum t c (n + e) ≡ Independent.spacedSum
    t c n [ZMOD (N : ℤ)]) → Independent.S t N c ≤ m ∧ Independent.D t N c ≤ e)

/-- Proof: `BalaLift.cancellation`. -/
def claim_five_lift : Prop :=
  Review021.ArchiveShape

/-- Proof: `Checked.five`. -/
def claim_local_five : Prop :=
  Independent.five

/-- Proof: `BalaPilot.triangular`. -/
def claim_triangular_five : Prop :=
  ∀ {p a : ℕ} [Fact p.Prime] [NeZero a]
      (c : ZMod (p ^ a)) (_hc : IsUnit c) (e : ℕ),
    (∀ n : ℕ, 1 ≤ n → n ≤ 5 →
      (∑ k ∈ Finset.range (n + e),
        c ^ (k * (k + 1) / 2) *
          ∏ j ∈ Finset.Ico (k + 1) (n + e), (c ^ j - 1)) =
      (∑ k ∈ Finset.range n,
        c ^ (k * (k + 1) / 2) *
          ∏ j ∈ Finset.Ico (k + 1) n, (c ^ j - 1))) →
    c ^ e = 1 ∧ c ^ (e * (e + 1) / 2) = 1

/-- Proof: `BalaPilot.square`. -/
def claim_square_five : Prop :=
  ∀ {p a : ℕ} [Fact p.Prime] [NeZero a]
      (c : ZMod (p ^ a)) (_hc : IsUnit c) (e : ℕ),
    (∀ n : ℕ, 1 ≤ n → n ≤ 5 →
      (∑ k ∈ Finset.range (n + e),
        c ^ (k ^ 2) *
          ∏ j ∈ Finset.Ico (k + 1) (n + e), (c ^ (2 * j) - 1)) =
      (∑ k ∈ Finset.range n,
        c ^ (k ^ 2) *
          ∏ j ∈ Finset.Ico (k + 1) n, (c ^ (2 * j) - 1))) →
    (c ^ (2 * e) = 1 ∧ c ^ (e ^ 2) = 1) ∨ (p ^ a = 5 ∧ c = 3)

/-- Proof: `Spectrum.physical`. -/
def claim_spectrum_physical : Prop :=
  open Finset in
  ∀ {p a : ℕ} [Fact p.Prime] [NeZero a], Odd p → ∀ (t m : ℕ) (c : ℤ), IsUnit (c : ZMod (p ^ a)) →
    ((∃ e : ℕ, 0 < e ∧ (∀ n : ℕ, m < n → (∑ k ∈ range (n + e), c ^ (k + t * k.choose 2) * ∏ j ∈ Ico
    (k + 1) (n + e), (c ^ (t * j) - 1)) ≡ (∑ k ∈ range (n), c ^ (k + t * k.choose 2) * ∏ j ∈ Ico (k
    + 1) (n), (c ^ (t * j) - 1)) [ZMOD ((p ^ a : ℕ) : ℤ)]) ∧ ¬ (∀ n : ℕ, m < n → (c ^ (t * (n + e))
    - 1 ≡ c ^ (t * n) - 1 [ZMOD ((p ^ a : ℕ) : ℤ)]) ∧ (c ^ ((n + e) + t * (n + e).choose 2) ≡ c ^ (n
    + t * n.choose 2) [ZMOD ((p ^ a : ℕ) : ℤ)]))) ↔ (∃ k : ℕ, let z : ℤ := (-4) ^ k; (t = 8 * k + 2
    ∧ (c ≡ -2 * z [ZMOD ((p ^ a : ℕ) : ℤ)]) ∧ ((p ^ a : ℕ) : ℤ) ∣ 2 * z ^ 2 + 2 * z + 1) ∨ (t = 8 *
    k + 6 ∧ (c ≡ 2 - 4 * z [ZMOD ((p ^ a : ℕ) : ℤ)]) ∧ ((p ^ a : ℕ) : ℤ) ∣ 8 * z ^ 2 - 4 * z + 1)))

/-- Proof: `Spectrum.shift_lengths`. -/
def claim_spectrum_shift_lengths : Prop :=
  open Finset in
  ∀ {p a : ℕ} [Fact p.Prime] [NeZero a], Odd p → ∀ (t : ℕ) (c : ℤ), IsUnit (c : ZMod (p ^ a)) → (∃ k
    : ℕ, let z : ℤ := (-4) ^ k; (t = 8 * k + 2 ∧ (c ≡ -2 * z [ZMOD ((p ^ a : ℕ) : ℤ)]) ∧ ((p ^ a :
    ℕ) : ℤ) ∣ 2 * z ^ 2 + 2 * z + 1) ∨ (t = 8 * k + 6 ∧ (c ≡ 2 - 4 * z [ZMOD ((p ^ a : ℕ) : ℤ)]) ∧
    ((p ^ a : ℕ) : ℤ) ∣ 8 * z ^ 2 - 4 * z + 1)) → let d := orderOf (-4 : ZMod (p ^ a)); Odd d ∧ 0 <
    d ∧ ∀ m e : ℕ, ((∀ n : ℕ, m < n → (∑ k ∈ range (n + e), c ^ (k + t * k.choose 2) * ∏ j ∈ Ico (k
    + 1) (n + e), (c ^ (t * j) - 1)) ≡ (∑ k ∈ range (n), c ^ (k + t * k.choose 2) * ∏ j ∈ Ico (k +
    1) (n), (c ^ (t * j) - 1)) [ZMOD ((p ^ a : ℕ) : ℤ)]) ↔ d ∣ e) ∧ ((∀ n : ℕ, m < n → (c ^ (t * (n
    + e)) - 1 ≡ c ^ (t * n) - 1 [ZMOD ((p ^ a : ℕ) : ℤ)]) ∧ (c ^ ((n + e) + t * (n + e).choose 2) ≡
    c ^ (n + t * n.choose 2) [ZMOD ((p ^ a : ℕ) : ℤ)])) ↔ 2 * d ∣ e)

/-- Proof: `Spectrum.tower`. -/
def claim_spectrum_tower : Prop :=
  open Finset in
  ∀ {p : ℕ} [Fact p.Prime], Odd p → ∀ (t : ℕ) (c : ℤ) (m n j : ℕ), ((IsUnit (c : ZMod p) ∧ ∃ e : ℕ,
    0 < e ∧ (∀ i : ℕ, m < i → (∑ k ∈ range (i + e), c ^ (k + t * k.choose 2) * ∏ v ∈ Ico (k + 1) (i
    + e), (c ^ (t * v) - 1)) ≡ (∑ k ∈ range i, c ^ (k + t * k.choose 2) * ∏ v ∈ Ico (k + 1) i, (c ^
    (t * v) - 1)) [ZMOD (p : ℤ)]) ∧ ¬ (∀ i : ℕ, m < i → (c ^ (t * (i + e)) - 1 ≡ c ^ (t * i) - 1
    [ZMOD (p : ℤ)]) ∧ (c ^ ((i + e) + t * (i + e).choose 2) ≡ c ^ (i + t * i.choose 2) [ZMOD (p :
    ℤ)]))) ↔ ∃ b : ℤ, (b ≡ c [ZMOD (p : ℤ)]) ∧ (IsUnit (b : ZMod (p ^ (j + 1))) ∧ ∃ e : ℕ, 0 < e ∧
    (∀ i : ℕ, n < i → (∑ k ∈ range (i + e), b ^ (k + (t * p ^ j) * k.choose 2) * ∏ v ∈ Ico (k + 1)
    (i + e), (b ^ ((t * p ^ j) * v) - 1)) ≡ (∑ k ∈ range i, b ^ (k + (t * p ^ j) * k.choose 2) * ∏ v
    ∈ Ico (k + 1) i, (b ^ ((t * p ^ j) * v) - 1)) [ZMOD ((p ^ (j + 1) : ℕ) : ℤ)]) ∧ ¬ (∀ i : ℕ, n <
    i → (b ^ ((t * p ^ j) * (i + e)) - 1 ≡ b ^ ((t * p ^ j) * i) - 1 [ZMOD ((p ^ (j + 1) : ℕ) : ℤ)])
    ∧ (b ^ ((i + e) + (t * p ^ j) * (i + e).choose 2) ≡ b ^ (i + (t * p ^ j) * i.choose 2) [ZMOD ((p
    ^ (j + 1) : ℕ) : ℤ)]))))

/-- Proof: `Spectrum.primeAt`. -/
def claim_spectrum_prime_at_conditional : Prop :=
  open Finset in
  ∀ t u : ℕ, (5 < u → Odd u → ∀ M : ℤ, (M = 2^u+1+2^((u+1)/2) ∨ M = 2^u+1-2^((u+1)/2)) → ∃ p : ℕ,
    p.Prime ∧ Odd p ∧ (p:ℤ) ∣ M ∧ orderOf (2 : ZMod p) = 4*u) → ((∃ p : ℕ, p.Prime ∧ Odd p ∧ 0 < u ∧
    ∃ c : ℤ, IsUnit (c : ZMod p) ∧ (∀ m e : ℕ, ((∀ n : ℕ, m < n → (∑ k ∈ range (n + e), c ^ (k + t *
    k.choose 2) * ∏ j ∈ Ico (k + 1) (n + e), (c ^ (t * j) - 1)) ≡ (∑ k ∈ range (n), c ^ (k + t *
    k.choose 2) * ∏ j ∈ Ico (k + 1) (n), (c ^ (t * j) - 1)) [ZMOD ((p : ℕ) : ℤ)]) ↔ u ∣ e) ∧ ((∀ n :
    ℕ, m < n → (c ^ (t * (n + e)) - 1 ≡ c ^ (t * n) - 1 [ZMOD ((p : ℕ) : ℤ)]) ∧ (c ^ ((n + e) + t *
    (n + e).choose 2) ≡ c ^ (n + t * n.choose 2) [ZMOD ((p : ℕ) : ℤ)])) ↔ 2 * u ∣ e))) ↔ (∃ q : ℕ,
    Odd q ∧ t = 2*(u*q)) ∧ Odd u ∧ u ≠ 3 ∧ u ≠ 5)

/-- Proof: `Spectrum.powerAt`. -/
def claim_spectrum_power_at_conditional : Prop :=
  open Finset in
  ∀ t u : ℕ, (5 < u → Odd u → ∀ M : ℤ, (M = 2^u+1+2^((u+1)/2) ∨ M = 2^u+1-2^((u+1)/2)) → ∃ p : ℕ,
    p.Prime ∧ Odd p ∧ (p:ℤ) ∣ M ∧ orderOf (2 : ZMod p) = 4*u) → ((∃ p a : ℕ, p.Prime ∧ Odd p ∧ 0 < a
    ∧ 0 < u ∧ ∃ c : ℤ, IsUnit (c : ZMod (p ^ a)) ∧ (∀ m e : ℕ, ((∀ n : ℕ, m < n → (∑ k ∈ range (n +
    e), c ^ (k + t * k.choose 2) * ∏ j ∈ Ico (k + 1) (n + e), (c ^ (t * j) - 1)) ≡ (∑ k ∈ range (n),
    c ^ (k + t * k.choose 2) * ∏ j ∈ Ico (k + 1) (n), (c ^ (t * j) - 1)) [ZMOD ((p ^ a : ℕ) : ℤ)]) ↔
    u ∣ e) ∧ ((∀ n : ℕ, m < n → (c ^ (t * (n + e)) - 1 ≡ c ^ (t * n) - 1 [ZMOD ((p ^ a : ℕ) : ℤ)]) ∧
    (c ^ ((n + e) + t * (n + e).choose 2) ≡ c ^ (n + t * n.choose 2) [ZMOD ((p ^ a : ℕ) : ℤ)])) ↔ 2
    * u ∣ e))) ↔ (∃ q : ℕ, Odd q ∧ t = 2*(u*q)) ∧ Odd u ∧ u ≠ 3)

/-- Proof: `Spectrum.criterion`. -/
def claim_spectrum_criterion : Prop :=
  open Finset in
  ∀ {p a u : ℕ} [Fact p.Prime] [NeZero a], Odd p → ((0 < u ∧ ∃ (t : ℕ) (c : ℤ), 0 < t ∧ IsUnit (c :
    ZMod (p^a)) ∧ (∀ m e : ℕ, ((∀ n : ℕ, m < n → (∑ k ∈ range (n + e), c ^ (k + t * k.choose 2) * ∏
    j ∈ Ico (k + 1) (n + e), (c ^ (t * j) - 1)) ≡ (∑ k ∈ range (n), c ^ (k + t * k.choose 2) * ∏ j ∈
    Ico (k + 1) (n), (c ^ (t * j) - 1)) [ZMOD ((p ^ a : ℕ) : ℤ)]) ↔ u ∣ e) ∧ ((∀ n : ℕ, m < n → (c ^
    (t * (n + e)) - 1 ≡ c ^ (t * n) - 1 [ZMOD ((p ^ a : ℕ) : ℤ)]) ∧ (c ^ ((n + e) + t * (n +
    e).choose 2) ≡ c ^ (n + t * n.choose 2) [ZMOD ((p ^ a : ℕ) : ℤ)])) ↔ 2 * u ∣ e))) ↔ Odd u ∧
    (↑(p^a : ℕ) : ℤ) ∣ (let z : ℤ := (-4)^(u/4); if u%4=1 then 2*z^2+2*z+1 else 8*z^2-4*z+1) ∧
    orderOf (-4:ZMod (p^a)) = u)

/-- Proof: `Spectrum.solutions`. -/
def claim_spectrum_solutions : Prop :=
  open Finset in
  ∀ {p a : ℕ} [Fact p.Prime] [NeZero a], Odd p → ∀ (t : ℕ) (c : ℤ), let u := orderOf (-4:ZMod
    (p^a)); ((∃ k : ℕ, let z : ℤ := (-4) ^ k; (t = 8 * k + 2 ∧ (c ≡ -2 * z [ZMOD ((p ^ a : ℕ) : ℤ)])
    ∧ ((p ^ a : ℕ) : ℤ) ∣ 2 * z ^ 2 + 2 * z + 1) ∨ (t = 8 * k + 6 ∧ (c ≡ 2 - 4 * z [ZMOD ((p ^ a :
    ℕ) : ℤ)]) ∧ ((p ^ a : ℕ) : ℤ) ∣ 8 * z ^ 2 - 4 * z + 1)) ↔ Odd u ∧ c ≡ (let z : ℤ := (-4)^(u/4);
    if u%4=1 then -2*z else 2-4*z) [ZMOD (↑(p^a : ℕ) : ℤ)] ∧ (↑(p^a : ℕ) : ℤ) ∣ (let z : ℤ :=
    (-4)^(u/4); if u%4=1 then 2*z^2+2*z+1 else 8*z^2-4*z+1) ∧ ∃ q, Odd q ∧ t=2*(u*q))

/-- Proof: `StrictRows.sharp`. -/
def claim_five_comparisons_sharp : Prop :=
  open Finset in
  IsUnit (39 : ZMod 79) ∧ IsUnit (58 : ZMod 79) ∧ (∀ n : ℕ, 1 ≤ n → n ≤ 4 → (∑ k ∈ range (n + 109),
    (58 : ZMod 79) ^ k * (39 : ZMod 79) ^ (k.choose 2) * ∏ j ∈ Ico (k + 1) (n + 109), ((39 : ZMod
    79) ^ j - 1)) = (∑ k ∈ range n, (58 : ZMod 79) ^ k * (39 : ZMod 79) ^ (k.choose 2) * ∏ j ∈ Ico
    (k + 1) n, ((39 : ZMod 79) ^ j - 1))) ∧ (∑ k ∈ range (5 + 109), (58 : ZMod 79) ^ k * (39 : ZMod
    79) ^ (k.choose 2) * ∏ j ∈ Ico (k + 1) (5 + 109), ((39 : ZMod 79) ^ j - 1)) ≠ (∑ k ∈ range 5,
    (58 : ZMod 79) ^ k * (39 : ZMod 79) ^ (k.choose 2) * ∏ j ∈ Ico (k + 1) 5, ((39 : ZMod 79) ^ j -
    1))

end RefereeStatement
