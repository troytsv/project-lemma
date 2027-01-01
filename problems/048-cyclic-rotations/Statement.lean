import TripleExact

/-!
# Problem 048 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

Model definitions are in the imports above.
-/

set_option warningAsError true

namespace RefereeStatement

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
