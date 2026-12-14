module

public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/- Exact Periods and Starting Rows for Bala Polynomials, Project Lemma 021.
   Rows start at 1. Spacings t = 1 and t = 2 give the finite triangular
   and square formulas of Peter Bala (OEIS A340880 and A340882), c = 1 + q. -/
namespace Bala021Comparator

noncomputable section
open scoped Classical
open Finset

/-- Row n of the integer polynomial sequence with spacing t and base c. -/
def row (t : ℕ) (c : ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ range n, c ^ (k + t * k.choose 2) *
    ∏ j ∈ Ico (k+1) n, (c ^ (t*j) - 1)

/-- Shift e preserves every output strictly after the m discarded rows. -/
def outputs (N t : ℕ) (c : ℤ) (m e : ℕ) : Prop :=
  ∀ n : ℕ, m < n → row t c (n+e) ≡ row t c n [ZMOD (N : ℤ)]

/-- Shift e preserves both the multiplier and the added term in the recurrence. -/
def coefficients (N t : ℕ) (c : ℤ) (m e : ℕ) : Prop :=
  ∀ n : ℕ, m < n →
    c ^ (t*(n+e)) - 1 ≡ c ^ (t*n) - 1 [ZMOD (N : ℤ)] ∧
    c ^ (n+e + t*(n+e).choose 2) ≡ c ^ (n + t*n.choose 2) [ZMOD (N : ℤ)]

/-- For each prime power, take the last nonzero test, with empty maximum 0. -/
def discarded (N t : ℕ) (c : ℤ) : ℕ :=
  N.primeFactors.sup fun p =>
    let a := N.factorization p
    let y : ZMod (p ^ a) := c
    if IsUnit y then 0
    else
      ((Icc 1 a).filter fun n =>
        (if t = 1 ∧ n = 1 then 2 * y
         else if t = 2 ∧ n = 2 then y ^ 5
         else y ^ (min (t*n) (n + t * n.choose 2))) ≠ 0).sup id

/-- Explicit local periods combined by least common multiple. -/
def period (N t : ℕ) (c : ℤ) : ℕ :=
  N.primeFactors.lcm fun p =>
    let y : ZMod (p ^ N.factorization p) := c
    let b := y ^ t
    if IsUnit y then
      if b = -1 ∧ y ^ 2 - 2 * y + 2 = 0 then orderOf (y - 2)
      else
        let j := orderOf b
        j * orderOf (y ^ j * b ^ (j.choose 2))
    else if (-1 : ZMod (p ^ N.factorization p)) = 1 then 1 else 2

/-- Theorem 1. Both the first possible start and every admissible shift. -/
theorem exact_period (N t : ℕ) (c : ℤ) (hN : 0 < N) (ht : 0 < t) :
    0 < period N t c ∧
    ∀ m e : ℕ, 0 < e →
      (outputs N t c m e ↔ discarded N t c ≤ m ∧ period N t c ∣ e) :=
  by sorry

/-- The same finite sum with an independent multiplier base b in place of c^t. -/
def localRow {R : Type} [CommRing R] (b c : R) (n : ℕ) : R :=
  ∑ k ∈ range n, c ^ k * b ^ (k.choose 2) * ∏ j ∈ Ico (k+1) n, (b ^ j - 1)

/-- Lemma 2. Five matching rows force a coefficient return or the geometric exception. -/
theorem five_comparisons {R : Type} [CommRing R] [IsLocalRing R] {b c : R}
    (hb : IsUnit b) (hc : IsUnit c) (e : ℕ)
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ 5 → localRow b c (i+e) = localRow b c i) :
    let w := c ^ e * b ^ (e.choose 2)
    (b ^ e = 1 ∧ w = 1) ∨
    (b ^ e = -1 ∧ b = -1 ∧ c ^ 2 - 2*c + 2 = 0 ∧ c * (1+w) = 2) :=
  by sorry

/-- Four comparisons fail for independent units. No restriction b = c^t here. -/
theorem four_insufficient :
    let b : ZMod 79 := 39
    let c : ZMod 79 := 58
    IsUnit b ∧ IsUnit c ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 4 → localRow b c (n+109) = localRow b c n) ∧
    localRow b c (5+109) ≠ localRow b c 5 :=
  by sorry

/-- Theorem 3. The output period is half the pair period at every power of five. -/
theorem powers_of_five (a : ℕ) (ha : 1 ≤ a) :
    let N : ℕ := 5 ^ a
    let d : ℕ := 5 ^ (a-1)
    let t := 2*d
    ∃ c : ℤ, c ≡ 3 [ZMOD 5] ∧ (N : ℤ) ∣ c^2 - 2*c + 2 ∧
      c^t ≡ -1 [ZMOD (N : ℤ)] ∧
      (∀ m e : ℕ, outputs N t c m e ↔ d ∣ e) ∧
      (∀ m e : ℕ, coefficients N t c m e ↔ 2*d ∣ e) :=
  by sorry

/-- A unit base with some positive output shift that fails on the pair. -/
def shorter (N t : ℕ) (c : ℤ) (m : ℕ) : Prop :=
  IsUnit (c : ZMod N) ∧ ∃ e : ℕ, 0 < e ∧ outputs N t c m e ∧ ¬ coefficients N t c m e

/-- Split t = 2u with u odd into u = 4k+1 and u = 4k+3. -/
def test (N t : ℕ) (c : ℤ) : Prop :=
  ∃ k : ℕ,
    let z : ℤ := (-4)^k
    (t = 8*k+2 ∧ c ≡ -2*z [ZMOD (N : ℤ)] ∧ (N : ℤ) ∣ 2*z^2+2*z+1) ∨
    (t = 8*k+6 ∧ c ≡ 2-4*z [ZMOD (N : ℤ)] ∧ (N : ℤ) ∣ 8*z^2-4*z+1)

variable {p a : ℕ} [Fact p.Prime] [NeZero a]

/-- Theorem 4. Criterion for shortening at an odd prime power. -/
theorem shortening (hp : Odd p) (t : ℕ) (c : ℤ) (m : ℕ) :
    shorter (p^a) t c m ↔ test (p^a) t c :=
  by sorry

/-- Theorem 4. The two exact periods in every case selected by the test. -/
theorem half_period (hp : Odd p) (t : ℕ) (c : ℤ) (h : test (p^a) t c) :
    let d := orderOf (-4 : ZMod (p^a))
    Odd d ∧ 0 < d ∧ ∀ m e : ℕ,
      (outputs (p^a) t c m e ↔ d ∣ e) ∧ (coefficients (p^a) t c m e ↔ 2*d ∣ e) :=
  by sorry

/-- Theorem 5. Lifting shortening to every higher power, and its converse. -/
theorem lifting (hp : Odd p) (t : ℕ) (c : ℤ) (m n j : ℕ) :
    shorter p t c m ↔
      ∃ b : ℤ, b ≡ c [ZMOD (p : ℤ)] ∧ shorter (p^(j+1)) (t*p^j) b n :=
  by sorry

/-- Theorem 5. Even different spacings must use the same residue for shortening. -/
theorem unique_residue (hp : Odd p) {s t m n : ℕ} {b c : ℤ}
    (hb : shorter (p^a) s b m) (hc : shorter (p^a) t c n) :
    b ≡ c [ZMOD (↑(p^a : ℕ) : ℤ)] :=
  by sorry

end
end Bala021Comparator
