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

namespace Independent

noncomputable section

open scoped Classical BigOperators

def S (t N : ℕ) (c : ℤ) : ℕ :=
  N.primeFactors.sup fun p =>
    let a := N.factorization p
    let y : ZMod (p ^ a) := c
    if IsUnit y then 0
    else
      ((Finset.Icc 1 a).filter fun n =>
        (if t = 1 ∧ n = 1 then 2 * y
         else if t = 2 ∧ n = 2 then y ^ 5
         else y ^ (min (t * n) (n + t * n.choose 2))) ≠ 0).sup id

def D (t N : ℕ) (c : ℤ) : ℕ :=
  N.primeFactors.lcm fun p =>
    let a := N.factorization p
    let y : ZMod (p ^ a) := c
    let b := y ^ t
    if IsUnit y then
      if b = -1 ∧ y ^ 2 - 2 * y + 2 = 0 then orderOf (y - 2)
      else orderOf b * orderOf (y ^ (orderOf b) * b ^ ((orderOf b).choose 2))
    else if (-1 : ZMod (p ^ a)) = 1 then 1 else 2

def spacedSum (t : ℕ) (c : ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, c ^ (k + t * k.choose 2) *
    ∏ j ∈ Finset.Ico (k + 1) n, (c ^ (t * j) - 1)

def triangleSum (q : ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, (1 + q) ^ (k * (k + 1) / 2) *
    ∏ j ∈ Finset.Ico (k + 1) n, ((1 + q) ^ j - 1)

def squareSum (q : ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, (1 + q) ^ (k ^ 2) *
    ∏ j ∈ Finset.Ico (k + 1) n, ((1 + q) ^ (2 * j) - 1)

def all : Prop :=
  ∀ (t N : ℕ) (c : ℤ) (m e : ℕ), 0 < t → 0 < N → 0 < e →
    ((∀ n : ℕ, m < n → spacedSum t c (n + e) ≡ spacedSum t c n [ZMOD (N : ℤ)]) ↔
      S t N c ≤ m ∧ D t N c ∣ e)

def pos : Prop :=
  ∀ (t N : ℕ) (c : ℤ), 0 < D t N c

def triangle : Prop :=
  ∀ (N : ℕ) (q : ℤ) (m e : ℕ), 0 < N → 0 < e →
    ((∀ n : ℕ, m < n → triangleSum q (n + e) ≡ triangleSum q n [ZMOD (N : ℤ)]) ↔
      S 1 N (1 + q) ≤ m ∧ D 1 N (1 + q) ∣ e)

def square : Prop :=
  ∀ (N : ℕ) (q : ℤ) (m e : ℕ), 0 < N → 0 < e →
    ((∀ n : ℕ, m < n → squareSum q (n + e) ≡ squareSum q n [ZMOD (N : ℤ)]) ↔
      S 2 N (1 + q) ≤ m ∧ D 2 N (1 + q) ∣ e)

def five : Prop :=
  ∀ {R : Type} [CommRing R] [IsLocalRing R] {b c : R},
    IsUnit b → IsUnit c → ∀ e : ℕ,
    let w := fun k : ℕ => c ^ k * b ^ (k.choose 2)
    let value := fun n : ℕ =>
      ∑ k ∈ Finset.range n, w k * ∏ j ∈ Finset.Ico (k + 1) n, (b ^ j - 1)
    (∀ i : ℕ, 1 ≤ i → i ≤ 5 → value (i + e) = value i) →
    (b ^ e = 1 ∧ w e = 1) ∨
      (b ^ e = -1 ∧ b = -1 ∧ c ^ 2 - 2 * c + 2 = 0 ∧ c * (1 + w e) = 2)

end

end Independent

open Finset
namespace Review021

def exponent (t k : ℕ) : ℕ := k + t * Nat.choose k 2

def original (c : ℤ) (t n : ℕ) : ℤ :=
  ∑ k ∈ range n, c ^ exponent t k * ∏ j ∈ Ico (k+1) n, (c ^ (t*j) - 1)

def signal (c : ℤ) (t n : ℕ) : ℤ × ℤ :=
  (c ^ (t*n) - 1, c ^ exponent t n)

def Claim : Prop :=
  ∀ a : ℕ, 1 ≤ a →
    let N : ℤ := 5 ^ a
    let d : ℕ := 5 ^ (a-1)
    let t := 2*d
    ∃ c : ℤ,
      Int.ModEq 5 c 3 ∧
      Int.ModEq N (c^2 - 2*c + 2) 0 ∧
      Int.ModEq N (c^t) (-1) ∧
      ∀ m e : ℕ, 0 < e →
        ((∀ n : ℕ, m < n → Int.ModEq N (original c t (n+e)) (original c t n)) ↔ d ∣ e) ∧
        ((∀ n : ℕ, m < n →
          Int.ModEq N (signal c t (n+e)).1 (signal c t n).1 ∧
          Int.ModEq N (signal c t (n+e)).2 (signal c t n).2) ↔ 2*d ∣ e)

def ArchiveShape : Prop :=
  ∀ a : ℕ, 1 ≤ a →
    ∃ c : ℤ,
    let N : ℤ := ((5^a : ℕ) : ℤ)
    let d : ℕ := 5 ^ (a-1)
    let t := 2*d
    Int.ModEq 5 c 3 ∧
    N ∣ c^2 - 2*c + 2 ∧
    Int.ModEq N (c^t) (-1) ∧
    (∀ m e : ℕ, (∀ n : ℕ, m < n → Int.ModEq N (original c t (n+e)) (original c t n)) ↔ d ∣ e) ∧
    (∀ m e : ℕ, (∀ n : ℕ, m < n →
      Int.ModEq N (signal c t (n+e)).1 (signal c t n).1 ∧
      Int.ModEq N (signal c t (n+e)).2 (signal c t n).2) ↔ t ∣ e)

end Review021
