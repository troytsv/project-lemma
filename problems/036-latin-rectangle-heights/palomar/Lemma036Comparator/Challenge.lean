module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-! Positions of symbols in a Latin rectangle and its Li–Ganesh unordered-pair imbalance. -/
open scoped BigOperators
namespace LatinRectangle

/-- A k by n Latin rectangle in position coordinates. Each row gives a bijection from symbols to
columns. The positions of any one symbol in distinct rows are distinct. -/
structure Rectangle (k n : ℕ) where
  pos : Fin k → Equiv.Perm (Fin n)
  distinctColumns : ∀ u, Function.Injective (fun i => pos i u)

/-- Total distance of two symbols. Add their absolute column differences over the k rows. -/
def distance {k n} (L : Rectangle k n) (u v : Fin n) : ℚ :=
  ∑ i, |((L.pos i u).val : ℚ) - (L.pos i v).val|

/-- The reference value k(n+1)/3, the mean distance over unordered pairs for n ≥ 2. -/
def center (k n : ℕ) : ℚ := k * ((n : ℚ) + 1) / 3

/-- Total absolute deviation of the distances from the reference value. Count each pair of distinct
symbols exactly once, in increasing order. -/
def imbalance {k n} (L : Rectangle k n) : ℚ :=
  ∑ u, ∑ v, if u < v then |distance L u v - center k n| else 0

end LatinRectangle

/-- Theorem 1. For 0 < a < 6/π², n ≥ max(9, ⌈3/a⌉) and 2 ≤ k ≤ an, every Latin rectangle has
imbalance at least (6/π² − a)n³/12. A minimizing rectangle exists with imbalance at most 2^54
n³. -/
theorem Lemma036Comparator.cubic_constants :
  ∀ {n k : ℕ} {a : ℝ}, 0 < a → a < (6 / Real.pi^2) → max 9 ⌈3/a⌉₊ ≤ n → 2 ≤ k → (k:ℝ) ≤ a*n → (∀ R :
    LatinRectangle.Rectangle k n, ((6 / Real.pi^2)-a)/12*(n:ℝ)^3 ≤ ((LatinRectangle.imbalance R : ℚ)
    : ℝ)) ∧ ∃ B : LatinRectangle.Rectangle k n, ((LatinRectangle.imbalance B : ℚ) : ℝ) ≤
    2^54*(n:ℝ)^3 ∧ ∀ R : LatinRectangle.Rectangle k n, LatinRectangle.imbalance B ≤
    LatinRectangle.imbalance R :=
  by sorry

/-- Proposition 4. For natural k, n, q with k, q ≥ 2 and qk ≤ (q−1)(n−1), there are Latin entry
rows with imbalance at most 2^46 q^4 n³. An entry row sends a column to a symbol. Its inverse
gives positions. -/
theorem Lemma036Comparator.broad_entries :
  ∀ k n q : ℕ, 2 ≤ k → 2 ≤ q → q*k ≤ (q-1)*(n-1) → ∃ A : (Fin k → Equiv.Perm (Fin n)), (∀ j,
    Function.Injective (fun i => A i j)) ∧ (∑ x, ∑ y, if x < y then |(∑ i : Fin k, |(((A i).symm
    x).val:ℚ) - (((A i).symm y).val:ℚ)|) - k*((n:ℚ)+1)/3| else 0) ≤ 2^46*(q:ℚ)^4*(n:ℚ)^3 :=
  by sorry

/-- Theorem 2. For each fixed k ≥ 2 the Latin minimum divided by n³ converges to c in [1/12, 38].
The infimum defining c uses every N ≥ 1 and all k-tuples P of position permutations, without
the column condition. Its objective includes k/N. For n ≥ k, f(n) is attained by Latin entry
rows and lies between c − k/n and c + k/(2√n) + 2k(k+1)/n. The last comparison uses any Latin
width N ≥ k. -/
theorem Lemma036Comparator.median_fixed_height :
  ∀ k : ℕ, 2 ≤ k → ∃ c : ℝ, 1 / 12 ≤ c ∧ c ≤ 38 ∧ IsGLB {x : ℝ | ∃ N : ℕ, 0 < N ∧ ∃ P : Fin k →
    Equiv.Perm (Fin N), (((∑ u : Fin N, ∑ v : Fin N, if u < v then |(∑ i : Fin k, |((P i u).val : ℚ)
    - (P i v).val|) - k * ((N : ℚ) + 1) / 3| else 0) : ℚ) : ℝ) / (N : ℝ)^3 + (k : ℝ) / (N : ℝ) = x}
    c ∧ ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop (nhds c) ∧ ∀ n : ℕ, k ≤ n → (∃ B : (Fin k →
    Equiv.Perm (Fin n)), (∀ j : Fin n, Function.Injective (fun i => B i j)) ∧ (∀ L : (Fin k →
    Equiv.Perm (Fin n)), (∀ j : Fin n, Function.Injective (fun i => L i j)) → (∑ x : Fin n, ∑ y :
    Fin n, if x < y then |(∑ i : Fin k, |(((B i).symm x).val : ℚ) - ((B i).symm y).val|) - k * ((n :
    ℚ) + 1) / 3| else 0) ≤ (∑ x : Fin n, ∑ y : Fin n, if x < y then |(∑ i : Fin k, |(((L i).symm
    x).val : ℚ) - ((L i).symm y).val|) - k * ((n : ℚ) + 1) / 3| else 0)) ∧ (((∑ x : Fin n, ∑ y : Fin
    n, if x < y then |(∑ i : Fin k, |(((B i).symm x).val : ℚ) - ((B i).symm y).val|) - k * ((n : ℚ)
    + 1) / 3| else 0) : ℚ) : ℝ) / (n : ℝ)^3 = f n) ∧ c - (k : ℝ) / (n : ℝ) ≤ f n ∧ f n ≤ c + (k : ℝ)
    / (2 * Real.sqrt (n : ℝ)) + (k : ℝ) * (2 * (k : ℝ) + 2) / (n : ℝ) ∧ ∀ N : ℕ, k ≤ N → f n ≤ f N +
    (k : ℝ) / (N : ℝ) + (k : ℝ) / (2 * Real.sqrt (n : ℝ)) + (k : ℝ) * (2 * (k : ℝ) + 2) / (n : ℝ) :=
  by sorry
