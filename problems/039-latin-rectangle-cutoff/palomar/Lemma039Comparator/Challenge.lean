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
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Choose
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
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.GCongr
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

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

section
open Finset
noncomputable section
namespace LatinPhase

/-- The m by m grid with coordinates starting at zero. -/
def box (m : ℕ) : Finset (ℕ × ℕ) := range m ×ˢ range m
/-- The greatest common divisor of both coordinates and the modulus m. -/
def content (m : ℕ) (b : ℕ × ℕ) := (b.1.gcd b.2).gcd m
/-- Grid points of content one. -/
def prim (m : ℕ) := (box m).filter fun b => content m b = 1
/-- The number of primitive grid points, the second Jordan totient for m > 0. -/
def B (m : ℕ) := (prim m).card

end LatinPhase
end
end

/-- Theorem 1. For a > 0, uniform positive cubic lower and upper bounds, with an attaining
rectangle, hold for every sufficiently large n and all heights 2 ≤ k ≤ an if and only if a <
6/π². -/
theorem Lemma039Comparator.cutoff_uniform_order_iff :
  ∀ {a : ℝ}, 0 < a →
          ((∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
            ∀ k : ℕ, 2 ≤ k → (k : ℝ) ≤ a * n →
            (∀ L : LatinRectangle.Rectangle k n, c * (n : ℝ)^3 ≤ (LatinRectangle.imbalance L : ℝ)) ∧
            ∃ X : LatinRectangle.Rectangle k n, (LatinRectangle.imbalance X : ℝ) ≤ C * (n : ℝ)^3 ∧
            ∀ L : LatinRectangle.Rectangle k n,
              LatinRectangle.imbalance X ≤ LatinRectangle.imbalance L)
            ↔ a < (6 / Real.pi ^ 2)) :=
  by sorry

/-- Theorem 1, lower bound alone. For a > 0, every rectangle with 2 ≤ k ≤ an has a uniform positive
cubic lower bound for all sufficiently large n if and only if a < 6/π². -/
theorem Lemma039Comparator.cutoff_lower_threshold :
  open Filter in ∀ {a : ℝ}, 0 < a →
          ((∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 2 ≤ k →
          (k : ℝ) ≤ a * n → ∀ L : LatinRectangle.Rectangle k n,
          c * (n : ℝ)^3 ≤ (LatinRectangle.imbalance L : ℝ)) ↔ a < (6 / Real.pi ^ 2)) :=
  by sorry

/-- Theorem 2. For 6/π² ≤ a < 1 there are increasing common heights k and widths s = ⌈k/a⌉ and t =
⌊k/a⌋ with k = ⌊as⌋ = ⌈at⌉. Both rectangles have imbalance divided by the cube of their width
at most 1/(j+1) at index j. Both ratios k/s and k/t approach a. If a > 6/π², a single constant
bounds n times the 256th power of the normalized score along both width sequences. At equality
only the convergence estimate is required. -/
theorem Lemma039Comparator.subsequence :
  open Filter Finset LatinPhase LatinRectangle in open scoped Topology in ∀ a
    : ℝ, (6/Real.pi^2) ≤ a → a < 1 → ∃ K : ℝ, 0 < K ∧ ∃ k s t : ℕ → ℕ, ∃ (F : ∀ j, Rectangle (k j)
    (s j)) (C : ∀ j, Rectangle (k j) (t j)), StrictMono k ∧ StrictMono s ∧ StrictMono t ∧ (∀ j, 2 ≤
    k j ∧ k j < t j ∧ t j ≤ s j ∧ s j ≤ t j+1 ∧ s j < k (j+1) ∧ s j = ⌈(k j:ℝ)/a⌉₊ ∧ t j = ⌊(k
    j:ℝ)/a⌋₊ ∧ ⌊a*(s j:ℝ)⌋₊ = k j ∧ ⌈a*(t j:ℝ)⌉₊ = k j ∧ (((∑ x : Fin (s j), ∑ y : Fin (s j), if x <
    y then |(∑ i : Fin (k j), |(((F j).pos i x).val:ℚ) - ((F j).pos i y).val|) - ((k j):ℚ)*(((s
    j):ℚ)+1)/3| else 0 : ℚ):ℝ)/((s j):ℝ)^3) ≤ 1/((j:ℝ)+1) ∧ (((∑ x : Fin (t j), ∑ y : Fin (t j), if
    x < y then |(∑ i : Fin (k j), |(((C j).pos i x).val:ℚ) - ((C j).pos i y).val|) - ((k j):ℚ)*(((t
    j):ℚ)+1)/3| else 0 : ℚ):ℝ)/((t j):ℝ)^3) ≤ 1/((j:ℝ)+1) ∧ ((6/Real.pi^2) < a → (s j:ℝ)*(((∑ x :
    Fin (s j), ∑ y : Fin (s j), if x < y then |(∑ i : Fin (k j), |(((F j).pos i x).val:ℚ) - ((F
    j).pos i y).val|) - ((k j):ℚ)*(((s j):ℚ)+1)/3| else 0 : ℚ):ℝ)/((s j):ℝ)^3)^256 ≤ K ∧ (t
    j:ℝ)*(((∑ x : Fin (t j), ∑ y : Fin (t j), if x < y then |(∑ i : Fin (k j), |(((C j).pos i
    x).val:ℚ) - ((C j).pos i y).val|) - ((k j):ℚ)*(((t j):ℚ)+1)/3| else 0 : ℚ):ℝ)/((t j):ℝ)^3)^256 ≤
    K)) ∧ Tendsto k atTop atTop ∧ Tendsto s atTop atTop ∧ Tendsto t atTop atTop ∧ Tendsto (fun j =>
    (k j:ℝ)/s j) atTop (𝓝 a) ∧ Tendsto (fun j => (k j:ℝ)/t j) atTop (𝓝 a) ∧ Tendsto (fun j => (((∑ x
    : Fin (s j), ∑ y : Fin (s j), if x < y then |(∑ i : Fin (k j), |(((F j).pos i x).val:ℚ) - ((F
    j).pos i y).val|) - ((k j):ℚ)*(((s j):ℚ)+1)/3| else 0 : ℚ):ℝ)/((s j):ℝ)^3)) atTop (𝓝 0) ∧
    Tendsto (fun j => (((∑ x : Fin (t j), ∑ y : Fin (t j), if x < y then |(∑ i : Fin (k j), |(((C
    j).pos i x).val:ℚ) - ((C j).pos i y).val|) - ((k j):ℚ)*(((t j):ℚ)+1)/3| else 0 : ℚ):ℝ)/((t
    j):ℝ)^3)) atTop (𝓝 0) :=
  by sorry

/-- Theorem 2, upper bounds and nonnegativity. For 1/2 ≤ a < 1 the two lower limits of the minimum
imbalance divided by n³, at heights ⌊an⌋ and ⌈an⌉, are between zero and (2/3) max(6/π² − a, 0).
In particular both vanish at and above 6/π² in this range. -/
theorem Lemma039Comparator.bounds :
  open Filter Finset LatinPhase LatinRectangle in open scoped Topology in ∀ a
    : ℝ, 1/2 ≤ a → a < 1 → let z := (2/3)*max ((6/Real.pi^2)-a) 0; (0 ≤ (liminf (fun n : ℕ => (sInf
    (Set.range (fun L : Rectangle (⌊a*(n:ℝ)⌋₊) n => (LatinRectangle.imbalance L:ℝ)))/(n:ℝ)^3))
    atTop) ∧ (liminf (fun n : ℕ => (sInf (Set.range (fun L : Rectangle (⌊a*(n:ℝ)⌋₊) n =>
    (LatinRectangle.imbalance L:ℝ)))/(n:ℝ)^3)) atTop) ≤ z) ∧ (0 ≤ (liminf (fun n : ℕ => (sInf
    (Set.range (fun L : Rectangle (⌈a*(n:ℝ)⌉₊) n => (LatinRectangle.imbalance L:ℝ)))/(n:ℝ)^3))
    atTop) ∧ (liminf (fun n : ℕ => (sInf (Set.range (fun L : Rectangle (⌈a*(n:ℝ)⌉₊) n =>
    (LatinRectangle.imbalance L:ℝ)))/(n:ℝ)^3)) atTop) ≤ z) :=
  by sorry

/-- Theorem 3, existence of fixed parameters. For natural numbers 0 < u < v with u/v > 6/π² choose
m arbitrarily large and C before the tolerance. For every tolerance ε > 0, all sufficiently
large primes p give a rectangle with normalized score below ε at height B(m)(p−1)/2 and width
C(p−1)/2. Both height roundings are exact. -/
theorem Lemma039Comparator.cutoff_fixed_ray :
  open LatinRectangle LatinPhase in ∀ {u v : ℕ}, 0 < u → u < v → 6 / Real.pi ^ 2 < (u : ℝ) / v → ∀ M
    : ℕ, ∃ m C : ℕ, 2 ≤ m ∧ M ≤ m ∧ u^2 ∣ m ∧ B m < C ∧ C < m^2 ∧ B m * v = C * u ∧ ∀ ε : ℝ, 0 < ε →
    ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime → let k := B m * ((p-1)/2); let n := C * ((p-1)/2); 5 ≤ p ∧ 2
    ≤ k ∧ k < n ∧ (p-1)/2 ≤ k ∧ k*v = n*u ∧ (k : ℝ) / n = (u : ℝ) / v ∧ ⌊(u : ℝ)/v*n⌋₊ = k ∧ ⌈(u :
    ℝ)/v*n⌉₊ = k ∧ ∃ L : Rectangle k n, ((∑ x : Fin n, ∑ y : Fin n, if x < y then
   |(∑ i : Fin k, |((L.pos i x).val : ℚ) - (L.pos i y).val|) - k * ((n : ℚ) + 1) / 3| else 0 : ℚ) :
    ℝ) / (n : ℝ)^3 < ε :=
  by sorry
