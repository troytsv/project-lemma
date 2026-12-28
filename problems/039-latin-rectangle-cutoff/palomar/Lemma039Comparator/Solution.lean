module

public import Lemma039.JointResult
public import Lemma039.JointRays
public import Lemma039.LatinRoundRay

@[expose] public section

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
  @LatinCutoff.uniform_order_iff

/-- Theorem 1, lower bound alone. For a > 0, every rectangle with 2 ≤ k ≤ an has a uniform positive
cubic lower bound for all sufficiently large n if and only if a < 6/π². -/
theorem Lemma039Comparator.cutoff_lower_threshold :
  open Filter in ∀ {a : ℝ}, 0 < a →
          ((∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 2 ≤ k →
          (k : ℝ) ≤ a * n → ∀ L : LatinRectangle.Rectangle k n,
          c * (n : ℝ)^3 ≤ (LatinRectangle.imbalance L : ℝ)) ↔ a < (6 / Real.pi ^ 2)) :=
  @LatinCutoff.lower_threshold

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
  @LatinRound.subsequence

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
  @LatinRound.bounds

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
  @LatinCutoff.fixed_ray
