module

public import Lemma036.MedianLimit

@[expose] public section

/-- Theorem 1. For 0 < a < 6/π², n ≥ max(9, ⌈3/a⌉) and 2 ≤ k ≤ an, every Latin rectangle has
imbalance at least (6/π² − a)n³/12. A minimizing rectangle exists with imbalance at most 2^54
n³. -/
theorem Lemma036Comparator.cubic_constants :
  ∀ {n k : ℕ} {a : ℝ}, 0 < a → a < (6 / Real.pi^2) → max 9 ⌈3/a⌉₊ ≤ n → 2 ≤ k → (k:ℝ) ≤ a*n → (∀ R :
    LatinRectangle.Rectangle k n, ((6 / Real.pi^2)-a)/12*(n:ℝ)^3 ≤ ((LatinRectangle.imbalance R : ℚ)
    : ℝ)) ∧ ∃ B : LatinRectangle.Rectangle k n, ((LatinRectangle.imbalance B : ℚ) : ℝ) ≤
    2^54*(n:ℝ)^3 ∧ ∀ R : LatinRectangle.Rectangle k n, LatinRectangle.imbalance B ≤
    LatinRectangle.imbalance R :=
  @LatinFloor.cubic_constants

/-- Proposition 4. For natural k, n, q with k, q ≥ 2 and qk ≤ (q−1)(n−1), there are Latin entry
rows with imbalance at most 2^46 q^4 n³. An entry row sends a column to a symbol. Its inverse
gives positions. -/
theorem Lemma036Comparator.broad_entries :
  ∀ k n q : ℕ, 2 ≤ k → 2 ≤ q → q*k ≤ (q-1)*(n-1) → ∃ A : (Fin k → Equiv.Perm (Fin n)), (∀ j,
    Function.Injective (fun i => A i j)) ∧ (∑ x, ∑ y, if x < y then |(∑ i : Fin k, |(((A i).symm
    x).val:ℚ) - (((A i).symm y).val:ℚ)|) - k*((n:ℚ)+1)/3| else 0) ≤ 2^46*(q:ℚ)^4*(n:ℚ)^3 :=
  @LatinGrid.broad_entries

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
  @LatinLimit.fixed_twelfth
