module

public import Latin010.Problem010

@[expose] public section

namespace Latin010Comparator

/-- Row i puts symbol u in column p i u. Add its distance from v over the
rows, then sum absolute deviations from the target over unordered pairs. -/
def imbalance {k n : ℕ} (p : Fin k → Equiv.Perm (Fin n)) : ℚ :=
  ∑ u : Fin n, ∑ v : Fin n, if u < v then
    |(∑ i : Fin k, |((p i u).val : ℚ) - (p i v).val|) - k * ((n : ℚ) + 1) / 3|
  else 0

/-- Every symbol occupies distinct columns across rows. For any positive
number of rows, this gives the finite lower bound of Paper 010. -/
theorem finite_lower_bound {k n : ℕ} (hk : 0 < k) (p : Fin k → Equiv.Perm (Fin n))
    (distinct : ∀ u, Function.Injective (fun i => p i u)) :
    (n : ℚ)^3 - n - 2 * k * n * ((n : ℚ) + 1) ≤ 12 * imbalance p :=
  LatinRectangle.finite_lower_bound hk ⟨p, distinct⟩

/-- One threshold works for all Latin rectangles of the given positive
height and every width beyond the threshold. -/
theorem asymptotic_lower_bound (k : ℕ) (hk : 0 < k) (ε : ℚ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : Fin k → Equiv.Perm (Fin n),
      (∀ u, Function.Injective (fun i => p i u)) →
      (1/12 - ε) * (n : ℚ)^3 ≤ imbalance p :=
  by
    obtain ⟨N, hN⟩ := LatinRectangle.asymptotic_lower_bound k hk ε hε
    exact ⟨N, fun n hn p h => hN n hn ⟨p, h⟩⟩

end Latin010Comparator
