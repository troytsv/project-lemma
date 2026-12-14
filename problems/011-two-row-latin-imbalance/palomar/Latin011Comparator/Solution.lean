module

public import Latin011.FullShortfall
public import Latin011.Interval011

@[expose] public section

namespace Latin011Comparator

/-- Row i puts symbol u in column p i u. Each pair u < v contributes
its absolute deviation from the two-row target, counted once. -/
def imbalance {n : ℕ} (p : Fin 2 → Equiv.Perm (Fin n)) : ℚ :=
  ∑ u : Fin n, ∑ v : Fin n, if u < v then
    |(∑ i : Fin 2, |((p i u).val : ℚ) - (p i v).val|) - 2 * ((n : ℚ) + 1) / 3|
  else 0

/-- Theorem 1 of Paper 011. The finite correction is on the left.
Every symbol must occupy distinct columns in the two rows. -/
theorem finite_lower (q : ℕ) (hq : 0 < q)
    (p : Fin 2 → Equiv.Perm (Fin (48*q)))
    (distinct : ∀ u, Function.Injective (fun i => p i u)) :
    let n : ℚ := (48*q : ℕ)
    (1047949 : ℚ)/9600000 ≤ imbalance p/n^3 + 2*(n+1)/(3*n^2) :=
  LatinFullKernel.full_shortfall_bound q hq ⟨p, distinct⟩

/-- The lower estimate at all sufficiently large multiples of 48. -/
theorem cofinal_lower (ε : ℚ) (hε : 0 < ε) :
    ∃ Q : ℕ, ∀ q ≥ Q, ∀ p : Fin 2 → Equiv.Perm (Fin (48*q)),
      (∀ u, Function.Injective (fun i => p i u)) →
      (1047949 : ℚ)/9600000 - ε ≤ imbalance p/((48*q : ℕ) : ℚ)^3 :=
  by
    obtain ⟨Q, hQ⟩ := LatinFullKernel.full_shortfall_eventual ε hε
    exact ⟨Q, fun q hq p h => hQ q hq ⟨p, h⟩⟩

/-- The construction from earlier editions applies to every width at least 20. -/
theorem finite_upper (n : ℕ) (hn : 20 ≤ n) :
    ∃ p : Fin 2 → Equiv.Perm (Fin n),
      (∀ u, Function.Injective (fun i => p i u)) ∧
      imbalance p ≤ (256/2187 : ℚ)*(n : ℚ)^3 + 53*(n : ℚ)^2 :=
  by
    obtain ⟨L, hL⟩ := LatinTail.upper_with_padding n hn
    exact ⟨L.pos, L.distinctColumns, hL⟩

end Latin011Comparator
