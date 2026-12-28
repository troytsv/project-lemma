module

public import Lemma039.Classes

@[expose] public section

/-! Positions of symbols in a Latin rectangle and its Li–Ganesh unordered-pair imbalance. -/
open scoped BigOperators
namespace LatinRectangle

structure Rectangle (k n : ℕ) where
  pos : Fin k → Equiv.Perm (Fin n)
  distinctColumns : ∀ u, Function.Injective (fun i => pos i u)

def distance {k n} (L : Rectangle k n) (u v : Fin n) : ℚ :=
  ∑ i, |((L.pos i u).val : ℚ) - (L.pos i v).val|

def center (k n : ℕ) : ℚ := k * ((n : ℚ) + 1) / 3

def imbalance {k n} (L : Rectangle k n) : ℚ :=
  ∑ u, ∑ v, if u < v then |distance L u v - center k n| else 0

end LatinRectangle
