module

public import Mathlib.Algebra.Order.UpperLower
public import Mathlib.Data.ZMod.Basic

/-!
# The gap-vertex number of generalized Petersen graphs

A gap labelling assigns each vertex a label from a palette of size `q`.
The largest and smallest neighbour labels determine its gap. Adjacent
vertices must have different gaps. The assigned labels themselves need
not be different on adjacent vertices.
-/

@[expose] public section

namespace Petersen016

/-- A vertex of `P(n,k)` has its index in the cyclic group and a rim flag.
`false` selects the outer rim and `true` selects the inner rim. -/
abbrev Vertex (n : ℕ) := ZMod n × Bool

/-- A rim step is 1 on the outer rim and `k` on the inner rim. -/
def rimStep {n : ℕ} (k : ℕ) (inner : Bool) : ZMod n :=
  if inner then k else 1

/-- Edges follow either signed rim step, or join opposite rims at equal indices. -/
def adjacent {n : ℕ} (k : ℕ) (v u : Vertex n) : Prop :=
  if v.2 = u.2 then
    v.1 ≠ u.1 ∧ (u.1 = v.1 - rimStep k v.2 ∨ u.1 = v.1 + rimStep k v.2)
  else u.1 = v.1

/-- The largest neighbour-label difference is attained by a pair of neighbours.
Natural subtraction over all ordered pairs yields maximum minus minimum. -/
def neighbourGap {n : ℕ} (k : ℕ) (label : Vertex n → ℕ) (v : Vertex n) (d : ℕ) : Prop :=
  (∃ x y, adjacent k v x ∧ adjacent k v y ∧ d = label x - label y) ∧
  ∀ x y, adjacent k v x → adjacent k v y → label x - label y ≤ d

/-- Existence of labels from `0, ..., q-1` whose gaps distinguish adjacent vertices. -/
def admits (n k q : ℕ) : Prop :=
  ∃ l : Vertex n → Fin q, ∃ gaps : Vertex n → ℕ,
    (∀ v, neighbourGap k (fun u => (l u).val) v (gaps v)) ∧
      ∀ u v, adjacent k u v → gaps u ≠ gaps v

/-- The minimum is 4 for the triangular prism and the graph `P(6,2)`,
2 for the remaining bipartite generalized Petersen graphs, and 3 otherwise. -/
theorem gap_number {n k : ℕ} (hk : 0 < k) (hn : 2*k < n) :
    IsLeast {q : ℕ | admits n k q}
      (if (n,k) = (3,1) ∨ (n,k) = (6,2) then 4 else if Even n ∧ Odd k then 2 else 3) :=
  by sorry

end Petersen016
