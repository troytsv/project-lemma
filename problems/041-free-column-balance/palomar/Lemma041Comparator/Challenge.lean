module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-! Project Lemma 041. The two costs in Theorem 1 use the same notion of a
legal test. The free columns form the left summand. Only the right summand
is tested for legality. Row indices distinguish even identical tests. -/

namespace FreeBalance.Binary
open Finset

/-- One bit per column. The summands index the free and remaining columns. -/
abbrev Row (F J : Type*) := F ⊕ J → Bool
/-- A suite of N tests, distinguished by row index even when their bits agree. -/
abbrev Table (N : ℕ) (F J : Type*) := Fin N → Row F J

variable {F J : Type*} {N M : ℕ}

/-- Every row is legal. Each required pair of bits must extend to a single
legal test, and every such pair is witnessed in a single row of the suite. -/
def Valid (P : (J → Bool) → Prop) (A : Table N F J) : Prop :=
  (∀ r, P (fun j => A r (.inr j))) ∧
  ∀ u v, u ≠ v → ∀ a b,
    (∃ t : Row F J, P (fun j => t (.inr j)) ∧ t u = a ∧ t v = b) →
    ∃ r, A r u = a ∧ A r v = b

/-- The number of rows with value a in free column i. -/
def count (A : Table N F J) (i : F) (a : Bool) : ℕ :=
  (univ.filter fun r => A r (.inl i) = a).card

/-- At odd length either bit may be the more frequent one. -/
def Balanced (A : Table N F J) : Prop :=
  ∀ i, count A i false ≤ count A i true + 1 ∧
       count A i true ≤ count A i false + 1

/-- The construction puts a one at index zero of every free column and
chooses the smaller possible balanced count of ones. -/
def Standard (A : Table N F J) : Prop :=
  ∃ p : Fin N, p.val = 0 ∧
    ∀ i, A p (.inl i) = true ∧ count A i true = N / 2

/-- The first summand indexes all originals. The second indexes the copies. -/
def positions (d : Finset (Fin N)) : Finset (Fin N ⊕ Fin N) :=
  (univ : Finset (Fin N)).disjSum d

/-- A single permutation works simultaneously for all constrained columns.
The selected old indices are distinct. Their values need not be. -/
def Retains (A : Table N F J) (D : Table M F J) : Prop :=
  ∃ d : Finset (Fin N), d.card = (N - 1) / 3 ∧
    ∃ e : Fin M ≃ ↥(positions d), ∀ r j,
      D r (.inr j) = A (Sum.elim id id (e r).val) (.inr j)

end FreeBalance.Binary

namespace TestGraph.Bip
open Finset

/-- The disjoint union of the two vertex classes. -/
abbrev Vertex (a b : ℕ) := Fin a ⊕ Fin b
/-- All pairs with one vertex from each class, in left-to-right order. -/
abbrev Edge (a b : ℕ) := Fin a × Fin b

/-- The two tagged endpoints of an edge. -/
def ends (a b : ℕ) (e : Edge a b) : Finset (Vertex a b) :=
  {Sum.inl e.1, Sum.inr e.2}

/-- At six tests the example is the complete bipartite graph with parts
of sizes two and four. At larger sizes the copying budget is the small side. -/
def small (N : ℕ) : ℕ := if N = 6 then 2 else (N - 1) / 3
/-- The other vertex class fills the remaining positions. -/
def large (N : ℕ) : ℕ := N - small N

/-- The incidence sets of the complete bipartite graph used at N. -/
def family (N : ℕ) : Edge (small N) (large N) → Finset (Vertex (small N) (large N)) :=
  ends (small N) (large N)

end TestGraph.Bip

namespace FreeBalance.Binary
open TestGraph.Bip

variable {V E : Type*}

/-- A pair of disjoint edges cannot both be on. -/
def condition (P : E → Finset V) (x : E → Bool) : Prop :=
  ∀ e f, e ≠ f → x e = true → x f = true → ∃ v, v ∈ P e ∧ v ∈ P f

/-- The constrained indices, one per possible cross-edge. -/
abbrev Labels (N : ℕ) := Fin (small N) × Fin (large N)

end FreeBalance.Binary

/-- Theorem 1, upper bound. Any valid input with at least six rows works.
Only the set of designated free columns is required to be finite. -/
theorem Lemma041Comparator.full_matrix :
    ∀ {F : Type} {J : Type} [Finite F] {n : ℕ} {P : (J → Bool) → Prop}
      {A : FreeBalance.Binary.Table n F J},
      6 ≤ n → FreeBalance.Binary.Valid P A →
      ∃ D : FreeBalance.Binary.Table (n + (n - 1) / 3) F J,
        FreeBalance.Binary.Valid P D ∧ FreeBalance.Binary.Retains A D ∧
        FreeBalance.Binary.Standard D ∧ FreeBalance.Binary.Balanced D :=
  by sorry

/-- Theorem 1, sharpness in the explicit one-free-column family.
The minima are attained together with the copying rule. The lower bounds
apply to every valid suite, with ordinary balance alone for the second. -/
theorem Lemma041Comparator.sharp_cost :
    ∀ N : ℕ, 6 ≤ N →
      (∃ A : FreeBalance.Binary.Table N Unit (FreeBalance.Binary.Labels N),
        FreeBalance.Binary.Valid (FreeBalance.Binary.condition (TestGraph.Bip.family N)) A ∧
        ∃ D : FreeBalance.Binary.Table (N + (N - 1) / 3) Unit (FreeBalance.Binary.Labels N),
          FreeBalance.Binary.Valid (FreeBalance.Binary.condition (TestGraph.Bip.family N)) D ∧
          FreeBalance.Binary.Retains A D ∧ FreeBalance.Binary.Standard D ∧
          FreeBalance.Binary.Balanced D) ∧
      ∀ m, ∀ X : FreeBalance.Binary.Table m Unit (FreeBalance.Binary.Labels N),
        FreeBalance.Binary.Valid (FreeBalance.Binary.condition (TestGraph.Bip.family N)) X →
        N ≤ m ∧ (FreeBalance.Binary.Balanced X → N + (N - 1) / 3 ≤ m) :=
  by sorry
