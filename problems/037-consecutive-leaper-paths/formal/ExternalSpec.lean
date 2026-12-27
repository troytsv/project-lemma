module

public import Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

namespace ExternalSpec

open scoped Topology

/-- Coordinates are zero-based, with the row first. -/
abbrev Cell (r n : ℕ) := Fin (3 * r + 1) × Fin n

def gap (x y d : ℕ) : Prop := x + d = y ∨ y + d = x

def move {r n : ℕ} (x y : Cell r n) : Prop :=
  (gap x.1.val y.1.val r ∧ gap x.2.val y.2.val (r + 1)) ∨
  (gap x.1.val y.1.val (r + 1) ∧ gap x.2.val y.2.val r)

/-- The length counts distinct squares. Crossings and chords are allowed. -/
def IsPath {r n m : ℕ} (f : Fin m → Cell r n) : Prop :=
  Function.Injective f ∧
  ∀ i j : Fin m, j.val = i.val + 1 → move (f i) (f j)

def closing {r n m : ℕ} (f : Fin m → Cell r n) : Prop :=
  3 ≤ m ∧
  ∀ i j : Fin m, i.val + 1 = m → j.val = 0 → move (f i) (f j)

def hasPath (r n m : ℕ) : Prop :=
  ∃ f : Fin m → Cell r n, IsPath f

def hasCycle (r n m : ℕ) : Prop :=
  ∃ f : Fin m → Cell r n, IsPath f ∧ closing f

def openBound : Prop :=
  ∀ {r n m : ℕ}, 3 ≤ r → 0 < n → hasPath r n m → m ≤ 2 * (r + 1) * n

def closedBound : Prop :=
  ∀ {r n m : ℕ}, 3 ≤ r → 0 < n → hasCycle r n m → m + 2 ≤ 2 * (r + 1) * n

def exactMultiples : Prop :=
  ∀ {r n : ℕ}, 3 ≤ r → ∀ q : ℕ, 0 < q → n = (4 * r + 2) * q →
    (hasPath r n (2 * (r + 1) * n) ∧
      ∀ m : ℕ, hasPath r n m → m ≤ 2 * (r + 1) * n) ∧
    (hasCycle r n (2 * (r + 1) * n - 2) ∧
      ∀ m : ℕ, hasCycle r n m → m + 2 ≤ 2 * (r + 1) * n)

/-- A prescribed oriented middle jump splits the visits equally at these widths. -/
def prescribed : Prop :=
  ∀ {r n : ℕ}, 3 ≤ r → ∀ q : ℕ, 0 < q → n = (4 * r + 2) * q →
    ∀ x y : Cell r n, (r ≤ x.1.val ∧ x.1.val ≤ 2 * r) →
      (r ≤ y.1.val ∧ y.1.val ≤ 2 * r) → move x y →
      ∃ f : Fin (2 * (r + 1) * n) → Cell r n, IsPath f ∧
        ∃ i k : Fin (2 * (r + 1) * n), i.val + 1 = (r + 1) * n ∧
          k.val = i.val + 1 ∧ f i = x ∧ f k = y

noncomputable def fraction (visits : ℕ → ℕ → ℕ → Prop) (r n : ℕ) : ℝ :=
  ((sSup {m : ℕ | visits r n m} : ℕ) : ℝ) / (((3 * r + 1) * n : ℕ) : ℝ)

noncomputable def target (r : ℕ) : ℝ :=
  ((2 * (r + 1) : ℕ) : ℝ) / ((3 * r + 1 : ℕ) : ℝ)

/-- The step is fixed and the width runs through all natural numbers. -/
def limits : Prop :=
  ∀ r : ℕ, 3 ≤ r →
    Filter.Tendsto (fraction hasPath r) Filter.atTop (𝓝 (target r)) ∧
    Filter.Tendsto (fraction hasCycle r) Filter.atTop (𝓝 (target r))

end ExternalSpec
