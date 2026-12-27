module

public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace Absolute

/-- Zero-based row and column, respectively. -/
abbrev Cell (r n : ℕ) := Fin (3 * r + 1) × Fin n

def distance (a b : ℕ) : ℕ := (a - b) + (b - a)

variable {r n m : ℕ}

def Adjacent (x y : Cell r n) : Prop :=
  let dr := distance x.1.val y.1.val
  let dc := distance x.2.val y.2.val
  (dr = r ∧ dc = r + 1) ∨ (dr = r + 1 ∧ dc = r)

/-- Only consecutive visits must be adjacent. Both endpoints are free. -/
def Path (v : Fin m → Cell r n) : Prop :=
  Function.Injective v ∧
  ∀ i j : Fin m, j.val = i.val + 1 → Adjacent (v i) (v j)

/-- Closing the cycle does not enter the first square a second time in the list. -/
def Cycle (v : Fin m → Cell r n) : Prop :=
  3 ≤ m ∧ Path v ∧
  ∀ i j : Fin m, i.val + 1 = m → j.val = 0 → Adjacent (v i) (v j)

def bound (r n : ℕ) : ℕ := 2 * (r + 1) * n

def PathMaximum (r n : ℕ) : Prop :=
  (∃ v : Fin (bound r n) → Cell r n, Path v) ∧
  ∀ (m : ℕ) (v : Fin m → Cell r n), Path v → m ≤ bound r n

def CycleMaximum (r n : ℕ) : Prop :=
  (∃ v : Fin (bound r n - 2) → Cell r n, Cycle v) ∧
  ∀ (m : ℕ) (v : Fin m → Cell r n), Cycle v → m ≤ bound r n - 2

def Middle (x : Cell r n) : Prop := r ≤ x.1.val ∧ x.1.val ≤ 2 * r

/-- Visit number k is the departure, and visit number k + 1 is the arrival. -/
def Occurs (x y : Cell r n) (k : ℕ) : Prop :=
  ∃ v : Fin (bound r n) → Cell r n, Path v ∧
    ∃ i j : Fin (bound r n), i.val + 1 = k ∧ j.val = k ∧ v i = x ∧ v j = y

def Position (x y : Cell r n) (k : ℕ) : Prop :=
  ((x.1.val = r ∧ y.1.val = 2 * r) ∨ (x.1.val = 2 * r ∧ y.1.val = r)) ∧
  distance x.2.val y.2.val = r + 1 ∧
  k = (if (x.1.val + x.2.val + r) % 2 = 0 then
         2 * (((r + 1) * n + 1) / 2)
       else
         2 * (((r + 1) * n) / 2))

def MiddlePositions (r n : ℕ) : Prop :=
  ∀ (x y : Cell r n) (k : ℕ), Middle x → Middle y → (Occurs x y k ↔ Position x y k)

def Wide : Prop :=
  ∀ r n : ℕ, 3 ≤ r → 4 * r + 2 ≤ n →
    PathMaximum r n ∧ CycleMaximum r n ∧ MiddlePositions r n

end Absolute
