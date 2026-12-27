module

public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace Absolute

/-- Zero-based row and column, respectively. -/
abbrev Cell (r n : ℕ) := Fin (3 * r + 1) × Fin n

/-- Absolute difference of two natural numbers. -/
def distance (a b : ℕ) : ℕ := (a - b) + (b - a)

variable {r n m : ℕ}

/-- A legal jump changes the two coordinates by r and r + 1 in either order. -/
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

/-- The reference length is twice the number of squares in the middle r + 1 rows. -/
def bound (r n : ℕ) : ℕ := 2 * (r + 1) * n

/-- Rows r through 2r, inclusive, with rows and columns numbered from zero. -/
def Middle (x : Cell r n) : Prop := r ≤ x.1.val ∧ x.1.val ≤ 2 * r

/-- Visit number k is the departure, and visit number k + 1 is the arrival. -/
def Occurs (x y : Cell r n) (k : ℕ) : Prop :=
  ∃ v : Fin (bound r n) → Cell r n, Path v ∧
    ∃ i j : Fin (bound r n), i.val + 1 = k ∧ j.val = k ∧ v i = x ∧ v j = y

/-- Legal directed middle jump and the one-based departure visit fixed by its source square. -/
def Position (x y : Cell r n) (k : ℕ) : Prop :=
  ((x.1.val = r ∧ y.1.val = 2 * r) ∨ (x.1.val = 2 * r ∧ y.1.val = r)) ∧
  distance x.2.val y.2.val = r + 1 ∧
  k = (if (x.1.val + x.2.val + r) % 2 = 0 then
         2 * (((r + 1) * n + 1) / 2)
       else
         2 * (((r + 1) * n) / 2))

/-- A jump occurs at visit k on a path attaining the bound exactly under this test. -/
def MiddlePositions (r n : ℕ) : Prop :=
  ∀ (x y : Cell r n) (k : ℕ), Middle x → Middle y → (Occurs x y k ↔ Position x y k)

end Absolute

namespace Expected

/-- Number of distinct squares visited by a longest free path, for r ≥ 3 and n ≥ 3r + 1. -/
def pathAnswer (r n : ℕ) : ℕ :=
  let b := 2 * (r + 1) * n
  if n = 3 * r + 1 then
    if r % 2 = 1 then b - r + 1 else b - 2 * r + 1
  else if n = 3 * r + 2 then b - 1
  else if n = 3 * r + 3 then
    if r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 8 ∨ r = 10 then b else b - 1
  else b

/-- Number of distinct squares on a longest cycle, counting the start only once. -/
def cycleAnswer (r n : ℕ) : ℕ :=
  let b := 2 * (r + 1) * n
  if n = 3 * r + 1 then
    if r % 2 = 1 then b - r - 1 else b - 2 * r - 2
  else b - 2

end Expected

/-- Project Lemma 037, Theorems 1 and 2. On every stated board the two lengths
are attained and optimal. With at least three extra columns the middle jump
criterion gives exactly the ordered jumps and their possible departure visits. -/
theorem Lemma037Comparator.table :
  ∀ r n : ℕ, 3 ≤ r → 3*r+1 ≤ n →
   (∃ v : Fin (Expected.pathAnswer r n) → Absolute.Cell r n, Absolute.Path v) ∧
   (∀ (m : ℕ) (v : Fin m → Absolute.Cell r n), Absolute.Path v → m ≤ Expected.pathAnswer r n) ∧
   (∃ v : Fin (Expected.cycleAnswer r n) → Absolute.Cell r n, Absolute.Cycle v) ∧
   (∀ (m : ℕ) (v : Fin m → Absolute.Cell r n), Absolute.Cycle v → m ≤ Expected.cycleAnswer r n) ∧
   (3*r+4 ≤ n → Absolute.MiddlePositions r n) :=
  by sorry
