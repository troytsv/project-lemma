module

public import Proof.Absolute

@[expose] public section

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

/-- Both maxima on physical boards and the ordered middle jump with its departure visit. -/
def Table : Prop :=
  ∀ r n : ℕ, 3 ≤ r → 3 * r + 1 ≤ n →
    (∃ v : Fin (pathAnswer r n) → Absolute.Cell r n, Absolute.Path v) ∧
    (∀ (m : ℕ) (v : Fin m → Absolute.Cell r n), Absolute.Path v → m ≤ pathAnswer r n) ∧
    (∃ v : Fin (cycleAnswer r n) → Absolute.Cell r n, Absolute.Cycle v) ∧
    (∀ (m : ℕ) (v : Fin m → Absolute.Cell r n), Absolute.Cycle v → m ≤ cycleAnswer r n) ∧
    (3 * r + 4 ≤ n → Absolute.MiddlePositions r n)

end Expected
