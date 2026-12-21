import Patterns78

open Finset
namespace Stars15.Small

/-- Prescribe the size of every block, including any smaller one. -/
theorem prescribe {n v : ℕ} (types : Fin n → List ℕ) (mult : Fin n → ℕ) (profile : Fin 15 → ℕ)
    (meet : ∀ j l, ∃ i : Fin 15, i.val ∈ types j ∧ i.val ∈ types l)
    (loads : (∑ j, mult j) = v ∧
      ∀ i : Fin 15, (∑ j ∈ univ.filter (fun j => i.val ∈ types j), mult j) = profile i) :
    ∃ B : Fin 15 → Finset (Fin v), (∀ i, (B i).card = profile i) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i := by
  obtain ⟨B,card,h⟩ := assemble_exact types mult meet loads.1
  exact ⟨B,fun i => (card i).trans (loads.2 i),h⟩

private def move57 : Fin 15 → List ℕ := ![
  [0,3,6,9],
  [0,4,7,11],
  [0,5,8,10],
  [1,3,7,10],
  [1,4,8,9],
  [1,5,6,11],
  [2,3,8,11],
  [2,4,6,10],
  [2,5,7,9],
  [0,1,2,13,14],
  [3,4,5,13,14],
  [6,7,8,12,14],
  [9,10,11,12,13],
  [1,3,4,5,12],
  [2,3,4,5,12]]

set_option maxHeartbeats 4300000 in
theorem shifted57 :
    ∃ B : Fin 15 → Finset (Fin 57),
      (∀ i, (B i).card = if i = 0 then 18 else if i = 2 then 16 else 17) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i :=
  prescribe move57 ![4,4,4,3,3,3,3,3,3,6,4,7,7,2,1]
    (fun i : Fin 15 => if i = 0 then 18 else if i = 2 then 16 else 17)
    (by decide +kernel) (by decide +kernel)

private def move87 : Fin 20 → List ℕ := ![
  [0,3,6,9],
  [0,4,7,11],
  [0,5,8,10],
  [1,3,7,10],
  [1,4,8,9],
  [1,5,6,11],
  [2,3,8,11],
  [2,4,6,10],
  [2,5,7,9],
  [0,1,2,13,14],
  [0,1,2,12,14],
  [3,4,5,13,14],
  [6,7,8,12,14],
  [9,10,11,12,13],
  [0,1,2,3,12],
  [0,1,2,4,12],
  [0,1,2,5,12],
  [0,1,2,6,13],
  [0,1,2,7,13],
  [0,1,2,8,13]]

set_option maxHeartbeats 4300000 in
theorem shifted87 :
    ∃ B : Fin 15 → Finset (Fin 87),
      (∀ i, (B i).card = if i = 12 then 27 else if i = 14 then 25 else 26) ∧
      ∀ x y, x ≠ y → ∃ i, x ∈ B i ∧ y ∈ B i :=
  prescribe move87 ![5,5,5,5,5,5,5,5,5,2,3,10,10,11,1,1,1,1,1,1]
    (fun i : Fin 15 => if i = 12 then 27 else if i = 14 then 25 else 26)
    (by decide +kernel) (by decide +kernel)

end Stars15.Small
