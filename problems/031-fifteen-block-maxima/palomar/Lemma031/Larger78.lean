module

public import Lemma031.Patterns78

@[expose] public section

open Finset
namespace Stars15.Small

/- Perona's C(58,17,2) design, from the La Jolla archive. -/
private def perona : Fin 23 → List ℕ := ![
  [0,1,2,3,4],
  [0,1,5,6,7],
  [2,5,8,9,10],
  [0,8,11,12,13],
  [3,6,9,11,14],
  [1,2,4,11,12],
  [4,6,8,10],
  [1,10,13,14],
  [1,8,9,15],
  [3,7,10,12,15],
  [2,7,8,14],
  [2,6,13,15],
  [3,6,9,12,14],
  [4,5,11,14,15],
  [3,5,8,12,13],
  [0,4,5,14,15],
  [2,5,9,10,11],
  [3,7,10,11,15],
  [2,5,9,10,13],
  [4,7,9,13],
  [0,2,5,9,10],
  [2,5,9,10,12],
  [3,5,8,11,13]]

set_option maxHeartbeats 3000000 in
private theorem perona_meet : ∀ j l, ∃ i : Fin 16,
    i.val ∈ perona j ∧ i.val ∈ perona l := by decide +kernel

set_option maxHeartbeats 1300000 in
theorem fit58 : Fits 16 58 17 :=
  assemble perona ![3,5,1,5,4,3,3,3,3,5,3,3,2,2,1,3,1,1,1,3,1,1,1]
    perona_meet (by decide +kernel)

/- The de Heer–Muir family as reweighted in Paper 022 at capacity 26. -/
private def sixteen : Fin 14 → List ℕ := ![
  [0,5,6,7],
  [1,5,8,9],
  [3,7,8,10],
  [3,6,9,12],
  [2,7,9,13],
  [1,6,10,11,13],
  [0,8,11,12,13],
  [0,1,2,3,14],
  [4,7,9,11,14],
  [2,5,10,12,14],
  [2,4,6,8,15],
  [0,9,10,15],
  [1,7,12,15],
  [3,4,5,13,15]]

set_option maxHeartbeats 3000000 in
private theorem sixteen_meet : ∀ j l, ∃ i : Fin 16,
    i.val ∈ sixteen j ∧ i.val ∈ sixteen l := by decide +kernel

set_option maxHeartbeats 1300000 in
theorem fit89 : Fits 16 89 26 :=
  assemble sixteen ![5,5,5,5,2,8,8,8,9,8,8,5,5,8]
    sixteen_meet (by decide +kernel)

end Stars15.Small
