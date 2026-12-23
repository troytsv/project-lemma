module

public import Lemma031.Patterns78

@[expose] public section

open Finset
namespace Stars15.Small

/- The grid family of Paper 022, with new small-capacity multiplicities. -/
private def grid : Fin 18 → List ℕ := ![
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
  [3,4,5,12,14],
  [3,4,5,12,13],
  [6,7,8,12,14],
  [9,10,11,12,13],
  [0,1,2,3,12],
  [0,1,2,4,12],
  [0,1,2,5,12]]

set_option maxHeartbeats 3000000 in
private theorem grid_meet : ∀ j l, ∃ i : Fin 15,
    i.val ∈ grid j ∧ i.val ∈ grid l := by decide +kernel

set_option maxHeartbeats 1300000 in
theorem fit9 : Fits 15 9 3 :=
  assemble grid ![1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0]
    grid_meet (by decide +kernel)

set_option maxHeartbeats 1300000 in
theorem fit13 : Fits 15 13 4 :=
  assemble grid ![1,1,1,1,1,1,1,1,1,1,0,0,1,1,1,0,0,0]
    grid_meet (by decide +kernel)

set_option maxHeartbeats 1300000 in
theorem fit16 : Fits 15 16 5 :=
  assemble grid ![1,1,1,1,1,1,1,1,1,1,2,0,0,2,2,0,0,0]
    grid_meet (by decide +kernel)

set_option maxHeartbeats 1300000 in
theorem fit22 : Fits 15 22 7 :=
  assemble grid ![2,2,2,2,2,2,2,2,2,1,0,0,1,1,1,0,0,0]
    grid_meet (by decide +kernel)

set_option maxHeartbeats 1300000 in
theorem fit26 : Fits 15 26 8 :=
  assemble grid ![2,2,2,2,2,2,2,2,2,2,0,1,1,2,2,0,0,0]
    grid_meet (by decide +kernel)

set_option maxHeartbeats 1300000 in
theorem fit30 : Fits 15 30 9 :=
  assemble grid ![2,2,2,2,2,2,2,2,2,3,0,1,2,3,3,0,0,0]
    grid_meet (by decide +kernel)

set_option maxHeartbeats 1300000 in
theorem fit33 : Fits 15 33 10 :=
  assemble grid ![2,2,2,2,2,2,2,2,2,3,2,1,1,4,4,0,0,0]
    grid_meet (by decide +kernel)

set_option maxHeartbeats 1300000 in
theorem fit39 : Fits 15 39 12 :=
  assemble grid ![3,3,3,3,3,3,3,3,3,3,0,1,2,3,3,0,0,0]
    grid_meet (by decide +kernel)

set_option maxHeartbeats 1300000 in
theorem fit43 : Fits 15 43 13 :=
  assemble grid ![3,3,3,3,3,3,3,3,3,4,0,2,2,4,4,0,0,0]
    grid_meet (by decide +kernel)

set_option maxHeartbeats 1300000 in
theorem fit47 : Fits 15 47 14 :=
  assemble grid ![3,3,3,3,3,3,3,3,3,5,1,2,2,5,5,0,0,0]
    grid_meet (by decide +kernel)

set_option maxHeartbeats 1300000 in
theorem fit50 : Fits 15 50 15 :=
  assemble grid ![3,3,3,3,3,3,3,3,3,3,5,0,0,6,6,1,1,1]
    grid_meet (by decide +kernel)

set_option maxHeartbeats 1300000 in
theorem fit56 : Fits 15 56 17 :=
  assemble grid ![4,4,4,4,4,4,4,4,4,5,0,2,3,5,5,0,0,0]
    grid_meet (by decide +kernel)

set_option maxHeartbeats 1300000 in
theorem fit60 : Fits 15 60 18 :=
  assemble grid ![4,4,4,4,4,4,4,4,4,6,0,3,3,6,6,0,0,0]
    grid_meet (by decide +kernel)

set_option maxHeartbeats 1300000 in
theorem fit64 : Fits 15 64 19 :=
  assemble grid ![4,4,4,4,4,4,4,4,4,7,2,2,3,7,7,0,0,0]
    grid_meet (by decide +kernel)

set_option maxHeartbeats 1300000 in
theorem fit67 : Fits 15 67 20 :=
  assemble grid ![4,4,4,4,4,4,4,4,4,5,6,0,1,8,8,1,1,1]
    grid_meet (by decide +kernel)

set_option maxHeartbeats 1300000 in
theorem fit73 : Fits 15 73 22 :=
  assemble grid ![5,5,5,5,5,5,5,5,5,7,0,3,4,7,7,0,0,0]
    grid_meet (by decide +kernel)

set_option maxHeartbeats 1300000 in
theorem fit77 : Fits 15 77 23 :=
  assemble grid ![5,5,5,5,5,5,5,5,5,8,1,3,4,8,8,0,0,0]
    grid_meet (by decide +kernel)

set_option maxHeartbeats 1300000 in
theorem fit81 : Fits 15 81 24 :=
  assemble grid ![5,5,5,5,5,5,5,5,5,9,3,3,3,9,9,0,0,0]
    grid_meet (by decide +kernel)

set_option maxHeartbeats 1300000 in
theorem fit84 : Fits 15 84 25 :=
  assemble grid ![5,5,5,5,5,5,5,5,5,7,7,1,1,10,10,1,1,1]
    grid_meet (by decide +kernel)

set_option maxHeartbeats 1300000 in
theorem fit86 : Fits 15 86 26 :=
  assemble grid ![6,6,6,6,6,6,6,6,6,8,0,4,4,8,8,0,0,0]
    grid_meet (by decide +kernel)

end Stars15.Small
