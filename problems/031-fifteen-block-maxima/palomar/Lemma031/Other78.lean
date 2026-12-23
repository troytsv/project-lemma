module

public import Lemma031.Patterns78

@[expose] public section

open Finset
namespace Stars15.Small

/- Each point is on the five edges incident with it in the complete graph. -/
private def pairs : Fin 6 → List ℕ := ![
  [0,1,2,3,4],
  [0,5,6,7,8],
  [1,5,9,10,11],
  [2,6,9,12,13],
  [3,7,10,12,14],
  [4,8,11,13,14]]

set_option maxHeartbeats 3000000 in
private theorem pairs_meet : ∀ j l, ∃ i : Fin 15,
    i.val ∈ pairs j ∧ i.val ∈ pairs l := by decide +kernel

set_option maxHeartbeats 1300000 in
theorem fit6 : Fits 15 6 2 :=
  assemble pairs ![1,1,1,1,1,1]
    pairs_meet (by decide +kernel)

/- From Gordon's La Jolla archive C(19,6,2), regrouped by type. -/
private def six : Fin 17 → List ℕ := ![
  [0,1,2,3,4],
  [0,5,6,7,8],
  [1,2,5,9,10],
  [3,6,9,11,12],
  [3,6,9,11,13],
  [4,5,11,12,14],
  [1,7,12,13],
  [0,9,12,14],
  [2,8,11,12],
  [2,6,13,14],
  [1,3,8,10,14],
  [4,5,11,13,14],
  [0,2,3,4,7],
  [4,7,8,9,13],
  [1,3,7,8,10,14],
  [0,10,11,13],
  [4,6,10,12]]

set_option maxHeartbeats 3000000 in
private theorem six_meet : ∀ j l, ∃ i : Fin 15,
    i.val ∈ six j ∧ i.val ∈ six l := by decide +kernel

set_option maxHeartbeats 1300000 in
theorem fit19 : Fits 15 19 6 :=
  assemble six ![1,2,2,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
    six_meet (by decide +kernel)

/- Regrouped and reweighted from the IRSI, Meliwat and Canli design on 70 points. -/
private def alternate : Fin 20 → List ℕ := ![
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
  [3,4,5,12,13],
  [6,7,8,12,14],
  [9,10,11,12,14],
  [9,10,11,13,14],
  [0,9,10,11,12],
  [1,9,10,11,12],
  [2,9,10,11,12],
  [6,7,8,9,13],
  [6,7,8,10,13],
  [3,4,5,11,13,14]]

set_option maxHeartbeats 3000000 in
private theorem alternate_meet : ∀ j l, ∃ i : Fin 15,
    i.val ∈ alternate j ∧ i.val ∈ alternate l := by decide +kernel

set_option maxHeartbeats 1300000 in
theorem fit36 : Fits 15 36 11 :=
  assemble alternate ![2,2,2,2,2,2,2,2,2,4,4,3,1,0,1,1,1,1,1,1]
    alternate_meet (by decide +kernel)

set_option maxHeartbeats 1300000 in
theorem fit53 : Fits 15 53 16 :=
  assemble alternate ![3,3,3,3,3,3,3,3,3,6,6,5,2,1,1,1,1,1,1,1]
    alternate_meet (by decide +kernel)

set_option maxHeartbeats 1300000 in
theorem fit70 : Fits 15 70 21 :=
  assemble alternate ![4,4,4,4,4,4,4,4,4,8,8,7,3,2,1,1,1,1,1,1]
    alternate_meet (by decide +kernel)

end Stars15.Small
