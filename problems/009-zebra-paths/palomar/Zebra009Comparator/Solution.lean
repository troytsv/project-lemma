module

public import Zebra009.Problem009

@[expose] public section

namespace Zebra009Comparator

/-- A step of size d in either direction. -/
def step (x y d : ℕ) : Prop := x + d = y ∨ y + d = x

/-- A simple path visiting m distinct squares. Both endpoints are free.
There is no requirement on the distance between the endpoints. -/
def visits (h w m : ℕ) : Prop :=
  ∃ f : Fin m → Fin h × Fin w, Function.Injective f ∧
    ∀ i j : Fin m, i.val + 1 = j.val →
      (step (f i).1.val (f j).1.val 2 ∧ step (f i).2.val (f j).2.val 3) ∨
      (step (f i).1.val (f j).1.val 3 ∧ step (f i).2.val (f j).2.val 2)

private theorem distance (x y d : ℕ) :
    step x y d ↔ Zebra.zebraDistance x y = d := by
  unfold step Zebra.zebraDistance
  omega

private theorem samePaths (h w : ℕ) :
    {m | visits h w m} = {m | Zebra.HasZebraPath h w m} := by
  ext m
  simp only [Set.mem_ofPred_eq, visits, distance, Zebra.HasZebraPath, Zebra.IsPath,
    Zebra.Move, eq_comm (a := _ + 1)]

/-- On the 5 × 11 board a zebra can visit 54 squares and no more. -/
theorem five_eleven : IsGreatest {m | visits 5 11 m} 54 := by
  rw [samePaths]
  exact Zebra.five_eleven

/-- On the 5 × 12 board a zebra can visit 59 squares and no more. -/
theorem five_twelve : IsGreatest {m | visits 5 12 m} 59 := by
  rw [samePaths]
  exact Zebra.five_twelve

/-- On the 5 × 13 board a zebra can visit 63 squares and no more. -/
theorem five_thirteen : IsGreatest {m | visits 5 13 m} 63 := by
  rw [samePaths]
  exact Zebra.five_thirteen

/-- On the 15 × 9 board a zebra can visit 133 squares and no more. -/
theorem fifteen_nine : IsGreatest {m | visits 15 9 m} 133 := by
  rw [samePaths]
  exact Zebra.fifteen_nine

end Zebra009Comparator
