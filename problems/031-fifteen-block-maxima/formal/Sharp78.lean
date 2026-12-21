import Mathlib.Data.Fin.VecNotation
import OriginalMass47

open Finset
namespace Stars15.Small

/-- Three perfect matchings on labels 9,10,11,12.
    Labels 0,1,2 denote the matchings, 3,...,8 their six edges. -/
private def border : Fin 14 → Edge := ![
  {1,2,3,4},
  {0,2,5,6},
  {0,1,7,8},
  {0,3,9,10},
  {0,4,11,12},
  {1,5,9,11},
  {1,6,10,12},
  {2,7,9,12},
  {2,8,10,11},
  {0,1,2,13,14},
  {4,6,8,9,13},
  {4,5,7,10,13},
  {3,6,7,11,14},
  {3,5,8,12,14}]

private def amount : Fin 14 → ℕ := ![1,1,1,2,2,2,2,2,2,3,3,3,3,3]

set_option maxHeartbeats 2700000 in
/-- A strict comparison with 10/3 is necessary in the degree lemma.
    The first nine types are the linear four-sets. -/
theorem border_witness :
    ∃ (r : Fin 14 → Edge) (w : Fin 14 → ℕ), (∀ j, 0 < w j) ∧
      (∀ j l, 0 < (r j ∩ r l).card) ∧ (∑ j, w j) = 30 ∧
      (∀ i : Site, (∑ j ∈ univ.filter (fun j => i ∈ r j), w j) = 9) ∧
      (∀ j, (r j).card = if j.val < 9 then 4 else 5) ∧
      (∀ j l, j.val < 9 → l.val < 9 → j ≠ l → (r j ∩ r l).card = 1) ∧
      (univ.filter (fun j : Fin 14 => j.val < 9 ∧ (0 : Site) ∈ r j)).card = 4 := by
  refine ⟨border,amount,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals decide +kernel

end Stars15.Small
