import Bounds47
import DegreeSix47

open Finset
namespace Stars15.Wide
variable (z : Wide)

theorem high_floor47 (cap : z.C = 93/4)
    (tight : ∀ x, load z.s z.w x = z.C) (maxf : ∀ x, deg z.F x ≤ 5) (x : Site) :
    39/8 ≤ load z.G z.w x := by
  have pay := z.high_load x
  rw [slack,tight,sub_self,sub_zero,cap] at pay
  have h := maxf x
  rcases (show deg z.F x ≤ 3 ∨ deg z.F x = 4 ∨ deg z.F x = 5 by omega) with a|a|a
  · have b : (deg z.F x:ℝ) ≤ 3 := by exact_mod_cast a
    linarith [z.petal_deficit x]
  · norm_num [a] at pay
    linarith [z.four_local x a]
  · norm_num [a] at pay
    linarith [z.five_local x a]

/-- At degree five the high edges need at least two extra meetings
unless the positions lost at the site already cost too much. -/
theorem no_five47 (x : Site) (h : deg z.F x = 5)
    (large : 39/8 ≤ load z.G z.w x) (small : z.D z.F ≤ 55/8)
    (cost : z.highCost z.F ≤ 15/2) : False := by
  have upper := z.local_le x
  have pay := z.pay (star z.F x) (filter_subset _ _)
  have r := (z.local_repeat x z.deficit (by linarith)).2
  rcases (show lost z.F x ≤ 3 ∨ lost z.F x = 4 ∨ 5 ≤ lost z.F x by omega) with a|a|a
  · have k := z.high_lower x 2 (by omega)
    norm_num at k
    linarith [z.high_total x]
  · have k := z.high_lower x 1 (by omega)
    norm_num [a] at k r
    linarith
  · have n : (5:ℝ) ≤ lost z.F x := by exact_mod_cast a
    linarith [z.high_nonneg (star z.F x)]

theorem two_lost47 (cap : z.C = 93/4) (tight : ∀ x, load z.s z.w x = z.C)
    (cost : z.highCost z.F ≤ 15/2) (small : z.D z.F ≤ 55/8)
    (x : Site) (h : deg z.F x = 4) : 2 ≤ lost z.F x := by
  have high := z.high_load x
  rw [slack,tight,sub_self,sub_zero,cap,h] at high
  norm_num at high
  have total := z.high_total x
  have pay := z.pay (star z.F x) (filter_subset _ _)
  by_contra! lt
  rcases (show lost z.F x = 0 ∨ lost z.F x = 1 by omega) with eq|eq
  · have k := z.high_lower x 2 (by omega)
    norm_num at k
    linarith [z.four_local x h]
  · have k := z.high_lower x 1 (by omega)
    have r := z.repeat_at_least x (by linarith [z.local_le x]) 1 (by omega)
    norm_num at k r
    linarith

theorem low_mass47 (cap : z.C = 93/4)
    (tight : ∀ x, load z.s z.w x = z.C) (maxf : ∀ x, deg z.F x ≤ 5)
    (cost : z.highCost z.F ≤ 4*z.D z.F-20) (sm : z.D z.F ≤ 55/8) :
    (∀ x, deg z.F x ≤ 4) ∧ ∀ x, deg z.F x = 4 → 2 ≤ lost z.F x := by
  refine ⟨?_,z.two_lost47 cap tight (by linarith) sm⟩
  intro x
  by_contra! more
  exact z.no_five47 x (by have h := maxf x; omega) (z.high_floor47 cap tight maxf x)
    sm (by linarith)

end Stars15.Wide
