import Weight15
import Petals15

open Finset
namespace Stars15.Model
variable (z : Model)

theorem high_nonneg (A : Family) : 0 ≤ z.highCost A :=
  sum_nonneg fun _ _ => sum_nonneg fun q hq =>
    mul_nonneg (Nat.cast_nonneg _) (z.hw q (mem_filter.mp hq).1)

theorem high_total (x : Site) : z.highCost (star z.F x) ≤ z.highCost z.F :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
    sum_nonneg fun q hq => mul_nonneg (Nat.cast_nonneg _) (z.hw q (mem_filter.mp hq).1)

theorem high_lower (x : Site) (c : ℕ) (hc : c + 10 + lost z.F x ≤ 3 * deg z.F x) :
    (c : ℝ) * load z.G z.w x ≤ z.highCost (star z.F x) := by
  unfold highCost
  rw [sum_comm]
  change (c : ℝ) * (∑ q ∈ z.G.filter (fun q => x ∈ q), z.w q) ≤ _
  rw [sum_filter,mul_sum]
  apply sum_le_sum
  intro q hq
  rw [← sum_mul,← Nat.cast_sum]
  have hq0 := z.hw q (mem_filter.mp hq).1
  split
  next hx =>
    apply mul_le_mul_of_nonneg_right _ hq0
    exact_mod_cast (show c ≤ ∑ p ∈ star z.F x, extra p q by
      have := z.high_slots x q hq hx
      omega)
  next => simpa using mul_nonneg (Nat.cast_nonneg (α := ℝ) (∑ p ∈ star z.F x, extra p q)) hq0

theorem high_load (x : Site) : load z.G z.w x =
    24 - 5 * (deg z.F x : ℝ) + z.D (star z.F x) - z.slack x := by
  have h := z.parts x
  unfold slack D deg
  rw [sum_sub_distrib, sum_const,nsmul_eq_mul]
  unfold load at *
  linarith

theorem at_six (x : Site) (six : deg z.F x = 6) :
    20 ≤ 3 * z.D (star z.F x) := by
  by_cases small : z.D (star z.F x) ≤ 10
  · have l : (4:ℝ) ≤ lost z.F x := by
      exact_mod_cast (show 4 ≤ lost z.F x by have := z.min_lost x; omega)
    linarith [(z.local_repeat x z.deficit small).2,
      z.pay (star z.F x) (filter_subset _ _),z.high_nonneg (star z.F x)]
  · linarith

theorem slack_nonneg (x : Site) : 0 ≤ z.slack x := sub_nonneg.mpr (z.hc x)
theorem slack_le (x : Site) : z.slack x ≤ z.S :=
  single_le_sum (f := z.slack) (fun i _ => z.slack_nonneg i) (mem_univ x)
theorem S_nonneg : 0 ≤ z.S := sum_nonneg fun x _ => z.slack_nonneg x
theorem local_le (x : Site) : z.D (star z.F x) ≤ z.D z.F :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p hp _ => z.deficit p hp)

theorem ten_local (ten : z.F.card = 10) (x : Site) :
    deg z.F x ≤ 5 ∧
    (deg z.F x = 5 → 1 ≤ lost z.F x ∧ 3 ≤ 2 * z.slack x ∧ 2 * z.S ≤ 5) ∧
    (deg z.F x = 4 →
      (lost z.F x = 0 → 3 ≤ z.slack x) ∧
      (1 ≤ lost z.F x → z.S ≤ 1) ∧
      (lost z.F x = 1 → 8 ≤ z.highCost z.F)) := by
  let A := star z.F x
  let d := z.D A
  have b := z.budget ten
  have l : d ≤ z.D z.F := z.local_le x
  have s := z.slack_le x
  have d5 : d ≤ 5 := by linarith [z.S_nonneg]
  have paid : z.repeatCost A + z.highCost A ≤ 3*d := z.pay _ (filter_subset _ _)
  have nn := z.high_nonneg A
  have nnG : 0 ≤ load z.G z.w x :=
    sum_nonneg fun q hq => z.hw q (mem_filter.mp (mem_filter.mp hq).1).1
  have gl : load z.G z.w x = 24 - 5 * (deg z.F x : ℝ) + d - z.slack x := z.high_load x
  have rep (a : ℕ) (ha : a ≤ lost z.F x) : (10-d) * a + z.highCost A ≤ 3*d := by
    have h : (10-d) * (lost z.F x : ℝ) ≤ z.repeatCost A :=
      (z.local_repeat x z.deficit (show d ≤ 10 by linarith)).1
    have hh := mul_le_mul_of_nonneg_left (show (a:ℝ) ≤ lost z.F x by exact_mod_cast ha)
      (show 0 ≤ 10-d by linarith)
    linarith
  have gh (a : ℕ) (ha : a + 10 + lost z.F x ≤ 3 * deg z.F x) :
      (a:ℝ) * load z.G z.w x ≤ z.highCost A := z.high_lower x a ha
  constructor
  · by_contra! fail
    have big : (6:ℝ) ≤ deg z.F x := by exact_mod_cast (show 6 ≤ deg z.F x by omega)
    linarith [z.slack_nonneg x]
  constructor
  · intro five
    have hmin := z.min_lost x
    have pos : 1 ≤ lost z.F x := by omega
    rw [five] at gl
    norm_num at gl
    have h1 := rep 1 pos
    norm_num at h1
    refine ⟨pos,?_,by linarith⟩
    by_cases case1 : lost z.F x = 1
    · have h := gh 4 (by omega)
      norm_num at h
      linarith
    by_cases case2 : lost z.F x = 2
    · have h := gh 3 (by omega)
      have hh := rep 2 (by omega)
      norm_num at h hh
      linarith [z.slack_nonneg x]
    by_cases case3 : lost z.F x = 3
    · have h := gh 2 (by omega)
      have hh := rep 3 (by omega)
      norm_num at h hh
      linarith
    have hh := rep 4 (by omega)
    norm_num at hh
    linarith
  · intro four
    rw [four] at gl
    norm_num at gl
    refine ⟨?_,?_,?_⟩
    · intro free
      have h := gh 2 (by omega)
      have hh := rep 0 (by omega)
      norm_num at h hh
      linarith
    · intro pos
      by_cases case1 : lost z.F x = 1
      · have h := gh 1 (by omega)
        have hh := rep 1 pos
        norm_num at h hh
        linarith
      have hh := rep 2 (by omega)
      norm_num at hh
      linarith
    · intro one
      have h := gh 1 (by omega)
      have hh := rep 1 (by omega)
      have tot : z.highCost A ≤ z.highCost z.F := z.high_total x
      norm_num at h hh
      linarith
end Stars15.Model
