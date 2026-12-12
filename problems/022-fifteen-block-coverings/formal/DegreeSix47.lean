import Pure47

open Finset
namespace Stars15.Wide

/-- At most four high rows carrying 139/4 must be precisely four quints.
Each larger row can contribute at most its part of the rank premium. -/
private theorem heavy_four47 (z : Wide) (cap : z.C = 93/4) (cheap : z.P ≤ 15/4)
    (A : Family) (sub : A ⊆ z.G) (few : A.card ≤ 4) (mass : 139/4 ≤ ∑ p ∈ A, z.w p) :
    A.card = 4 ∧ ∀ q ∈ A, q.card = 5 := by
  let T := A.filter (fun p => p.card = 5)
  have point (p : Edge) (hp : p ∈ A) :
      z.w p ≤ (if p.card = 5 then 153/16 else 0) + ((p.card:ℝ)-5)*z.w p := by
    by_cases q : p.card = 5
    · have bound := z.weight_cap p (z.high_in (sub hp))
      norm_num [q,cap] at bound ⊢
      linarith [z.delta_nonneg]
    · have large : (6:ℝ) ≤ p.card := by
        exact_mod_cast (show 6 ≤ p.card by have := z.size_G (sub hp); omega)
      rw [ite_eq_right q,zero_add]
      exact le_mul_of_one_le_left (z.hw p (z.high_in (sub hp))) (by linarith)
  have bound := sum_le_sum point
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at bound
  have premium : (∑ p ∈ A, ((p.card:ℝ)-5)*z.w p) ≤ z.P :=
    sum_le_sum_of_subset_of_nonneg sub fun p hp _ => z.cost_nonneg p hp
  have four : 4 ≤ T.card := by
    by_contra! small
    have small' : (T.card:ℝ) ≤ 3 := by exact_mod_cast (show T.card ≤ 3 by omega)
    unfold T at small'
    linarith only [bound,cheap,premium,mass,small']
  have ss : T ⊆ A := filter_subset _ _
  have eq : T = A := eq_of_subset_of_card_le ss (few.trans four)
  rw [eq] at four
  refine ⟨le_antisymm few four, ?_⟩
  intro p hp
  have pt : p ∈ T := eq.symm ▸ hp
  exact (mem_filter.mp pt).2

theorem ten_degree47 (z : Wide) (cap : z.C = 93/4) (t : z.F.card = 10) (c : z.G.card = 5)
    (tight : ∀ x, load z.s z.w x = z.C) (lower : 5 ≤ z.D z.F) :
    ∀ x, deg z.F x ≤ 5 := by
  have account : z.H = 28 + z.D z.F + z.delta := by
    have h := z.accounting
    norm_num [t,cap] at h
    linarith only [h]
  have budget : z.D z.F + z.P ≤ 35/4 := by
    linarith only [account,z.balance,z.delta_nonneg,z.total_tight tight,cap]
  have bd : z.D z.F ≤ 35/4 := by linarith only [budget,z.P_nonneg]
  intro x
  by_contra! many
  have six : deg z.F x = 6 := by
    by_contra h
    have high := z.load_floor x 7 (by omega)
    norm_num [cap] at high
    linarith only [high,z.local_le x,bd]
  have localbd := (z.local_le x).trans bd
  have slack : z.slack x = 0 := sub_eq_zero.mpr (tight x).symm
  have paid := z.six_strict x six (by linarith only [localbd])
  have loadEq := z.high_load x
  norm_num [six,slack,cap] at loadEq
  have used : (star z.G x).Nonempty := by
    by_contra empty
    have zero : load z.G z.w x = 0 := by simp [load,not_nonempty_iff_eq_empty.mp empty]
    linarith only [paid,slack,loadEq,zero]
  let A := z.G \ star z.G x
  have inc : star z.G x ⊆ z.G := filter_subset _ _
  have few : A.card ≤ 4 := by
    unfold A
    rw [card_sdiff_of_subset inc,c]
    have := card_pos.mpr used
    omega
  have mass : 139/4 ≤ ∑ p ∈ A, z.w p := by
    have eq : (∑ p ∈ A, z.w p) + load z.G z.w x = z.H := sum_sdiff inc
    linarith only [eq,loadEq,account,z.local_le x,z.delta_nonneg]
  obtain ⟨four,quints⟩ := heavy_four47 z cap (by linarith only [budget,lower]) A
    sdiff_subset few mass
  have sub : star z.F x ⊆ z.F := filter_subset _ _
  refine z.off_four47 cap x A sdiff_subset four quints mass ?_ ?_ ?_
  · intro p hp hx
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,hx⟩)
  · rw [deg] at six
    rw [card_sdiff_of_subset sub,t,six]
  · have eq : z.D (z.F \ star z.F x) + z.D (star z.F x) = z.D z.F := sum_sdiff sub
    linarith only [eq,bd,paid,slack]

end Stars15.Wide
