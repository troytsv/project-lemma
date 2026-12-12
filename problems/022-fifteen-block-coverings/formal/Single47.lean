import Weights47

open Finset
namespace Stars15.Wide

/-- The extra contacts of a quint count the excess above ten in the
four-degrees of its five sites. -/
theorem tip_degree47 (z : Wide) (h : Core47 z) (q : Edge) (hq : q ∈ z.G) :
    (∑ x ∈ q, deg z.F x) = z.tipCount q + 10 := by
  calc
    _ = ∑ x ∈ q, ∑ p ∈ z.F, if x ∈ p then 1 else 0 := by simp [deg,star]
    _ = ∑ p ∈ z.F, (q ∩ p).card := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,mul_one]
    _ = ∑ p ∈ z.F, (extra q p + 1) := by
      apply sum_congr rfl
      intro p hp
      have pos := card_pos.mpr (z.hi q (z.high_in hq) p (z.in_s hp))
      have ne : q ≠ p := by rintro rfl; exact disjoint_left.mp z.disj_parts hp hq
      rw [extra,ite_eq_right ne]
      omega
    _ = _ := by rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,h.ten,tipCount]

private theorem single_lost (z : Wide) (q : Edge) (hq : q ∈ z.G) (x : Site)
    (hx : x ∈ q) (five : deg z.F x = 5) (one : z.tipCount q ≤ 1) :
    4 ≤ lost z.F x := by
  have le : (∑ p ∈ star z.F x, extra p q) ≤ z.tipCount q := by
    have rev (p : Edge) (hp : p ∈ star z.F x) : extra p q = extra q p := by
      have ne : p ≠ q := by
        intro eq
        exact disjoint_left.mp z.disj_parts (z.petals_mem.mp hp).1 (eq.symm ▸ hq)
      simp only [extra,ite_eq_right ne,ite_eq_right ne.symm,inter_comm q p]
    rw [sum_congr rfl rev]
    exact sum_le_sum_of_subset (filter_subset _ _)
  have slots := z.high_slots x q hq hx
  omega

private theorem single_load (z : Wide) (h : Core47 z) (x : Site) :
    load z.G z.w x = 93/4 - 5 * (deg z.F x:ℝ) + z.D (star z.F x) := by
  rw [z.high_load x,slack,h.tight,sub_self,sub_zero,h.cap]

theorem single47 (z : Wide) (h : Core47 z) (q : Edge) (hq : q ∈ z.G)
    (single : ∃ x, star z.G x = {q}) :
    39/8 ≤ z.w q ∧ (z.tipCount q ≤ 1 → 59/10 ≤ z.w q) := by
  obtain ⟨x,s⟩ := single
  have hx : x ∈ q := (mem_filter.mp (show q ∈ star z.G x by rw [s]; simp)).2
  have high : load z.G z.w x = z.w q := by rw [load,s,sum_singleton]
  have eq := single_load z h x
  rw [high] at eq
  refine ⟨high ▸ h.site x, ?_⟩
  intro one
  rcases (show deg z.F x ≤ 3 ∨ deg z.F x = 4 ∨ deg z.F x = 5 by
      have := h.degree x; omega) with f|f|f
  · have le : (deg z.F x:ℝ) ≤ 3 := by exact_mod_cast f
    linarith only [eq,le,z.petal_deficit x]
  · norm_num [f] at eq
    linarith only [eq,z.four_local x f]
  · norm_num [f] at eq
    have lost4 := single_lost z q hq x hx f one
    have small : z.D (star z.F x) ≤ 10 := by
      linarith only [z.local_le x,h.deficit,z.delta_nonneg]
    have pay := z.pay (star z.F x) (filter_subset _ _)
    have repeats := (z.local_repeat x z.deficit small).2
    rcases lost4.eq_or_lt with a|a
    · have fee := z.high_lower x 1 (by omega)
      norm_num [high,a.symm] at fee repeats
      linarith only [eq,pay,repeats,fee]
    · have five : (5:ℝ) ≤ lost z.F x := by exact_mod_cast (show 5 ≤ lost z.F x by omega)
      linarith only [eq,pay,repeats,five,z.high_nonneg (star z.F x)]

/-- Otherwise each singleton requires four incident fours, and the chosen
double requires three. Eleven contacts are impossible at zero extras. -/
theorem single_cut47 (z : Wide) (h : Core47 z) (q p : Edge) (ne : p ≠ q)
    (zero : z.tipCount q = 0)
    (singles : ∃ x y, x ≠ y ∧ star z.G x = {q} ∧ star z.G y = {q})
    (pair : ∃ u, star z.G u = {q,p}) :
    33/4 ≤ z.w q ∨ 53/4 ≤ z.w p + z.w q := by
  by_contra! both
  obtain ⟨x,y,xy,sx,sy⟩ := singles
  obtain ⟨u,su⟩ := pair
  have xq : q ∈ star z.G x := by rw [sx]; simp
  have yq : q ∈ star z.G y := by rw [sy]; simp
  have uq : q ∈ star z.G u := by rw [su]; simp
  have up : p ∈ star z.G u := by rw [su]; simp
  have xu : x ≠ u := by
    intro eq
    rw [← eq,sx,mem_singleton] at up
    exact ne up
  have yu : y ≠ u := by
    intro eq
    rw [← eq,sy,mem_singleton] at up
    exact ne up
  have total := z.tip_degree47 h q (mem_filter.mp xq).1
  rw [zero] at total
  have sub : ({x,y,u} : Edge) ⊆ q := by
    simp [insert_subset_iff,(mem_filter.mp xq).2,(mem_filter.mp yq).2,(mem_filter.mp uq).2]
  have count : (∑ t ∈ ({x,y,u} : Edge), deg z.F t) ≤ ∑ t ∈ q, deg z.F t :=
    sum_le_sum_of_subset sub
  rw [sum_insert (by simp [xy,xu] : x ∉ ({y,u} : Edge)),sum_pair yu,total] at count
  have four (t : Site) (s : star z.G t = {q}) : 4 ≤ deg z.F t := by
    by_contra! lt
    have le : (deg z.F t:ℝ) ≤ 3 := by exact_mod_cast (show deg z.F t ≤ 3 by omega)
    have eq := single_load z h t
    rw [load,s,sum_singleton] at eq
    linarith only [le,eq,both.1,z.petal_deficit t]
  have three : 3 ≤ deg z.F u := by
    by_contra! lt
    have le : (deg z.F u:ℝ) ≤ 2 := by exact_mod_cast (show deg z.F u ≤ 2 by omega)
    have eq := single_load z h u
    rw [load,su,sum_pair ne.symm] at eq
    linarith only [le,eq,both.2,z.petal_deficit u]
  have l := four x sx
  have r := four y sy
  omega

end Stars15.Wide
