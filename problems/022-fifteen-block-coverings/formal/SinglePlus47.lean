import Scalar47

open Finset
namespace Stars15.Wide

private theorem clean_lost (z : Wide) (q : Edge) (hq : q ∈ z.G) (x : Site)
    (hx : x ∈ q) (five : deg z.F x = 5) (one : z.tipCount q = 0) :
    5 ≤ lost z.F x := by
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


theorem scalar47 (z : Wide) (h : Core47 z) (q : Edge) (hq : q ∈ z.G)
    (single : ∃ x, star z.G x = {q}) :
    Scalar47 z.delta (z.w q) (z.tipCost q) (z.tipCount q) := by
  have w := z.single47 h q hq single
  have f := (z.tip47 h q hq).2
  refine ⟨w.1,w.2,?_,f.1,f.2⟩
  intro zero
  obtain ⟨x,s⟩ := single
  have hx : x ∈ q := (mem_filter.mp (show q ∈ star z.G x by rw [s]; simp)).2
  have high : load z.G z.w x = z.w q := by rw [load,s,sum_singleton]
  have eq := single_load z h x
  rw [high] at eq
  rcases (show deg z.F x ≤ 3 ∨ deg z.F x = 4 ∨ deg z.F x = 5 by
      have := h.degree x; omega) with f|f|f
  · have le : (deg z.F x:ℝ) ≤ 3 := by exact_mod_cast f
    linarith only [eq,le,z.petal_deficit x]
  · norm_num [f] at eq
    linarith only [eq,z.four_local x f]
  · norm_num [f] at eq
    have lost5 := clean_lost z q hq x hx f zero
    have small : z.D (star z.F x) ≤ 10 := by
      linarith only [z.local_le x,h.deficit,z.delta_nonneg]
    have pay := z.pay (star z.F x) (filter_subset _ _)
    have repeats := (z.local_repeat x z.deficit small).2
    have five : (5:ℝ) ≤ lost z.F x := by exact_mod_cast lost5
    linarith only [eq,pay,repeats,five,z.high_nonneg (star z.F x)]

end Stars15.Wide
