import Triple47
import Weights47

open Finset
namespace Stars15.Wide
variable (z : Wide)

theorem quint_total47 (h : Core47 z) :
    z.repeatCost z.G + (∑ q ∈ z.G, z.tipCost q) = 177/4 + 11*z.delta := by
  have s := sum_congr (s₁ := z.G) rfl (fun q hq => (z.tip47 h q hq).1)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,h.five] at s
  change 4 * z.H + z.repeatCost z.G + ∑ q ∈ z.G, z.tipCost q =
    ((5:ℕ):ℝ)*(153/4-z.delta) at s
  norm_num at s
  linarith [h.mass]

theorem repeat_pair47 (h : Core47 z) (p q : Edge) (hp : p ∈ z.G) (hq : q ∈ z.G)
    (pos : 1 ≤ extra p q) : z.w p + z.w q ≤ 153/10 := by
  have unit (u v : Edge) (hu : u ∈ z.G) (hv : v ∈ z.G)
      (ok : 1 ≤ extra u v) : 4*z.w u + z.w v ≤ 153/4 := by
    have le : z.w v ≤ ∑ r ∈ z.G, (extra u r:ℝ)*z.w r :=
      (le_mul_of_one_le_left (z.hw v (z.high_in hv)) (Nat.one_le_cast.mpr ok)).trans
        (single_le_sum (f := fun r => (extra u r:ℝ)*z.w r)
          (fun r hr => mul_nonneg (Nat.cast_nonneg _) (z.hw r (z.high_in hr))) hv)
    have row := z.tip47 h u hu
    linarith [row.1,row.2.1,z.delta_nonneg]
  have symm : extra q p = extra p q := by simp only [extra,inter_comm q p,eq_comm (a:=q)]
  linarith [unit p q hp hq pos,unit q p hq hp (symm.symm ▸ pos)]

theorem repeat_total47 (h : Core47 z) :
    2*z.repeatCost z.G ≤ (ordered z.G:ℝ)*(153/10) := by
  have symm (p q : Edge) : extra q p = extra p q := by
    by_cases e : p = q
    · rw [e]
    simp only [extra,ite_eq_right e,ite_eq_right (Ne.symm e),inter_comm q p]
  have rev : z.repeatCost z.G = ∑ p ∈ z.G, ∑ q ∈ z.G, (extra p q:ℝ)*z.w p := by
    rw [repeatCost,sum_comm]
    exact sum_congr rfl (fun p _ => sum_congr rfl (fun q _ => by rw [symm p q]))
  rw [two_mul]
  calc
    _ = ∑ p ∈ z.G, ∑ q ∈ z.G, (extra p q:ℝ)*(z.w p+z.w q) := by
      simp only [mul_add,sum_add_distrib]
      rw [← rev]
      rfl
    _ ≤ ∑ p ∈ z.G, ∑ q ∈ z.G, (extra p q:ℝ)*(153/10) := by
      apply sum_le_sum
      intro p hp
      apply sum_le_sum
      intro q hq
      by_cases a : extra p q = 0
      · simp [a]
      exact mul_le_mul_of_nonneg_left (z.repeat_pair47 h p q hp hq (by omega)) (by positivity)
    _ = _ := by simp only [ordered,Nat.cast_sum,sum_mul]

theorem many_triples47 (h : Core47 z) :
    3 ≤ (univ.filter (fun x => deg z.G x = 3)).card := by
  by_contra! lt
  have ct := (z.count_sites47 h).2
  have j : (ordered z.G:ℝ) ≤ 4 := by exact_mod_cast (show ordered z.G ≤ 4 by omega)
  linarith [z.repeat_total47 h,z.quint_total47 h,(z.extras47 h).2.2,z.delta_nonneg]

#print axioms many_triples47
end Stars15.Wide
