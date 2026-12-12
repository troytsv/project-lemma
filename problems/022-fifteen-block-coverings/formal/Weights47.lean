import Core47

open Finset
namespace Stars15.Wide

noncomputable def tipCost (z : Wide) (q : Edge) : ℝ := ∑ p ∈ z.F, (extra q p:ℝ)*z.w p
def tipCount (z : Wide) (q : Edge) := ∑ p ∈ z.F, extra q p

private theorem tip_symm (z : Wide) (p q : Edge) (hp : p ∈ z.F) (hq : q ∈ z.G) :
    extra p q = extra q p := by
  have ne : p ≠ q := by
    intro e
    exact disjoint_left.mp z.disj_parts hp (e.symm ▸ hq)
  simp only [extra,ite_eq_right ne,ite_eq_right ne.symm,inter_comm q p]

/-- A repeated meeting with a quint consumes at least its weight in the
four-row budget. Here we keep the mass increment in that budget. -/
private theorem tip_unit (z : Wide) (q : Edge) (hq : q ∈ z.G) (p : Edge) (hp : p ∈ z.F)
    (contact : 0 < extra q p) : z.w p ≤ 5-(z.w q+z.delta)/3 := by
  have unit : (1:ℝ) ≤ extra p q := by rw [tip_symm z p q hp hq]; exact_mod_cast contact
  have le : z.w q ≤ ∑ r ∈ z.s, (extra p r:ℝ)*z.w r :=
    (le_mul_of_one_le_left (z.hw q (z.high_in hq)) unit).trans
      (single_le_sum (f := fun r => (extra p r:ℝ)*z.w r)
        (fun r hr => mul_nonneg (Nat.cast_nonneg _) (z.hw r hr)) (z.high_in hq))
  have paid := z.edge_charge p (z.in_s hp)
  norm_num [z.size_F hp] at paid
  linarith only [le,paid]

theorem tip47 (z : Wide) (h : Core47 z) (q : Edge) (hq : q ∈ z.G) :
    4*z.w q + (∑ r ∈ z.G, (extra q r:ℝ)*z.w r) + z.tipCost q = 153/4-z.delta ∧
    0 ≤ z.tipCost q ∧ z.tipCost q ≤ (z.tipCount q:ℝ)*(5-(z.w q+z.delta)/3) := by
  refine ⟨?_,?_,?_⟩
  · have row := z.accounted q (z.high_in hq)
    have tight : ∑ x ∈ q, z.slack x = 0 := sum_eq_zero fun x _ => sub_eq_zero.mpr (h.tight x).symm
    rw [tight,← z.combine] at row
    norm_num [h.quints q hq,h.cap] at row
    unfold tipCost
    linarith only [row]
  · exact sum_nonneg fun p hp => mul_nonneg (Nat.cast_nonneg _) (z.hw p (z.in_s hp))
  · unfold tipCost tipCount
    rw [Nat.cast_sum,sum_mul]
    apply sum_le_sum
    intro p hp
    by_cases zero : extra q p = 0
    · simp [zero]
    exact mul_le_mul_of_nonneg_left (tip_unit z q hq p hp (Nat.pos_of_ne_zero zero))
      (Nat.cast_nonneg _)

/-- Count the same contacts from the two sides, weighting each by the quint. -/
private theorem tip_switch (z : Wide) :
    (∑ q ∈ z.G, (z.tipCount q:ℝ)*z.w q) = z.highCost z.F := by
  unfold highCost tipCount
  simp only [Nat.cast_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro q hq
  rw [tip_symm z p q hp hq]

theorem extras47 (z : Wide) (h : Core47 z) :
    (∑ q ∈ z.G, z.tipCount q) ≤ 3 ∧
    (∑ q ∈ z.G, (z.tipCount q:ℝ)*z.w q) ≤ 15-20*z.delta ∧
    (∑ q ∈ z.G, z.tipCost q) ≤ 177/16 + 11/4*z.delta := by
  have price := (tip_switch z).trans_le h.price
  have count : (∑ q ∈ z.G, z.tipCount q) ≤ 3 := by
    by_contra! many
    have four : (4:ℝ) ≤ ∑ q ∈ z.G, (z.tipCount q:ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast (show 4 ≤ ∑ q ∈ z.G, z.tipCount q by omega)
    have pos : 0 ≤ 63/16-15/4*z.delta := by linarith only [h.delta]
    have total := sum_le_sum (s := z.G) (fun q hq => mul_le_mul_of_nonneg_left
      (h.weight q hq) (Nat.cast_nonneg (z.tipCount q)))
    rw [← sum_mul] at total
    linarith only [total,price,mul_le_mul_of_nonneg_right four pos,z.delta_nonneg]
  refine ⟨count,price,?_⟩
  let b := 5-((63/16-15/4*z.delta)+z.delta)/3
  have point (q : Edge) (hq : q ∈ z.G) : z.tipCost q ≤ (z.tipCount q:ℝ)*b := by
    exact (z.tip47 h q hq).2.2.trans (mul_le_mul_of_nonneg_left
      (by unfold b; linarith only [h.weight q hq]) (Nat.cast_nonneg _))
  have upper := sum_le_sum point
  rw [← sum_mul] at upper
  have cast : (∑ q ∈ z.G, (z.tipCount q:ℝ)) ≤ 3 := by rw [← Nat.cast_sum]; exact_mod_cast count
  have non : 0 ≤ b := by unfold b; linarith only [z.delta_nonneg]
  refine upper.trans ((mul_le_mul_of_nonneg_right cast non).trans ?_)
  unfold b
  linarith

end Stars15.Wide
