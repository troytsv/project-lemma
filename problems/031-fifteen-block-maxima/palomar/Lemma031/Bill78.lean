module

public import Lemma031.Rank78

@[expose] public section

open Finset
namespace Stars15.Frame78
variable (z : Frame78)

noncomputable def tipCost (q : Edge) : ℝ := ∑ p ∈ z.F, (extra q p:ℝ)*z.w p
def tipCount (q : Edge) := ∑ p ∈ z.F, extra q p

/-- A repeated meeting with a quint consumes at least its weight in the
four-row budget. Here we keep the mass increment in that budget. -/
private theorem tip_unit (q : Edge) (hq : q ∈ z.G) (p : Edge) (hp : p ∈ z.F)
    (contact : 0 < extra q p) : z.w p ≤ 17-(z.w q+z.delta)/3 := by
  have unit : (1:ℝ) ≤ extra p q := by rw [ef p q]; exact_mod_cast contact
  have le : z.w q ≤ ∑ r ∈ z.s, (extra p r:ℝ)*z.w r :=
    (le_mul_of_one_le_left (z.hw q (z.high_in hq)) unit).trans
      (single_le_sum (f := fun r => (extra p r:ℝ)*z.w r)
        (fun r hr => mul_nonneg (Nat.cast_nonneg _) (z.hw r hr)) (z.high_in hq))
  have paid := z.edge_charge p (z.in_s hp)
  norm_num [z.size_F hp] at paid
  linarith only [le,paid]

theorem tip78 (q : Edge) (hq : q ∈ z.G) :
    4*z.w q + (∑ r ∈ z.G, (extra q r:ℝ)*z.w r) + z.tipCost q = 129-z.delta ∧
    0 ≤ z.tipCost q ∧ z.tipCost q ≤ (z.tipCount q:ℝ)*(17-(z.w q+z.delta)/3) := by
  refine ⟨?_,?_,?_⟩
  · have row := z.accounted q (z.high_in hq)
    have tight : ∑ x ∈ q, z.slack x = 0 := sum_eq_zero fun x _ => sub_eq_zero.mpr (z.equality x).symm
    rw [tight,← z.combine] at row
    norm_num [z.quints q hq] at row
    unfold tipCost
    linarith only [row]
  · exact sum_nonneg fun p hp => mul_nonneg (Nat.cast_nonneg _) (z.hw p (z.in_s hp))
  · unfold tipCost tipCount
    rw [Nat.cast_sum,sum_mul]
    apply sum_le_sum
    intro p hp
    by_cases zero : extra q p = 0
    · simp [zero]
    exact mul_le_mul_of_nonneg_left (z.tip_unit q hq p hp (Nat.pos_of_ne_zero zero))
      (Nat.cast_nonneg _)

/-- Count the same contacts from the two sides, weighting each by the quint. -/
theorem tip_price :
    (∑ q ∈ z.G, (z.tipCount q:ℝ)*z.w q) = z.highCost z.F := by
  unfold highCost tipCount
  simp only [Nat.cast_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro q hq
  rw [ef p q]

theorem tip_total : z.repeatCost z.G + (∑ q ∈ z.G, z.tipCost q) = 141+11*z.delta := by
  have u := sum_congr rfl (fun q hq => (z.tip78 q hq).1)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,z.full] at u
  change 4*z.H + z.repeatCost z.G + _ = _ at u
  norm_num at u
  linarith [z.all_mass]

theorem minimum (q : Edge) (hq : q ∈ z.G) : 14-4*z.delta ≤ z.w q := by
  by_contra! small
  have four : (z.G.erase q).card = 4 := by rw [card_erase_of_mem hq,z.full]
  have total : z.w q + (∑ p ∈ z.G.erase q, z.w p) = z.H := add_sum_erase _ _ hq
  obtain ⟨x,hx⟩ := z.missed_site ((erase_subset _ _).trans z.GQ) four
    (by linarith [z.all_mass,z.dn])
  have sub : star z.G x ⊆ ({q} : Family) := by
    intro p hp
    rw [mem_singleton]
    by_contra ne
    have u := mem_filter.mp hp
    have v : p ∈ star (z.G.erase q) x := mem_filter.mpr ⟨mem_erase.mpr ⟨ne,u.1⟩,u.2⟩
    simp [hx] at v
  have u := eq_of_subset_of_card_le sub (by rw [card_singleton];exact z.minG x)
  have lb := z.coverG x
  rw [load,u,sum_singleton] at lb
  linarith [z.dn]

theorem price : (∑ q ∈ z.G, (z.tipCount q:ℝ)*z.w q) ≤ 38-30*z.delta := by
  rw [z.tip_price]
  linarith [z.ten_price,z.ten_budget,z.P_nonneg,z.S_nonneg]

theorem tips : (∑ q ∈ z.G, z.tipCount q) ≤ 2 := by
  by_contra! many
  have three : (3:ℝ) ≤ ∑ q ∈ z.G, (z.tipCount q:ℝ) := by
    rw [← Nat.cast_sum]
    exact_mod_cast (show 3 ≤ ∑ q ∈ z.G, z.tipCount q by omega)
  have pos : 0 ≤ 14-4*z.delta := by linarith [z.du]
  have total := sum_le_sum (s := z.G) (fun q hq => mul_le_mul_of_nonneg_left
    (z.minimum q hq) (Nat.cast_nonneg (z.tipCount q)))
  rw [← sum_mul] at total
  linarith only [total,z.price,mul_le_mul_of_nonneg_right three pos,z.dn]

theorem tip_upper : (∑ q ∈ z.G, z.tipCost q) ≤ 74/3 + 2*z.delta := by
  let b := 17-((14-4*z.delta)+z.delta)/3
  have point (q : Edge) (hq : q ∈ z.G) : z.tipCost q ≤ (z.tipCount q:ℝ)*b := by
    exact (z.tip78 q hq).2.2.trans (mul_le_mul_of_nonneg_left
      (by unfold b; linarith only [z.minimum q hq]) (Nat.cast_nonneg _))
  have upper := sum_le_sum point
  rw [← sum_mul] at upper
  have cast : (∑ q ∈ z.G, (z.tipCount q:ℝ)) ≤ 2 := by rw [← Nat.cast_sum]; exact_mod_cast z.tips
  have non : 0 ≤ b := by unfold b; linarith only [z.dn]
  refine upper.trans ((mul_le_mul_of_nonneg_right cast non).trans ?_)
  unfold b
  linarith

end Stars15.Frame78
