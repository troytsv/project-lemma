import Base47
open Finset
namespace Stars15.Wide
variable (z : Wide)

/-- Subtract one compulsory meeting with each member, retaining all unused load. -/
theorem accounted (p : Edge) (hp : p ∈ z.s) :
    (∑ q ∈ z.s, (extra p q : ℝ) * z.w q) + ((p.card:ℝ)-1)*z.w p +
      (∑ x ∈ p, z.slack x) = z.C*(p.card:ℝ)-(4*z.C-15)-z.delta := by
  have term (q : Edge) (hq : q ∈ z.s) :
      ((p ∩ q).card : ℝ) * z.w q =
        (extra p q : ℝ) * z.w q + z.w q + (if p = q then ((p.card:ℝ)-1)*z.w p else 0) := by
    by_cases same : p = q
    · subst q
      simp [extra]
      ring
    · have pos : 1 ≤ (p ∩ q).card := card_pos.mpr (z.hi p hp q hq)
      rw [extra,ite_eq_right same,ite_eq_right same,Nat.cast_sub pos,Nat.cast_one]
      ring
  have h := z.sum_over p
  rw [sum_congr rfl term,sum_add_distrib,sum_add_distrib] at h
  simp only [sum_ite_eq,ite_eq_left hp] at h
  unfold slack delta
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,h]
  ring

theorem charge_slack (x : Site) (p : Edge) (hp : p ∈ star z.F x) :
    (∑ q ∈ z.s, (extra p q : ℝ) * z.w q) + z.slack x ≤ 3 * (5 - z.w p) := by
  obtain ⟨f,hx⟩ := z.petals_mem.mp hp
  have lo : z.slack x ≤ ∑ y ∈ p, z.slack y :=
    single_le_sum (f := z.slack) (fun i _ => z.slack_nonneg i) hx
  have h := z.accounted p (z.in_s f)
  norm_num [z.size_F f] at h
  linarith [z.delta_nonneg]

theorem pay_slack (x : Site) :
    z.repeatCost (star z.F x) + z.highCost (star z.F x) +
      (deg z.F x : ℝ)*z.slack x ≤ 3*z.D (star z.F x) := by
  have sub : star z.F x ⊆ z.F := filter_subset _ _
  have sep := z.disj_parts.mono_left sub
  have inc : star z.F x ∪ z.G ⊆ z.s :=
    union_subset (sub.trans (filter_subset _ _)) (filter_subset _ _)
  unfold repeatCost highCost D deg
  rw [← nsmul_eq_mul, ← sum_const, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro p hp
  rw [← sum_union sep]
  exact le_trans (add_le_add (sum_le_sum_of_subset_of_nonneg inc
    (fun q hq _ => mul_nonneg (Nat.cast_nonneg _) (z.hw q hq))) le_rfl) (z.charge_slack x p hp)
end Stars15.Wide
