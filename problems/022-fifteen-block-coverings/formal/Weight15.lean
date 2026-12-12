import Core15

open Finset
namespace Stars15.Model

variable (z : Model)

private theorem sum_loads (p : Edge) :
    (∑ x ∈ p, load z.s z.w x) = ∑ q ∈ z.s, ((p ∩ q).card : ℝ) * z.w q := by
  simp only [load,star,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul]

private theorem load_bound (p : Edge) :
    (∑ q ∈ z.s, ((p ∩ q).card : ℝ) * z.w q) ≤ (p.card : ℝ) * 24 := by
  rw [← z.sum_loads, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun x _ => z.hc x

private theorem rank_min (p : Edge) (hp : p ∈ z.s) : 4 ≤ p.card := by
  have lower : (∑ q ∈ z.s, z.w q) ≤ (p.card : ℝ) * 24 := by
    refine le_trans ?_ (z.load_bound p)
    apply sum_le_sum
    intro q hq
    have one : (1 : ℝ) ≤ (p ∩ q).card := by exact_mod_cast card_pos.mpr (z.hi p hp q hq)
    exact le_mul_of_one_le_left (z.hw q hq) one
  by_contra! small
  have three : (p.card : ℝ) ≤ 3 := by exact_mod_cast (show p.card ≤ 3 by omega)
  linarith [z.hm]

private theorem separate : Disjoint z.F z.G := by
  apply disjoint_left.mpr
  intro p hf hg
  have eq : p.card = 4 := (mem_filter.mp hf).2
  have gt : 4 < p.card := (mem_filter.mp hg).2
  omega

private theorem split_sum (f : Edge → ℝ) :
    (∑ p ∈ z.F, f p) + (∑ p ∈ z.G, f p) = ∑ p ∈ z.s, f p := by
  have eq : z.F ∪ z.G = z.s := by
    ext p
    simp only [F,G,mem_union,mem_filter]
    constructor
    · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
    · intro h
      have := z.rank_min p h
      by_cases eq : p.card = 4
      · exact Or.inl ⟨h,eq⟩
      · exact Or.inr ⟨h,by omega⟩
  rw [← sum_union z.separate,eq]

theorem parts (x : Site) : load z.F z.w x + load z.G z.w x = load z.s z.w x := by
  simp only [load,star,sum_filter]
  exact z.split_sum _

/-- Split the load on a four into one compulsory intersection per edge,
three additional copies of its own weight, and the off-diagonal charges. -/
private theorem charge (p : Edge) (hp : p ∈ z.F) :
    (∑ q ∈ z.s, (extra p q : ℝ) * z.w q) ≤ 3 * (5 - z.w p) := by
  obtain ⟨ps,rank⟩ := mem_filter.mp hp
  have term (q : Edge) (hq : q ∈ z.s) :
      ((p ∩ q).card : ℝ) * z.w q =
        (extra p q : ℝ) * z.w q + z.w q + (if p = q then 3 * z.w p else 0) := by
    by_cases same : p = q
    · subst q
      norm_num [extra,rank]
      ring
    · have pos : 1 ≤ (p ∩ q).card := card_pos.mpr (z.hi p ps q hq)
      rw [extra,ite_eq_right same,ite_eq_right same,Nat.cast_sub pos,Nat.cast_one]
      ring
  have bound := z.load_bound p
  rw [sum_congr rfl term,sum_add_distrib,sum_add_distrib,rank] at bound
  norm_num [ps] at bound
  linarith [z.hm]

theorem deficit (p : Edge) (hp : p ∈ z.F) : 0 ≤ 5 - z.w p := by
  have nonneg : 0 ≤ ∑ q ∈ z.s, (extra p q : ℝ) * z.w q :=
    sum_nonneg fun q hq => mul_nonneg (Nat.cast_nonneg _) (z.hw q hq)
  linarith [z.charge p hp]

theorem pay (A : Family) (sub : A ⊆ z.F) :
    z.repeatCost A + z.highCost A ≤ 3 * z.D A := by
  have sep : Disjoint A z.G := z.separate.mono_left sub
  have inc : A ∪ z.G ⊆ z.s :=
    union_subset (sub.trans (filter_subset _ _)) (filter_subset _ _)
  unfold repeatCost highCost D
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro p hp
  rw [← sum_union sep]
  exact le_trans (sum_le_sum_of_subset_of_nonneg inc
    (fun q hq _ => mul_nonneg (Nat.cast_nonneg _) (z.hw q hq))) (z.charge p (sub hp))

/-- Every higher edge costs at least five units of load per unit of mass. -/
theorem budget (ten : z.F.card = 10) : z.D z.F + z.S ≤ 5 := by
  have lower : (∑ p ∈ z.s, (p.card : ℝ) * z.w p) ≥
      4 * (∑ p ∈ z.F, z.w p) + 5 * (∑ p ∈ z.G, z.w p) := by
    rw [← z.split_sum, mul_sum, mul_sum]
    apply add_le_add
    · apply sum_le_sum
      intro p hp
      have hr : p.card = 4 := (mem_filter.mp hp).2
      norm_num [hr]
    · apply sum_le_sum
      intro p hp
      have hr : 4 < p.card := (mem_filter.mp hp).2
      have r : (5 : ℝ) ≤ p.card := by exact_mod_cast (show 5 ≤ p.card by omega)
      exact mul_le_mul_of_nonneg_right r (z.hw p (mem_filter.mp hp).1)
  have total := z.sum_loads univ
  simp only [univ_inter] at total
  have mass := z.split_sum z.w
  norm_num [D,S,slack,sum_sub_distrib,ten]
  linarith [z.hm]


end Stars15.Model
