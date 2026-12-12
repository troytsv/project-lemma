import Physical15

open Finset
namespace Stars15.Model
variable (z : Model)

noncomputable def delta : ℝ := (∑ p ∈ z.s, z.w p) - 81
noncomputable def H : ℝ := ∑ p ∈ z.G, z.w p
noncomputable def P : ℝ := ∑ p ∈ z.G, ((p.card : ℝ)-5) * z.w p

theorem delta_nonneg : 0 ≤ z.delta := sub_nonneg.mpr z.hm

theorem in_s {p : Edge} (hp : p ∈ z.F) : p ∈ z.s := (mem_filter.mp hp).1
theorem high_in {p : Edge} (hp : p ∈ z.G) : p ∈ z.s := (mem_filter.mp hp).1
theorem size_F {p : Edge} (hp : p ∈ z.F) : p.card = 4 := (mem_filter.mp hp).2
theorem size_G {p : Edge} (hp : p ∈ z.G) : 5 ≤ p.card := (mem_filter.mp hp).2
theorem cost_nonneg (p : Edge) (hp : p ∈ z.G) : 0 ≤ ((p.card : ℝ)-5)*z.w p :=
  mul_nonneg (sub_nonneg.mpr (by exact_mod_cast z.size_G hp)) (z.hw p (z.high_in hp))
theorem P_nonneg : 0 ≤ z.P := sum_nonneg z.cost_nonneg
theorem d_nonneg : 0 ≤ z.D z.F := sum_nonneg z.deficit

theorem sum_over (p : Edge) :
    (∑ x ∈ p, load z.s z.w x) = ∑ q ∈ z.s, ((p ∩ q).card : ℝ) * z.w q := by
  simp only [load,star,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul]

theorem load_le (p : Edge) :
    (∑ q ∈ z.s, ((p ∩ q).card : ℝ) * z.w q) ≤ (p.card : ℝ) * 24 := by
  rw [← z.sum_over, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun x _ => z.hc x

theorem size_ge (p : Edge) (hp : p ∈ z.s) : 4 ≤ p.card := by
  have lower : (∑ q ∈ z.s, z.w q) ≤ (p.card : ℝ) * 24 := by
    refine le_trans ?_ (z.load_le p)
    apply sum_le_sum
    intro q hq
    have one : (1 : ℝ) ≤ (p ∩ q).card := by exact_mod_cast card_pos.mpr (z.hi p hp q hq)
    exact le_mul_of_one_le_left (z.hw q hq) one
  by_contra! small
  have three : (p.card : ℝ) ≤ 3 := by exact_mod_cast (show p.card ≤ 3 by omega)
  linarith [z.hm]

theorem disj_parts : Disjoint z.F z.G := by
  apply disjoint_left.mpr
  intro p hf hg
  have eq : p.card = 4 := (mem_filter.mp hf).2
  have gt : 4 < p.card := (mem_filter.mp hg).2
  omega

theorem all_parts : z.F ∪ z.G = z.s := by
  ext p
  simp only [F,G,mem_union,mem_filter]
  constructor
  · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
  · intro h
    have := z.size_ge p h
    by_cases eq : p.card = 4
    · exact Or.inl ⟨h,eq⟩
    · exact Or.inr ⟨h,by omega⟩

theorem sizes : z.F.card + z.G.card = z.s.card := by
  rw [← card_union_of_disjoint z.disj_parts,z.all_parts]

theorem combine (f : Edge → ℝ) :
    (∑ p ∈ z.F, f p) + (∑ p ∈ z.G, f p) = ∑ p ∈ z.s, f p := by
  rw [← sum_union z.disj_parts,z.all_parts]

theorem accounting : z.D z.F + 81 + z.delta = 5 * (z.F.card:ℝ) + z.H := by
  unfold D H delta
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  linarith [z.combine z.w]

theorem balance : z.S + z.P + z.H + 4*z.delta = 36 := by
  have total := z.sum_over univ
  simp only [univ_inter] at total
  rw [← z.combine] at total
  have linear : (∑ p ∈ z.F, (p.card:ℝ)*z.w p) = 4*∑ p ∈ z.F, z.w p := by
    rw [mul_sum]
    exact sum_congr rfl (fun p hp => by norm_num [z.size_F hp])
  unfold S slack P H delta
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul,card_univ,Fintype.card_fin,
    sub_mul, ← mul_sum]
  push_cast
  linarith [z.combine z.w]

theorem edge_charge (p : Edge) (hp : p ∈ z.s) :
    (∑ q ∈ z.s, (extra p q : ℝ) * z.w q) + ((p.card:ℝ)-1)*z.w p ≤
      24*(p.card:ℝ)-81-z.delta := by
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
  have bound := z.load_le p
  rw [sum_congr rfl term,sum_add_distrib,sum_add_distrib] at bound
  simp only [sum_ite_eq,ite_eq_left hp] at bound
  unfold delta
  linarith

theorem weight_cap (p : Edge) (hp : p ∈ z.s) :
    ((p.card:ℝ)-1)*z.w p ≤ 24*(p.card:ℝ)-81-z.delta :=
  le_trans (le_add_of_nonneg_left (sum_nonneg fun q hq =>
    mul_nonneg (Nat.cast_nonneg _) (z.hw q hq))) (z.edge_charge p hp)

theorem four_cap (p : Edge) (hp : p ∈ z.F) : 3*z.w p ≤ 15-z.delta := by
  have h := z.weight_cap p (z.in_s hp)
  norm_num [z.size_F hp] at h
  linarith

theorem quint_cap (p : Edge) (hp : p ∈ z.G) (r : p.card = 5) : 4*z.w p ≤ 39-z.delta := by
  have h := z.weight_cap p (z.high_in hp)
  norm_num [r] at h
  linarith

theorem sext_cap (p : Edge) (hp : p ∈ z.G) (r : p.card = 6) : 5*z.w p ≤ 63-z.delta := by
  have h := z.weight_cap p (z.high_in hp)
  norm_num [r] at h
  linarith

theorem d_min : z.delta * (z.F.card:ℝ) ≤ 3 * z.D z.F := by
  have h := sum_le_sum (s := z.F) (fun p hp =>
    (show z.delta ≤ 3*(5-z.w p) by linarith [z.four_cap p hp]))
  rw [sum_const,nsmul_eq_mul,← mul_sum,mul_comm] at h
  exact h

theorem total_tight (tight : ∀ i, load z.s z.w i = 24) : z.S = 0 := by
  simp [S,slack,tight]

end Stars15.Model
