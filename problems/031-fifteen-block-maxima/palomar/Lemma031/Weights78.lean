module

public import Lemma031.Count15

@[expose] public section

/- Adapted from the row and slot identities of Paper 022, in the normalization
   needed at the two integer boundaries. -/
open Finset
namespace Stars15

def Linear78 (A : Family) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, p ≠ q → (p ∩ q).card = 1

structure Frame78 where
  s : Family
  w : Edge → ℝ
  hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty
  pos : ∀ p ∈ s, 0 < w p
  hm : 261 ≤ ∑ p ∈ s, w p
  hc : ∀ x, load s w x ≤ 78
  bound : s.card ≤ 15
  tight : s.card = 15 → ∀ x, load s w x = 78
  count : 9 ≤ (s.filter fun p => p.card = 4).card
  valid : ∀ A : Family, A ⊆ s → (∀ p ∈ A, p.card = 4) → Linear78 A →
    A.card ≠ 9 ∧ (A.card = 8 → ¬∀ x, deg A x ≤ 3)

namespace Frame78
variable (z : Frame78)

theorem hw (p : Edge) (hp : p ∈ z.s) : 0 ≤ z.w p := (z.pos p hp).le

def F := z.s.filter (fun p => p.card = 4)
def G := z.s.filter (fun p => 4 < p.card)
noncomputable def D (A : Family) : ℝ := ∑ p ∈ A, (17-z.w p)
noncomputable def slack (x : Site) := (78:ℝ) - load z.s z.w x
noncomputable def S : ℝ := ∑ x, z.slack x
noncomputable def highCost (A : Family) : ℝ :=
  ∑ p ∈ A, ∑ q ∈ z.G, (extra p q : ℝ) * z.w q
noncomputable def repeatCost (A : Family) : ℝ :=
  ∑ p ∈ A, ∑ q ∈ A, (extra p q : ℝ) * z.w q

noncomputable def delta : ℝ := (∑ p ∈ z.s, z.w p) - 261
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

theorem sum_over (p : Edge) :
    (∑ x ∈ p, load z.s z.w x) = ∑ q ∈ z.s, ((p ∩ q).card : ℝ) * z.w q := by
  simp only [load,star,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul]

theorem load_le (p : Edge) :
    (∑ q ∈ z.s, ((p ∩ q).card : ℝ) * z.w q) ≤ (p.card : ℝ) * (78:ℝ) := by
  rw [← z.sum_over, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun x _ => z.hc x

theorem size_ge (p : Edge) (hp : p ∈ z.s) : 4 ≤ p.card := by
  have lower : (∑ q ∈ z.s, z.w q) ≤ (p.card : ℝ) * (78:ℝ) := by
    refine le_trans ?_ (z.load_le p)
    apply sum_le_sum
    intro q hq
    have one : (1 : ℝ) ≤ (p ∩ q).card := by exact_mod_cast card_pos.mpr (z.hi p hp q hq)
    exact le_mul_of_one_le_left (z.hw q hq) one
  by_contra! small
  have three : (p.card : ℝ) ≤ 3 := by exact_mod_cast (show p.card ≤ 3 by omega)
  have upper := mul_le_mul_of_nonneg_right three (show 0 ≤ (78:ℝ) by norm_num)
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

theorem accounting : z.D z.F + 261 + z.delta = 17 * (z.F.card:ℝ) + z.H := by
  unfold D H delta
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  linarith [z.combine z.w]

theorem balance : z.S + z.P + z.H + 4*z.delta = 126 := by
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
      (78:ℝ)*(p.card:ℝ)-261-z.delta := by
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
    ((p.card:ℝ)-1)*z.w p ≤ (78:ℝ)*(p.card:ℝ)-261-z.delta :=
  le_trans (le_add_of_nonneg_left (sum_nonneg fun q hq =>
    mul_nonneg (Nat.cast_nonneg _) (z.hw q hq))) (z.edge_charge p hp)

theorem four_cap (p : Edge) (hp : p ∈ z.F) : 3*z.w p ≤ 51-z.delta := by
  have h := z.weight_cap p (z.in_s hp)
  norm_num [z.size_F hp] at h
  linarith

theorem quint_cap (p : Edge) (hp : p ∈ z.G) (r : p.card = 5) : 4*z.w p ≤ 129-z.delta := by
  have h := z.weight_cap p (z.high_in hp)
  norm_num [r] at h
  linarith

theorem deficit (p : Edge) (hp : p ∈ z.F) : 0 ≤ 17 - z.w p := by
  linarith [z.four_cap p hp, z.delta_nonneg]

theorem d_nonneg : 0 ≤ z.D z.F := sum_nonneg z.deficit

theorem parts (x : Site) : load z.F z.w x + load z.G z.w x = load z.s z.w x := by
  simp only [load,star,sum_filter]
  exact z.combine _

theorem charge (p : Edge) (hp : p ∈ z.F) :
    (∑ q ∈ z.s, (extra p q : ℝ) * z.w q) ≤ 3 * (17 - z.w p) := by
  have h := z.edge_charge p (z.in_s hp)
  norm_num [z.size_F hp] at h
  linarith [z.delta_nonneg]

theorem pay (A : Family) (sub : A ⊆ z.F) :
    z.repeatCost A + z.highCost A ≤ 3 * z.D A := by
  have sep : Disjoint A z.G := z.disj_parts.mono_left sub
  have inc : A ∪ z.G ⊆ z.s :=
    union_subset (sub.trans (filter_subset _ _)) (filter_subset _ _)
  unfold repeatCost highCost D
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro p hp
  rw [← sum_union sep]
  exact le_trans (sum_le_sum_of_subset_of_nonneg inc
    (fun q hq _ => mul_nonneg (Nat.cast_nonneg _) (z.hw q hq))) (z.charge p (sub hp))

theorem petals_mem {x : Site} {p : Edge} :
    p ∈ star z.F x ↔ p ∈ z.F ∧ x ∈ p := mem_filter

theorem slack_nonneg (x : Site) : 0 ≤ z.slack x := sub_nonneg.mpr (z.hc x)
theorem slack_le (x : Site) : z.slack x ≤ z.S :=
  single_le_sum (f := z.slack) (fun i _ => z.slack_nonneg i) (mem_univ x)
theorem S_nonneg : 0 ≤ z.S := sum_nonneg fun x _ => z.slack_nonneg x
theorem local_le (x : Site) : z.D (star z.F x) ≤ z.D z.F :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p hp _ => z.deficit p hp)

def Q : Family := z.G.filter (fun q => q.card = 5)
def N : Family := z.G.filter (fun q => 5 < q.card)

theorem q_sub : z.Q ⊆ z.G := filter_subset _ _
theorem n_sub : z.N ⊆ z.G := filter_subset _ _
theorem q_size {q : Edge} (h : q ∈ z.Q) : q.card = 5 := (mem_filter.mp h).2
theorem n_size {q : Edge} (h : q ∈ z.N) : 6 ≤ q.card := (mem_filter.mp h).2

theorem q_or_n {q : Edge} (h : q ∈ z.G) : q ∈ z.Q ∨ q ∈ z.N := by
  rcases eq_or_lt_of_le (z.size_G h) with e|e
  · exact Or.inl (mem_filter.mpr ⟨h,e.symm⟩)
  · exact Or.inr (mem_filter.mpr ⟨h,e⟩)

theorem disjoint_QN : Disjoint z.Q z.N := by
  apply disjoint_left.mpr
  intro p h k
  have := z.q_size h
  have := z.n_size k
  omega

theorem ranks_union : z.Q ∪ z.N = z.G := by
  apply Subset.antisymm (union_subset z.q_sub z.n_sub)
  exact fun _ hp => mem_union.mpr (z.q_or_n hp)

theorem ranks_card : z.Q.card + z.N.card = z.G.card := by
  rw [← card_union_of_disjoint z.disjoint_QN,z.ranks_union]

theorem ranks_sum {α : Type} [AddCommMonoid α] (f : Edge → α) :
    (∑ q ∈ z.Q, f q) + (∑ q ∈ z.N, f q) = ∑ q ∈ z.G, f q := by
  rw [← sum_union z.disjoint_QN,z.ranks_union]

theorem premium : (∑ q ∈ z.N, ((q.card:ℝ)-5)*z.w q) = z.P := by
  unfold P
  rw [← z.ranks_sum]
  have zero : (∑ q ∈ z.Q, ((q.card:ℝ)-5)*z.w q) = 0 :=
    sum_eq_zero (fun q hq => by norm_num [z.q_size hq])
  rw [zero,zero_add]

theorem q_bound (A : Family) (h : A ⊆ z.Q) :
    4 * (∑ q ∈ A, z.w q) ≤ (A.card:ℝ) * (129-z.delta) := by
  have hh := sum_le_sum (s := A) (fun q hq => z.quint_cap q (z.q_sub (h hq)) (z.q_size (h hq)))
  rwa [← mul_sum,sum_const,nsmul_eq_mul] at hh

theorem upper_H :
    4*(z.H-z.P) ≤ (z.Q.card:ℝ)*(129-z.delta) := by
  have le : (∑ q ∈ z.N, z.w q) ≤ z.P := by
    rw [← z.premium]
    apply sum_le_sum
    intro q hq
    have h : (6:ℝ) ≤ q.card := by exact_mod_cast z.n_size hq
    exact le_mul_of_one_le_left (z.hw q (z.high_in (z.n_sub hq))) (by linarith)
  have h : (∑ q ∈ z.Q, z.w q) + (∑ q ∈ z.N, z.w q) = z.H := z.ranks_sum z.w
  linarith [z.q_bound _ Subset.rfl]

theorem upper_const (n : ℕ) (small : z.Q.card ≤ n) :
    4*(z.H-z.P) ≤ (n:ℝ)*129 := by
  have le : (z.Q.card:ℝ) ≤ n := by exact_mod_cast small
  linarith [z.upper_H, mul_nonneg (Nat.cast_nonneg (α := ℝ) z.Q.card) z.delta_nonneg]

end Frame78
end Stars15
