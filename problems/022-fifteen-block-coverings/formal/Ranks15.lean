import Boundary15

open Finset
namespace Stars15.Model
variable (z : Model)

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
    4 * (∑ q ∈ A, z.w q) ≤ (A.card:ℝ) * (39-z.delta) := by
  have hh := sum_le_sum (s := A) (fun q hq => z.quint_cap q (z.q_sub (h hq)) (z.q_size (h hq)))
  rwa [← mul_sum,sum_const,nsmul_eq_mul] at hh

theorem upper_H :
    4*(z.H-z.P) ≤ (z.Q.card:ℝ)*(39-z.delta) := by
  have le : (∑ q ∈ z.N, z.w q) ≤ z.P := by
    rw [← z.premium]
    apply sum_le_sum
    intro q hq
    have h : (6:ℝ) ≤ q.card := by exact_mod_cast z.n_size hq
    exact le_mul_of_one_le_left (z.hw q (z.high_in (z.n_sub hq))) (by linarith)
  have h : (∑ q ∈ z.Q, z.w q) + (∑ q ∈ z.N, z.w q) = z.H := z.ranks_sum z.w
  linarith [z.q_bound _ Subset.rfl]

theorem upper_const (n : ℕ) (small : z.Q.card ≤ n) :
    4*(z.H-z.P) ≤ (n:ℝ)*39 := by
  have le : (z.Q.card:ℝ) ≤ n := by exact_mod_cast small
  linarith [z.upper_H, mul_nonneg (Nat.cast_nonneg (α := ℝ) z.Q.card) z.delta_nonneg]

theorem all_quints (none : z.N.card = 0) :
    z.P = 0 ∧ (∀ q ∈ z.G, q.card = 5) ∧ (∑ q ∈ z.G, q.card) = z.G.card * 5 := by
  have empty := card_eq_zero.mp none
  have h (q : Edge) (hq : q ∈ z.G) : q.card = 5 := by
    rcases z.q_or_n hq with h|h
    · exact z.q_size h
    · simp [empty] at h
  refine ⟨?_,h,?_⟩
  · rw [← z.premium,empty,sum_empty]
  · rw [sum_congr (s₂ := z.G) (g := fun _ => 5) rfl h,sum_const,smul_eq_mul]

theorem mixed (one : z.N.card = 1) :
    ∃ q ∈ z.G, 6 ≤ q.card ∧ z.N = {q} ∧
      z.P = ((q.card:ℝ)-5)*z.w q ∧
      4*(z.H-z.w q) ≤ (z.Q.card:ℝ)*(39-z.delta) ∧
      (∑ p ∈ z.G, p.card) = z.Q.card * 5 + q.card := by
  obtain ⟨q,hq⟩ := card_eq_one.mp one
  have h : q ∈ z.N := hq.symm ▸ mem_singleton_self q
  refine ⟨q,z.n_sub h,z.n_size h,hq,?_,?_,?_⟩
  · rw [← z.premium,hq,sum_singleton]
  · have sub := z.ranks_sum z.w
    rw [hq,sum_singleton] at sub
    unfold H
    linarith [z.q_bound _ Subset.rfl]
  · rw [← z.ranks_sum,hq,sum_singleton]
    have e : (∑ p ∈ z.Q, p.card) = ∑ _p ∈ z.Q, 5 :=
      sum_congr rfl fun _ hp => z.q_size hp
    rw [e,sum_const,smul_eq_mul]

theorem other_quint (n : z.Q.card = 2) (b : Edge) (hb : z.N = {b})
    (p : Edge) (hp : p ∈ z.G) (ne : p ≠ b) :
    4*(z.H - z.w b - z.w p) ≤ 39 - z.delta := by
  have mem : p ∈ z.Q := by
    rcases z.q_or_n hp with h|h
    · exact h
    · simp [hb,ne] at h
  have low := z.q_bound (z.Q.erase p) (erase_subset _ _)
  rw [card_erase_of_mem mem,n] at low
  norm_num at low
  have sub := z.ranks_sum z.w
  rw [hb,sum_singleton] at sub
  unfold H
  linarith [add_sum_erase z.Q z.w mem]

theorem rank_upper (p : Edge) (hp : p ∈ z.G) : ((p.card:ℝ)-4)*z.w p ≤ 36-4*z.delta := by
  have low : ((p.card:ℝ)-5)*z.w p ≤ z.P := single_le_sum z.cost_nonneg hp
  have l : z.w p ≤ z.H := single_le_sum (fun q hq => z.hw q (z.high_in hq)) hp
  linarith [z.balance,z.S_nonneg]

end Stars15.Model
