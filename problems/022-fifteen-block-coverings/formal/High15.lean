import Ranks15
import Union15

open Finset
namespace Stars15.Model
variable (z : Model)

/-- No single high edge can carry more than the bound for a six-set,
since larger sets cost at least three units of excess load per unit of weight. -/
theorem high_weight (q : Edge) (hq : q ∈ z.G) : 5*z.w q ≤ 63 := by
  have r := z.size_G hq
  obtain a|b|c : q.card = 5 ∨ q.card = 6 ∨ 7 ≤ q.card := by omega
  · linarith [z.quint_cap q hq a,z.delta_nonneg]
  · linarith [z.sext_cap q hq b,z.delta_nonneg]
  have ge : (7:ℝ) ≤ q.card := by exact_mod_cast c
  have h := mul_le_mul_of_nonneg_right ge (z.hw q (z.high_in hq))
  linarith [z.rank_upper q hq,z.delta_nonneg]

theorem high_count : 5*z.H ≤ (z.G.card:ℝ)*63 := by
  have h := sum_le_sum z.high_weight
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h
  exact h

private theorem thirteen (t : z.F.card = 13) (bound : z.s.card ≤ 15)
    (full : z.s.card = 15 → ∀ x, load z.s z.w x = 24) : False := by
  have acc := z.accounting
  norm_num [t] at acc
  have b := z.balance
  have dn := z.delta_nonneg
  have dd := z.d_nonneg
  have sizes := z.sizes
  have h : z.G.card = 2 := by
    by_contra! fail
    have r : (z.G.card:ℝ) ≤ 1 := by exact_mod_cast (show z.G.card ≤ 1 by omega)
    linarith [z.high_count]
  have tight := full (by omega)
  have zero := z.total_tight tight
  have rc := z.ranks_card
  obtain n|n|n : z.Q.card = 0 ∨ z.Q.card = 1 ∨ z.Q.card = 2 := by omega
  · have cap := z.upper_const 0 (by omega)
    norm_num at cap
    exact z.no_little (by omega) (by linarith) (by linarith)
  · obtain ⟨q,hq,r,_,p,m,sum⟩ := z.mixed (by omega)
    norm_num [n] at m sum
    have c : 25/4 + z.D z.F ≤ z.w q := by linarith
    have hi : q.card ≤ 9 := by
      by_contra! bad
      have r10 : (10:ℝ) ≤ q.card := by exact_mod_cast (show 10 ≤ q.card by omega)
      have nn := mul_le_mul_of_nonneg_right r10 (z.hw q (z.high_in hq))
      linarith [z.rank_upper q hq]
    have ge : (6:ℝ) ≤ q.card := by exact_mod_cast r
    have pc : z.w q ≤ z.P := by
      rw [p]
      exact le_mul_of_one_le_left (z.hw q (z.high_in hq)) (by linarith)
    have cov := z.high_cover tight (by linarith)
    have := z.union_size cov
    omega
  · have cap := z.upper_const 2 (by omega)
    norm_num at cap
    have none := (z.all_quints (by omega)).1
    have floorD := z.d_min
    norm_num [t] at floorD
    linarith

private theorem twelve (t : z.F.card = 12) (bound : z.s.card ≤ 15)
    (full : z.s.card = 15 → ∀ x, load z.s z.w x = 24) : False := by
  have acc := z.accounting
  norm_num [t] at acc
  have b := z.balance
  have sn := z.S_nonneg
  have dn := z.delta_nonneg
  have dd := z.d_nonneg
  have sizes := z.sizes
  have rc := z.ranks_card
  have minq : 2 ≤ z.Q.card := by
    by_contra! fail
    have cap := z.upper_const 1 (by omega)
    norm_num at cap
    exact z.no_little (by omega) (by linarith) (by linarith)
  have h : z.G.card = 3 := by
    by_contra! fail
    have cap := z.upper_const 2 (by omega)
    norm_num at cap
    have none := (z.all_quints (by omega)).1
    linarith
  have tight := full (by omega)
  have zero := z.total_tight tight
  have q2 : z.Q.card = 2 := by
    by_contra! fail
    have none := (z.all_quints (by omega)).1
    have cap := z.upper_H
    have e : z.Q.card = 3 := by omega
    norm_num [e] at cap
    have floorD := z.d_min
    norm_num [t] at floorD
    linarith
  obtain ⟨q,hq,r,n,p,m,sum⟩ := z.mixed (by omega)
  norm_num [q2] at m sum
  have c : 3/2 + z.D z.F ≤ z.w q := by linarith
  have qw := z.hw q (z.high_in hq)
  have pc : z.w q ≤ z.P := by
    have ge : (6:ℝ) ≤ q.card := by exact_mod_cast r
    rw [p]
    exact le_mul_of_one_le_left qw (by linarith)
  have cov := z.high_cover tight (by linarith)
  have us := z.union_size cov
  have ge : (7:ℝ) ≤ q.card := by exact_mod_cast (show 7 ≤ q.card by omega)
  have pc2 : 2*z.w q ≤ z.P := by
    rw [p]
    exact mul_le_mul_of_nonneg_right (by linarith) qw
  have low (a : Edge) (ha : a ∈ z.G) : (3:ℝ)/2 ≤ z.w a := by
    by_cases same : a = q
    · subst a
      linarith
    linarith [z.other_quint q2 q n a ha same]
  linarith [z.three_cost t h cov low]

theorem high_cases (lo : 12 ≤ z.F.card) (bound : z.s.card ≤ 15)
    (full : z.s.card = 15 → ∀ x, load z.s z.w x = 24) : False := by
  have sz := z.sizes
  by_cases t12 : z.F.card = 12
  · exact z.twelve t12 bound full
  by_cases t13 : z.F.card = 13
  · exact z.thirteen t13 bound full
  have h := z.high_count
  have a := z.accounting
  have dm := z.d_nonneg
  have dn := z.delta_nonneg
  by_cases e : z.G.card = 0
  · have t : (z.F.card:ℝ) ≤ 15 := by exact_mod_cast (show z.F.card ≤ 15 by omega)
    norm_num [e] at h
    linarith
  have t : z.F.card = 14 := by omega
  have e1 : z.G.card = 1 := by omega
  norm_num [e1] at h
  norm_num [t] at a
  have tight := full (by omega)
  have zero := z.total_tight tight
  exact z.no_little (by omega) (by linarith) (by linarith)

end Stars15.Model
