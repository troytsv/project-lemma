module

public import Lemma031.Peel78

@[expose] public section

open Finset
namespace Stars15.Frame78
variable (z : Frame78)

theorem total_tight (tight : ∀ i, load z.s z.w i = (78:ℝ)) : z.S = 0 := by
  simp [S,slack,tight]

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
      4*(z.H-z.w q) ≤ (z.Q.card:ℝ)*(129-z.delta) ∧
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

theorem rank_upper (p : Edge) (hp : p ∈ z.G) : ((p.card:ℝ)-4)*z.w p ≤ 126-4*z.delta := by
  have low : ((p.card:ℝ)-5)*z.w p ≤ z.P := single_le_sum z.cost_nonneg hp
  have l : z.w p ≤ z.H := single_le_sum (fun q hq => z.hw q (z.high_in hq)) hp
  linarith [z.balance,z.S_nonneg]

theorem all_fours : ∀ p ∈ z.F, p.card = 4 := fun _ h => z.size_F h
theorem four_hits : ∀ p ∈ z.F, ∀ q ∈ z.F, (p ∩ q).Nonempty :=
  fun p hp q hq => z.hi p (z.in_s hp) q (z.in_s hq)
theorem low (x : Site) : 0 ≤ load z.G z.w x :=
  sum_nonneg fun p hp => z.hw p (z.high_in (mem_filter.mp hp).1)
theorem high_at {x : Site} {p : Edge} (h : p ∈ z.G) (m : x ∈ p) : z.w p ≤ load z.G z.w x :=
  single_le_sum (f := z.w) (fun q hq => z.hw q (z.high_in (mem_filter.mp hq).1))
    (mem_filter.mpr ⟨h,m⟩ : p ∈ star z.G x)

theorem total : z.D z.F + z.P + z.S + 5*z.delta + 135 = 17*(z.F.card:ℝ) := by
  linarith [z.accounting,z.balance]

theorem pay_full : z.repeatCost z.F + z.highCost z.F + z.F.card*z.delta ≤ 3*z.D z.F := by
  unfold repeatCost highCost D
  rw [← nsmul_eq_mul,← sum_const,← sum_add_distrib,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro p hp
  have h := z.edge_charge p (z.in_s hp)
  rw [z.combine]
  norm_num [z.size_F hp] at h
  linarith

theorem four_zero (x : Site) (h : deg z.F x = 4) (l : lost z.F x = 0) :
    20 ≤ z.D (star z.F x) := by
  by_contra! lt
  have price := z.pay_slack x
  have total := z.high_load x
  have hg := z.high_lower x 2 (by omega)
  have r := z.repeat_at_least x (by linarith) 0 (by omega)
  norm_num [h] at price total hg r
  linarith [z.slack_nonneg x]

theorem four_local (x : Site) (h : deg z.F x = 4) :
    68/5 ≤ z.D (star z.F x) := by
  by_contra! lt
  have price := z.pay_slack x
  have total := z.high_load x
  norm_num [h] at price total
  have rp := z.repeat_at_least x (by linarith)
  rcases (show lost z.F x = 0 ∨ lost z.F x = 1 ∨ 2 ≤ lost z.F x by omega) with a|a|a
  · linarith [z.four_zero x h a]
  · have hg := z.high_lower x 1 (by omega)
    have r := rp 1 (by omega)
    norm_num at hg r
    linarith [z.slack_nonneg x]
  · have r := rp 2 a
    norm_num at r
    linarith [z.high_nonneg (star z.F x),z.slack_nonneg x]

theorem five_loss (x : Site) (h : deg z.F x = 5) (small : z.D (star z.F x) ≤ 34) :
    2 ≤ lost z.F x := by
  by_contra! lt
  have price := z.pay_slack x
  have total := z.high_load x
  have r := z.repeat_at_least x small 1 (by have := z.min_lost x; omega)
  have hg := z.high_lower x 4 (by omega)
  norm_num [h] at price total hg r
  linarith [z.slack_nonneg x]

theorem five_local (x : Site) (h : deg z.F x = 5) :
    21 ≤ z.D (star z.F x) := by
  by_contra! lt
  have price := z.pay_slack x
  have total := z.high_load x
  norm_num [h] at price total
  have rp := z.repeat_at_least x (by linarith)
  have m := z.five_loss x h (by linarith)
  rcases (show lost z.F x = 2 ∨ lost z.F x = 3 ∨ lost z.F x = 4 ∨ 5 ≤ lost z.F x
      by omega) with a|a|a|a
  · have hg := z.high_lower x 3 (by omega)
    have r := rp 2 (by omega)
    norm_num at hg r
    linarith [z.slack_nonneg x]
  · have hg := z.high_lower x 2 (by omega)
    have r := rp 3 (by omega)
    norm_num at hg r
    linarith [z.slack_nonneg x]
  · have hg := z.high_lower x 1 (by omega)
    have r := rp 4 (by omega)
    norm_num at hg r
    linarith [z.slack_nonneg x]
  · have r := rp 5 a
    norm_num at r
    linarith [z.high_nonneg (star z.F x),z.slack_nonneg x]

theorem cover_four (x : Site) (h : deg z.F x ≤ 4) :
    118/5 ≤ load z.G z.w x + z.slack x := by
  have t := z.high_load x
  rcases h.eq_or_lt with eq|le
  · norm_num [eq] at t
    linarith [z.four_local x eq]
  have : (deg z.F x:ℝ) ≤ 3 := by exact_mod_cast (show deg z.F x ≤ 3 by omega)
  linarith [z.petal_deficit x]

theorem cover_five (x : Site) (h : deg z.F x ≤ 5) :
    14 ≤ load z.G z.w x + z.slack x := by
  have t := z.high_load x
  rcases h.eq_or_lt with eq|le
  · norm_num [eq] at t
    linarith [z.five_local x eq]
  linarith [z.cover_four x (by omega)]

theorem load_floor (x : Site) (n : ℕ) (h : n ≤ deg z.F x) :
    17*(n:ℝ) - 78 ≤ z.D (star z.F x) := by
  have : (n:ℝ) ≤ deg z.F x := by exact_mod_cast h
  linarith [z.high_load x,z.low x,z.slack_nonneg x]

theorem slack_zero (tight : ∀ i, load z.s z.w i = 78) (x : Site) : z.slack x = 0 := by
  simp [slack,tight]

theorem six_upper (small : z.D z.F < 41) (x : Site) : deg z.F x ≤ 6 := by
  by_contra! lt
  have h := z.load_floor x 7 lt
  norm_num at h
  linarith [z.local_le x]

end Stars15.Frame78
