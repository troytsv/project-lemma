import Moment47
import Ranks47
import Repeat47
import Outside47
import Mixed47
import Pure47
import Result15

open Finset
namespace Stars15.Wide
variable (z : Wide)

theorem ceiling47 (cap : z.C = 93/4) : z.delta ≤ 15/32 := by
  have bound := Inverse.fractional z.s (fun p => 4/93 * z.w p) z.hi
    (fun p hp => mul_nonneg (by norm_num) (z.hw p hp)) (by
      intro x
      rw [← mul_sum]
      change 4 / 93 * load z.s z.w x ≤ 1
      linarith [z.hc x])
  rw [← mul_sum] at bound
  unfold delta
  linarith

theorem five_cap47 (cap : z.C = 93/4) (p : Edge) (hp : p ∈ z.G) (r : p.card = 5) :
    4*z.w p ≤ 153/4-z.delta := by
  have h := z.weight_cap p (z.high_in hp)
  norm_num [r] at h
  linarith

theorem upper47 (cap : z.C = 93/4) (n : ℕ) (hn : z.Q.card ≤ n) :
    4*(z.H-z.P) ≤ (n:ℝ)*(153/4) := by
  have le : (∑ q ∈ z.N, z.w q) ≤ z.P := by
    rw [← z.premium]
    apply sum_le_sum
    intro q hq
    have h : (6:ℝ) ≤ q.card := by exact_mod_cast z.n_size hq
    exact le_mul_of_one_le_left (z.hw q (z.high_in (z.n_sub hq))) (by linarith)
  have h : (∑ q ∈ z.Q, z.w q) + (∑ q ∈ z.N, z.w q) = z.H := z.ranks_sum z.w
  have ub := sum_le_sum (s := z.Q) (fun p hp =>
    (show 4*z.w p ≤ 153/4 by
      linarith [z.five_cap47 cap p (z.q_sub hp) (z.q_size hp),z.delta_nonneg]))
  rw [← mul_sum,sum_const,nsmul_eq_mul] at ub
  have card : (z.Q.card:ℝ) ≤ n := Nat.cast_le.mpr hn
  linarith

theorem eleven_form (cap : z.C = 93/4) (t : z.F.card = 11) (bound : z.s.card ≤ 15)
    (full : z.s.card = 15 → ∀ x, load z.s z.w x = z.C) :
    z.G.card = 4 ∧ (∀ q ∈ z.G, q.card = 5) ∧ (∀ x, load z.s z.w x = z.C) ∧
      (∃ x, star z.G x = ∅) := by
  have lo := z.eleven_floor t.ge
  have a := z.accounting
  norm_num [t] at a
  have sz := z.sizes
  have rk := z.ranks_card
  have hq : 3 ≤ z.Q.card := by
    by_contra! lt
    have ub := z.upper_const 2 (by omega)
    norm_num at ub
    linarith [z.balance,z.delta_nonneg,z.S_nonneg]
  have four : z.G.card = 4 := by
    by_contra ne
    have zero := (z.all_quints (by omega)).1
    have u := z.upper_const 3 (by omega)
    norm_num at u
    linarith [z.delta_nonneg]
  have tight := full (by omega)
  have none : z.N.card = 0 := by
    by_contra ne
    exact z.mixed47 cap t (by omega) (by omega) tight lo
  obtain ⟨zero,quints,_⟩ := z.all_quints none
  refine ⟨four,quints,tight,z.quint_out47 four quints ?_⟩
  intro q h
  linarith [z.five_cap47 cap q h (quints q h),z.balance,z.total_tight tight,z.ceiling47 cap]

theorem reduction47 (cap : z.C = 93/4) (bound : z.s.card ≤ 15)
    (full : z.s.card = 15 → ∀ x, load z.s z.w x = z.C)
    (bad : ¬Envelope.Nine z.s) : z.F.card = 10 := by
  have low := z.count_floor
  have high : z.F.card < 12 := by
    by_contra! many
    exact z.high_cases47 cap many bound full
      (fun h => by linarith [z.eleven_floor (by omega),z.S_nonneg]) (z.cover_tight47 cap)
  have hn : z.F.card ≠ 9 := fun h => bad (z.nine_rule h)
  by_contra ne
  have el : z.F.card = 11 := by omega
  obtain ⟨four,quints,tight,out⟩ := z.eleven_form cap el bound full
  exact z.pure47 cap el four quints tight out (z.ceiling47 cap)

theorem five_high47 (cap : z.C = 93/4) (bound : z.s.card ≤ 15)
    (full : z.s.card = 15 → ∀ x, load z.s z.w x = z.C)
    (bad : ¬Envelope.Nine z.s) :
    z.F.card = 10 ∧ z.G.card = 5 ∧ 4 ≤ z.Q.card ∧ (∀ x, load z.s z.w x = z.C) ∧
    5 ≤ z.D z.F ∧ z.D z.F ≤ 35/4 ∧ z.highCost z.F ≤ 4*z.D z.F - 20 := by
  have t := z.reduction47 cap bound full bad
  obtain ⟨lo,hi⟩ := z.ten_repeat47 cap t bad
  have a := z.accounting
  norm_num [t] at a
  have sz := z.sizes
  have rk := z.ranks_card
  have hq : 4 ≤ z.Q.card := by
    by_contra! lt
    have ub := z.upper47 cap 3 (by omega)
    norm_num at ub
    linarith [z.balance,z.delta_nonneg,z.S_nonneg]
  have h1 : z.D z.F + z.S ≤ 35/4 := by linarith [z.balance,z.P_nonneg,z.delta_nonneg]
  have h2 : z.D z.F ≤ 35/4 := by linarith [z.S_nonneg]
  have c : z.G.card = 5 := by
    by_contra ne
    have qs := (z.all_quints (by omega)).2.1
    obtain ⟨x,hx⟩ := z.quint_out47 (by omega) qs (by
      intro q h
      linarith [z.five_cap47 cap q h (qs q h),z.delta_nonneg])
    exact (z.cover_small47 cap (by linarith) (by linarith) x).ne_empty hx
  exact ⟨t,c,hq,full (by omega),lo,h2,hi⟩

end Stars15.Wide
