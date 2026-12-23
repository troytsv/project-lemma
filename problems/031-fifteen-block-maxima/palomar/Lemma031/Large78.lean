module

public import Lemma031.NoSix78

@[expose] public section

open Finset
namespace Stars15.Frame78
variable (z : Frame78)

theorem sext_cap (p : Edge) (hp : p ∈ z.G) (r : p.card = 6) : 5*z.w p ≤ 207-z.delta := by
  have h := z.weight_cap p (z.high_in hp)
  norm_num [r] at h
  linarith

/-- No single high edge can carry more than the bound for a six-set,
since larger sets cost at least three units of excess load per unit of weight. -/
theorem high_weight (q : Edge) (hq : q ∈ z.G) : 5*z.w q ≤ 210 := by
  have r := z.size_G hq
  obtain a|b|c : q.card = 5 ∨ q.card = 6 ∨ 7 ≤ q.card := by omega
  · linarith [z.quint_cap q hq a,z.delta_nonneg]
  · linarith [z.sext_cap q hq b,z.delta_nonneg]
  have ge : (7:ℝ) ≤ q.card := by exact_mod_cast c
  have h := mul_le_mul_of_nonneg_right ge (z.hw q (z.high_in hq))
  linarith [z.rank_upper q hq,z.delta_nonneg]

theorem high_count : 5*z.H ≤ (z.G.card:ℝ)*210 := by
  have h := sum_le_sum z.high_weight
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h
  exact h

theorem covered_size (T : Family) (sub : T ⊆ z.s) (n : T.Nonempty)
    (cover : ∀ x, 1 ≤ deg T x) : 14 + T.card ≤ ∑ q ∈ T, q.card := by
  obtain ⟨p,hp⟩ := n
  have extras := sum_le_sum (s := T) fun q hq =>
    show 1 + (if p = q then p.card - 1 else 0) ≤ (q ∩ p).card by
      have h := card_pos.mpr (z.hi q (sub hq) p (sub hp))
      split
      · next e => subst q; rw [inter_self] at *;omega
      · omega
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,sum_ite_eq,ite_eq_left hp,← inc] at extras
  have off := sum_le_sum (s := univ \ p) fun x _ => cover x
  rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset (subset_univ _),card_univ,
      Fintype.card_fin] at off
  rw [← all_deg,← sum_sdiff (s₁ := p) (subset_univ _)]
  omega

theorem meets_all (small : z.D z.F < 41) (tight : ∀ i, load z.s z.w i = 78)
    (x : Site) : 1 ≤ deg z.G x := by
  by_contra! bad
  have e := card_eq_zero.mp (show (star z.G x).card = 0 from Nat.eq_zero_of_le_zero
    (show deg z.G x ≤ 0 by omega))
  have u := z.high_positive small tight x
  simp [load,e] at u

theorem q_le (A : Family) (sub : A ⊆ z.Q) : 4*(∑ q ∈ A, z.w q) ≤ 129*(A.card:ℝ) := by
  linarith [z.q_bound A sub, mul_nonneg (Nat.cast_nonneg (α := ℝ) A.card) z.dn]

theorem q_summand (b : Edge) (N : z.N = {b}) :
    (∑ q ∈ z.Q, z.w q) + z.w b = z.H := by
  have h := z.ranks_sum z.w
  rw [N,sum_singleton] at h
  exact h

theorem q_count (n : ℕ) (h : 129*(n:ℝ) < 4*(z.H-z.P)) : n < z.Q.card := by
  by_contra! bad
  linarith [z.upper_const n bad]

theorem tight_all (n : z.F.card + z.G.card = 15) : ∀ i, load z.s z.w i = 78 :=
  z.tight (z.sizes.symm.trans n)

theorem full_sizes (small : z.D z.F < 41) (size : z.F.card + z.G.card = 15)
    (nj : 0 < z.G.card) : 14 + z.G.card ≤ ∑ q ∈ z.G, q.card :=
  z.covered_size z.G (filter_subset _ _) (card_pos.mp nj) (z.meets_all small (z.tight_all size))

theorem g_limit : z.F.card + z.G.card ≤ 15 := z.sizes.le.trans z.bound

theorem at_most_eleven : z.F.card ≤ 11 := by
  by_contra! t
  have large : 34 ≤ z.D z.F := by
    have b := z.global_floor 4 le_rfl t
    norm_num at b;linarith
  have g := z.g_limit
  have a := z.accounting
  have b := z.balance
  have k := z.ranks_card
  have n := z.dn
  have sl := z.S_nonneg
  by_cases high : 14 ≤ z.F.card
  · have h : (14:ℝ) ≤ z.F.card := by exact_mod_cast high
    have m : (z.F.card:ℝ) + z.G.card ≤ 15 := by exact_mod_cast g
    linarith [z.high_count]
  rcases (show z.F.card = 13 ∨ z.F.card = 12 by omega) with r|r
  · norm_num [r] at a
    have l := z.q_count 0 (by norm_num;linarith)
    by_cases zero : z.N.card = 0
    · have all := (z.all_quints zero).1
      have up := z.upper_const 2 (by omega)
      norm_num at up
      linarith
    obtain ⟨p,hp,sz,sg,c,hq,_⟩ := z.mixed (by omega)
    norm_num [show z.Q.card = 1 by omega] at hq
    rcases sz.eq_or_lt with p6|p7
    · linarith [z.sext_cap p hp p6.symm]
    have big : (7:ℝ) ≤ p.card := by exact_mod_cast p7
    linarith [mul_le_mul_of_nonneg_right big (z.hw p (z.high_in hp))]
  norm_num [r] at a
  have l := z.q_count 1 (by norm_num;linarith)
  by_cases zero : z.N.card = 0
  · have all := (z.all_quints zero).1
    by_cases more : z.G.card = 3
    · have up := z.upper_const 3 (by omega)
      norm_num at up
      have te := z.total
      norm_num [r] at te
      linarith [z.total_tight (z.tight_all (by omega))]
    have up := z.upper_const 2 (by omega)
    norm_num at up
    linarith
  obtain ⟨p,hp,sz,sg,c,hq,total⟩ := z.mixed (by omega)
  have two : z.Q.card = 2 := by omega
  norm_num [two] at hq
  have p6 : p.card = 6 := by
    by_contra te
    have big : (7:ℝ) ≤ p.card := by exact_mod_cast (show 7 ≤ p.card by omega)
    linarith [mul_le_mul_of_nonneg_right big (z.hw p (z.high_in hp))]
  rw [p6] at c
  norm_num at c
  have small : z.D z.F < 41 := by linarith
  have low := z.full_sizes small (by omega) (by omega)
  omega

end Stars15.Frame78
