import Base47

open Finset
namespace Stars15.Wide

variable (z : Wide)

private theorem count_covered (cov : ∀ x, (star z.G x).Nonempty) (u : Edge) :
    u.card ≤ ∑ q ∈ z.G, (u ∩ q).card := by
  have one (x : Site) (_ : x ∈ u) : 1 ≤ ∑ q ∈ z.G, if x ∈ q then (1 : ℕ) else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    exact card_pos.mpr (cov x)
  have count := sum_le_sum one
  rw [sum_const, smul_eq_mul, mul_one, sum_comm] at count
  refine count.trans_eq ?_
  apply sum_congr rfl
  intro q _
  rw [← sum_filter, filter_mem_eq_inter, sum_const, smul_eq_mul, mul_one]

/-- After fixing a high edge, each remaining one contributes at most its
size minus one to coverage outside the fixed edge. -/
private theorem union_size (cov : ∀ x, (star z.G x).Nonempty) :
    15 + z.G.card ≤ 1 + ∑ q ∈ z.G, q.card := by
  obtain ⟨q,hq⟩ := cov 0
  have hqG := (mem_filter.mp hq).1
  let u : Edge := univ \ q
  have size : u.card + q.card = 15 := by
    simpa [u,Site] using card_sdiff_add_card_eq_card (subset_univ q)
  have count := z.count_covered cov u
  have disj : u ∩ q = ∅ := by ext x; simp [u]
  rw [← sum_erase_add z.G (fun p => (u ∩ p).card) hqG, disj, card_empty, add_zero] at count
  have step (p : Edge) (hp : p ∈ z.G.erase q) : (u ∩ p).card + 1 ≤ p.card := by
    have hpG := (mem_erase.mp hp).2
    have hit := card_pos.mpr (z.hi p (mem_filter.mp hpG).1 q (mem_filter.mp hqG).1)
    rw [show u ∩ p = p \ q by ext x; simp [u,and_comm]]
    have eq := card_sdiff_add_card_inter p q
    omega
  have bound := sum_le_sum step
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, card_erase_of_mem hqG] at bound
  rw [← sum_erase_add z.G (fun p => p.card) hqG]
  omega

/-- Covering all four sites with three high edges costs at least one
extra meeting per four, charged at the minimum high weight. -/
private theorem three_cost (t : z.F.card = 12) (h : z.G.card = 3)
    (cov : ∀ x, (star z.G x).Nonempty)
    (lower : ∀ q ∈ z.G, z.D z.F / 3 ≤ z.w q) (pos : 0 < z.D z.F) : False := by
  have charge (p : Edge) (hp : p ∈ z.F) :
      z.D z.F / 3 ≤ ∑ q ∈ z.G, (extra p q : ℝ) * z.w q := by
    have hp4 : p.card = 4 := (mem_filter.mp hp).2
    have hits := z.count_covered cov p
    have step (q : Edge) (hq : q ∈ z.G) : (p ∩ q).card ≤ extra p q + 1 := by
      have hq5 : 4 < q.card := (mem_filter.mp hq).2
      have hne : p ≠ q := by intro eq; subst q; omega
      rw [extra, ite_eq_right hne]
      omega
    have total := sum_le_sum step
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, h] at total
    have one : (1 : ℝ) ≤ ((∑ q ∈ z.G, extra p q) : ℕ) := by
      exact_mod_cast (show 1 ≤ ∑ q ∈ z.G, extra p q by omega)
    calc
      _ ≤ ((∑ q ∈ z.G, extra p q : ℕ) : ℝ) * (z.D z.F / 3) :=
        le_mul_of_one_le_left (by positivity) one
      _ ≤ _ := by
        rw [Nat.cast_sum, sum_mul]
        exact sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (lower q hq) (Nat.cast_nonneg _)
  have total := sum_le_sum charge
  rw [sum_const, nsmul_eq_mul, t] at total
  change (12 : ℕ) * (z.D z.F / 3) ≤ z.highCost z.F at total
  norm_num at total
  have nonneg : 0 ≤ z.repeatCost z.F := sum_nonneg fun _ _ => sum_nonneg fun q hq =>
    mul_nonneg (Nat.cast_nonneg _) (z.hw q (mem_filter.mp hq).1)
  linarith only [total, pos, nonneg, z.pay z.F Subset.rfl]

/-- With only two quints and twelve fours the deficit is at most 3/2.
Any degree-four star is linear and needs slack at least 5/2. -/
private theorem two_quints (cap : z.C = 93/4) (t : z.F.card = 12)
    (tiny : z.D z.F ≤ 3/2) (sl : z.S ≤ 75/4) : False := by
  have point (x : Site) (_ : x ∈ univ) :
      5 * ((deg z.F x * deg z.F x : ℕ) : ℝ) ≤ 15 * (deg z.F x : ℝ) + 8*z.slack x := by
    by_cases low : deg z.F x ≤ 3
    · have le : ((deg z.F x * deg z.F x : ℕ) : ℝ) ≤ 3 * (deg z.F x : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right (deg z.F x) low
      linarith only [le,z.slack_nonneg x]
    have le := z.local_le x
    have cost := z.pay (star z.F x) (filter_subset _ _)
    have high := z.high_nonneg (star z.F x)
    have rep := (z.local_repeat x z.deficit (by linarith only [tiny,le])).1
    have zero : lost z.F x = 0 := by
      by_contra! h
      have p : (1:ℝ) ≤ lost z.F x := by exact_mod_cast (show 1 ≤ lost z.F x by omega)
      linarith only [tiny,le,cost,high,rep,mul_le_mul_of_nonneg_left p
        (show 0 ≤ 10-z.D (star z.F x) by linarith only [tiny,le])]
    have four : deg z.F x = 4 := by have := z.min_lost x; omega
    have paid := z.high_lower x 2 (by omega)
    rw [z.high_load,four] at paid
    norm_num [zero,four] at rep paid ⊢
    linarith only [cap,paid,tiny,le,cost,rep]
  have hi : ∀ p ∈ z.F, ∀ q ∈ z.F, (p ∩ q).Nonempty :=
    fun p hp q hq => z.hi p (z.in_s hp) q (z.in_s hq)
  have ha : ∀ p ∈ z.F, p.card = 4 := fun _ hp => z.size_F hp
  have count := sum_le_sum point
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← Nat.cast_sum,← Nat.cast_sum,
      ordered_eq z.F ha hi,sum_deg z.F ha,t] at count
  norm_num at count
  unfold S at sl
  linarith only [count,sl,Nat.cast_nonneg (α := ℝ) (ordered z.F)]

private theorem twelve (cap : z.C = 93/4) (t : z.F.card = 12) (bound : z.s.card ≤ 15)
    (full : z.s.card = 15 → ∀ x, load z.s z.w x = z.C)
    (small : 2*z.D z.F + z.S ≤ 43/4 → False)
    (cover : (∀ x, load z.s z.w x = z.C) → z.D z.F < 11 → ∀ x, (star z.G x).Nonempty) :
    False := by
  have acc := z.accounting
  norm_num [t] at acc
  have b := z.balance
  have dn := z.delta_nonneg
  have dd := z.d_nonneg
  have sizes := z.sizes
  have rc := z.ranks_card
  have minq : 2 ≤ z.Q.card := by
    by_contra! fail
    have lim := z.upper_const 1 (by omega)
    norm_num at lim
    exact small (by linarith)
  have h : z.G.card = 3 := by
    by_contra! fail
    have lim := z.upper_const 2 (by omega)
    norm_num at lim
    have none := (z.all_quints (by omega)).1
    exact z.two_quints cap t (by linarith) (by linarith)
  have tight := full (by omega)
  have zero := z.total_tight tight
  have big : 43/8 < z.D z.F := by by_contra! bad; exact small (by linarith)
  have q2 : z.Q.card = 2 := by
    by_contra! fail
    have none := (z.all_quints (by omega)).1
    have lim := z.upper_H
    have e : z.Q.card = 3 := by omega
    norm_num [e] at lim
    have floorD := z.d_min
    norm_num [t] at floorD
    linarith
  obtain ⟨q,hq,r,n,p,m,sum⟩ := z.mixed (by omega)
  norm_num [q2] at m sum
  have qw := z.hw q (z.high_in hq)
  have pc : z.w q ≤ z.P := by
    have ge : (6:ℝ) ≤ q.card := by exact_mod_cast r
    rw [p]
    exact le_mul_of_one_le_left qw (by linarith)
  have cov := cover tight (by linarith)
  have us := z.union_size cov
  have ge : (7:ℝ) ≤ q.card := by exact_mod_cast (show 7 ≤ q.card by omega)
  have pc2 : 2*z.w q ≤ z.P := by
    rw [p]
    exact mul_le_mul_of_nonneg_right (by linarith) qw
  have low (a : Edge) (ha : a ∈ z.G) : z.D z.F / 3 ≤ z.w a := by
    by_cases same : a = q
    · subst a
      linarith
    linarith [z.other_quint q2 q n a ha same]
  exact z.three_cost t h cov low (by linarith)

private theorem thirteen (cap : z.C = 93/4) (t : z.F.card = 13) (bound : z.s.card ≤ 15)
    (full : z.s.card = 15 → ∀ x, load z.s z.w x = z.C)
    (small : 2*z.D z.F + z.S ≤ 43/4 → False)
    (cover : (∀ x, load z.s z.w x = z.C) → z.D z.F < 11 → ∀ x, (star z.G x).Nonempty) :
    False := by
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
  have big : 43/8 < z.D z.F := by by_contra! bad; exact small (by linarith)
  have rc := z.ranks_card
  obtain n|n|n : z.Q.card = 0 ∨ z.Q.card = 1 ∨ z.Q.card = 2 := by omega
  · have lim := z.upper_const 0 (by omega)
    norm_num at lim
    linarith
  · obtain ⟨q,hq,r,_,p,m,sum⟩ := z.mixed (by omega)
    norm_num [n] at m sum
    have ge : (6:ℝ) ≤ q.card := by exact_mod_cast r
    have qw := z.hw q (z.high_in hq)
    have pc : z.w q ≤ z.P := by
      rw [p]
      exact le_mul_of_one_le_left qw (by linarith)
    have cov := cover tight (by linarith)
    have us := z.union_size cov
    have ge11 : (11:ℝ) ≤ q.card := by exact_mod_cast (show 11 ≤ q.card by omega)
    linarith [z.rank_upper q hq, mul_le_mul_of_nonneg_right ge11 qw]
  · have lim := z.upper_const 2 (by omega)
    norm_num at lim
    have none := (z.all_quints (by omega)).1
    have floorD := z.d_min
    norm_num [t] at floorD
    linarith

/-- Eliminate all ranks from twelve fours upwards at the fixed capacity.
The local small-deficit and tight-site estimates are separate hypotheses. -/
theorem high_cases47 (cap : z.C = 93/4) (lo : 12 ≤ z.F.card) (bound : z.s.card ≤ 15)
    (full : z.s.card = 15 → ∀ x, load z.s z.w x = z.C)
    (small : 2*z.D z.F + z.S ≤ 43/4 → False)
    (cover : (∀ x, load z.s z.w x = z.C) → z.D z.F < 11 → ∀ x, (star z.G x).Nonempty) :
    False := by
  have sz := z.sizes
  by_cases t12 : z.F.card = 12
  · exact z.twelve cap t12 bound full small cover
  by_cases t13 : z.F.card = 13
  · exact z.thirteen cap t13 bound full small cover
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
  exact small (by linarith)

end Stars15.Wide
