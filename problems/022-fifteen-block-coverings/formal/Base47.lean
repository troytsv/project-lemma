import Wide47

open Finset
namespace Stars15.Wide
variable (z : Wide)

theorem sext_cap (p : Edge) (hp : p ∈ z.G) (r : p.card = 6) : 5*z.w p ≤ 63-z.delta := by
  have h := z.weight_cap p (z.high_in hp)
  norm_num [r] at h
  linarith [z.up]

theorem d_min : z.delta * (z.F.card:ℝ) ≤ 3 * z.D z.F := by
  have h := sum_le_sum (s := z.F) (fun p hp =>
    (show z.delta ≤ 3*(5-z.w p) by linarith [z.four_cap p hp]))
  rw [sum_const,nsmul_eq_mul,← mul_sum,mul_comm] at h
  exact h

theorem total_tight (tight : ∀ i, load z.s z.w i = z.C) : z.S = 0 := by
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

theorem rank_upper (p : Edge) (hp : p ∈ z.G) : ((p.card:ℝ)-4)*z.w p ≤ 60-z.C-4*z.delta := by
  have low : ((p.card:ℝ)-5)*z.w p ≤ z.P := single_le_sum z.cost_nonneg hp
  have l : z.w p ≤ z.H := single_le_sum (fun q hq => z.hw q (z.high_in hq)) hp
  linarith [z.balance,z.S_nonneg]

/-- No single high edge can carry more than the bound for a six-set,
since larger sets cost at least three units of excess load per unit of weight. -/
theorem high_weight (q : Edge) (hq : q ∈ z.G) : 5*z.w q ≤ 63 := by
  have r := z.size_G hq
  obtain a|b|c : q.card = 5 ∨ q.card = 6 ∨ 7 ≤ q.card := by omega
  · linarith [z.quint_cap q hq a,z.delta_nonneg]
  · linarith [z.sext_cap q hq b,z.delta_nonneg]
  have ge : (7:ℝ) ≤ q.card := by exact_mod_cast c
  have h := mul_le_mul_of_nonneg_right ge (z.hw q (z.high_in hq))
  linarith [z.rank_upper q hq,z.delta_nonneg,z.lo]

theorem high_count : 5*z.H ≤ (z.G.card:ℝ)*63 := by
  have h := sum_le_sum z.high_weight
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h
  exact h

theorem some_large (ht : 10 ≤ z.F.card) : ∃ x, 4 ≤ deg z.F x := by
  by_contra! bad
  have hi : ∀ p ∈ z.F, ∀ q ∈ z.F, (p ∩ q).Nonempty :=
    fun p hp q hq => z.hi p (z.in_s hp) q (z.in_s hq)
  have ha : ∀ p ∈ z.F, p.card = 4 := fun _ hp => z.size_F hp
  have low := sum_le_sum (s := univ) (fun x _ =>
    Nat.mul_le_mul_right (deg z.F x) (show deg z.F x ≤ 3 by have := bad x; omega))
  rw [ordered_eq _ ha hi,← mul_sum,sum_deg _ ha] at low
  nlinarith [Nat.zero_le (ordered z.F)]

theorem no_little (ht : 10 ≤ z.F.card) (sm : z.D z.F < 5/2) (sl : z.D z.F + 2*z.S < 2*z.C-40) : False := by
  obtain ⟨x,big⟩ := z.some_large ht
  have le := z.local_le x
  have cost := z.pay (star z.F x) (filter_subset _ _)
  have a := z.high_nonneg (star z.F x)
  have b := z.S_nonneg
  have c := z.slack_le x
  have nn : 0 ≤ z.D (star z.F x) := sum_nonneg fun p hp => z.deficit p (mem_filter.mp hp).1
  have rep := (z.local_repeat x z.deficit (by linarith)).1
  have zero : lost z.F x = 0 := by
    by_contra! h
    have p : (1:ℝ) ≤ lost z.F x := by exact_mod_cast (show 1 ≤ lost z.F x by omega)
    linarith [mul_le_mul_of_nonneg_left p (show 0 ≤ 10-z.D (star z.F x) by linarith)]
  have de : deg z.F x = 4 := by have := z.min_lost x; omega
  have high := z.high_lower x 2 (by omega)
  rw [z.high_load,de] at high
  norm_num [zero] at high rep
  linarith

theorem outside_five (small : z.S ≤ 11) (x : Site) (out : star z.G x = ∅) : 5 ≤ deg z.F x := by
  let L := load z.s z.w x
  have hL : 12 ≤ L := by
    have := (z.slack_le x).trans small
    unfold slack at this
    have low := z.lo
    change 12 ≤ load z.s z.w x
    linarith
  have matchL : (∑ p ∈ star z.F x, z.w p) = L := by
    have h := z.parts x
    have zero : load z.G z.w x = 0 := by simp [load,out]
    rw [zero,add_zero] at h
    exact h
  have local_cap (p : Edge) (hp : p ∈ star z.F x) : 3*z.w p ≤ L-8 := by
    obtain ⟨hf,hx⟩ := z.petals_mem.mp hp
    have ps := z.in_s hf
    have c : (p.erase x).card = 3 := by rw [card_erase_of_mem hx,z.size_F hf]
    have bound := z.load_le (p.erase x)
    rw [c] at bound
    norm_num only at bound
    have piece (q : Edge) (hq : q ∈ z.s) : z.w q - (if x ∈ q then z.w q else 0) +
        (if p = q then 3*z.w p else 0) ≤ ((p.erase x ∩ q).card : ℝ) * z.w q := by
      by_cases eq : p = q
      · subst q
        have same : p.erase x ∩ p = p.erase x := inter_eq_left.mpr (erase_subset _ _)
        norm_num [hx,same,c]
      rw [ite_eq_right eq,add_zero]
      split
      next => simp only [sub_self]; exact mul_nonneg (Nat.cast_nonneg _) (z.hw q hq)
      next miss =>
        obtain ⟨y,hy⟩ := z.hi p ps q hq
        obtain ⟨yp,yq⟩ := mem_inter.mp hy
        have yn : y ≠ x := by rintro rfl; contradiction
        have card : (1:ℝ) ≤ (p.erase x ∩ q).card := by
          exact_mod_cast (show 1 ≤ (p.erase x ∩ q).card from
            card_pos.mpr ⟨y, mem_inter.mpr ⟨mem_erase.mpr ⟨yn,yp⟩, yq⟩⟩)
        rw [sub_zero]
        exact le_mul_of_one_le_left (z.hw q hq) card
    have tot := (sum_le_sum piece).trans bound
    rw [sum_add_distrib,sum_sub_distrib,← sum_filter,sum_ite_eq,ite_eq_left ps] at tot
    change (∑ q ∈ z.s, z.w q) - L + 3*z.w p ≤ _ at tot
    linarith [z.hm,z.lo]
  have ar := sum_le_sum local_cap
  rw [← mul_sum,matchL,sum_const,nsmul_eq_mul] at ar
  by_contra! fail
  have d : ((star z.F x).card:ℝ) ≤ 4 := by
    exact_mod_cast (show (star z.F x).card ≤ 4 from (show deg z.F x ≤ 4 by omega))
  have hl : L ≤ z.C := z.hc x
  linarith [z.up,mul_le_mul_of_nonneg_right d (show 0 ≤ L-8 by linarith)]

end Stars15.Wide
