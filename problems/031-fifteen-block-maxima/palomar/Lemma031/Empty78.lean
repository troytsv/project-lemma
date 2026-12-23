module

public import Lemma031.Avoid78

@[expose] public section

open Finset
namespace Stars15.Frame78
variable (z : Frame78)

theorem premium_bound {b : Edge} (h : b ∈ z.N) : z.w b ≤ z.P := by
  have s : (6:ℝ) ≤ b.card := by exact_mod_cast z.n_size h
  exact le_trans (le_mul_of_one_le_left (z.hw b (z.high_in (z.n_sub h)))
    (show 1 ≤ (b.card:ℝ)-5 by linarith))
    (single_le_sum z.cost_nonneg (z.n_sub h))

theorem rich_four {B : Family} (b : B ⊆ z.G) (few : B.card ≤ 4)
    (cost : z.P ≤ 11) (big : 115 ≤ ∑ p ∈ B, z.w p) : B.card = 4 ∧ B ⊆ z.Q := by
  have up (A : Family) (a : A ⊆ B) (small : A.card ≤ 3) : 4*(∑ p ∈ A, z.w p) ≤ 387 := by
    have each (p : Edge) (hp : p ∈ A) : 4*z.w p ≤ 129 := by
      rcases z.q_or_n (b (a hp)) with q|q
      · linarith [z.quint_cap p (b (a hp)) (z.q_size q),z.dn]
      · linarith [z.premium_bound q]
    have e := sum_le_sum each
    rw [← mul_sum,sum_const,nsmul_eq_mul] at e
    have : (A.card:ℝ) ≤ 3 := by exact_mod_cast small
    linarith
  constructor
  · by_contra bad
    linarith [up B Subset.rfl (by omega)]
  intro p hp
  rcases z.q_or_n (b hp) with q|q
  · exact q
  have h := up (B.erase p) (erase_subset _ _) (by rw [card_erase_of_mem hp]; omega)
  rw [← add_sum_erase _ _ hp] at big
  linarith [z.premium_bound q]

theorem max_ten (t : z.F.card = 10) (x : Site) : deg z.F x ≤ 5 := by
  have e := z.total
  have a := z.accounting
  norm_num [t] at e a
  have dn := z.dn
  have sl := z.S_nonneg
  have pr := z.P_nonneg
  by_contra! bad
  have six := le_antisymm (z.six_upper (by linarith) x) bad
  have pos := lt_of_le_of_ne (z.low x) (Ne.symm (z.no_six_empty x six))
  have m : (star z.G x).Nonempty := by
    by_contra! no
    simp [load,no] at pos
  obtain ⟨na,da,off⟩ := z.outside_four (x := x) (by omega)
  have sum : (∑ p ∈ z.G \ star z.G x, z.w p) + load z.G z.w x = z.H :=
    sum_sdiff (show star z.G x ⊆ z.G from filter_subset _ _)
  have few : (z.G \ star z.G x).card ≤ 4 := by
    have sub : star z.G x ⊆ z.G := filter_subset _ _
    rw [card_sdiff_of_subset sub]
    have := z.g_limit
    have := card_pos.mpr m
    omega
  have l := z.high_load x
  norm_num [six] at l
  have slack := z.slack_nonneg x
  have d := z.d_nn (A := z.F \ star z.F x) sdiff_subset
  obtain ⟨nb,b⟩ := z.rich_four sdiff_subset few (by linarith) (by linarith)
  apply z.avoid sdiff_subset b na nb x off _ (by linarith) (by linarith)
  intro p hp hit
  exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,hit⟩)

/-- Four intersecting quints covering all 15 sites have a triple site. -/
theorem four_triple {B : Family} (b : B ⊆ z.Q) (four : B.card = 4)
    (cv : ∀ x, 1 ≤ deg B x) : ∃ x, 3 ≤ deg B x := by
  by_contra! no
  have ub := sum_le_sum (s := (univ : Finset Site)) fun x _ =>
    show deg B x * deg B x + 2 ≤ 3*deg B x by
      have := cv x
      have := no x
      interval_cases deg B x <;> decide
  have tot : (∑ p ∈ B, p.card) = 20 := by
    rw [sum_congr rfl (fun p hp => z.q_size (b hp)),sum_const,smul_eq_mul,four]
  rw [sum_add_distrib,z.moment ((b.trans z.q_sub).trans (filter_subset _ _)),← mul_sum,
    all_deg,tot,four,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at ub
  omega

theorem subload {A : Family} (a : A ⊆ z.s) (x : Site) : load A z.w x ≤ 78 := by
  refine le_trans ?_ (z.hc x)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ a)
    (fun p hp _ => z.hw p (mem_filter.mp hp).1)

theorem heavy_triple {A : Family} (a : A ⊆ z.Q) (x : Site) (f : A.card ≤ deg A x + 1) :
    4*(∑ p ∈ A, z.w p) ≤ 441 - z.delta := by
  have c := z.q_bound (A \ star A x) (sdiff_subset.trans a)
  have ss : star A x ⊆ A := filter_subset _ _
  have size : ((A \ star A x).card:ℝ) ≤ 1 := by
    exact_mod_cast (show (A \ star A x).card ≤ 1 by rw [card_sdiff_of_subset ss];unfold deg at f;omega)
  have l := z.subload ((a.trans z.q_sub).trans (filter_subset _ _)) x
  unfold load at l
  rw [← sum_sdiff ss]
  linarith [mul_le_mul_of_nonneg_right size (show 0 ≤ 129-z.delta by
    have non : 0 ≤ z.H := sum_nonneg (fun q hq => z.hw q (z.high_in hq))
    linarith [z.balance,z.P_nonneg,z.S_nonneg])]

theorem missed_site {B : Family} (b : B ⊆ z.Q) (n : B.card = 4)
    (large : 441-z.delta < 4*(∑ p ∈ B, z.w p)) : ∃ x, star B x = ∅ := by
  by_contra! no
  obtain ⟨x,h⟩ := z.four_triple b n (fun x => card_pos.mpr (no x))
  exact not_le.mpr large (z.heavy_triple b x (by omega))

theorem q_pure (h : z.N.card = 0) : z.G ⊆ z.Q :=
  fun q hq => mem_filter.mpr ⟨hq,(z.all_quints h).2.1 q hq⟩

theorem eleven_out (t : z.F.card = 11) : False := by
  have r := z.ranks_card
  have g := z.g_limit
  have lo := z.global_floor 3 (by decide) (by omega)
  have e := z.total
  have a := z.accounting
  norm_num [t] at e a lo
  have dn := z.dn
  have sl := z.S_nonneg
  have pr := z.P_nonneg
  have q := z.q_count 2 (by norm_num;linarith)
  by_cases n : z.N.card = 0
  · have pure := z.q_pure n
    have pzero := (z.all_quints n).1
    have four : z.G.card = 4 := by
      by_contra bad
      have u := z.upper_const 3 (by omega)
      norm_num at u; linarith
    have tight := z.tight_all (by omega)
    have tot := z.total_tight tight
    have early : z.delta < 21/5 := by
      by_contra! late
      have miss : Misses z.F 3 := by
        intro A b l
        have := z.no_nine b l
        omega
      have paid := z.peel Subset.rfl Subset.rfl miss (.inl (by linarith))
      have upper := z.pay_full
      rw [z.bill_cost] at paid
      norm_num [t] at paid upper
      linarith [z.high_nonneg z.F]
    obtain ⟨x,hx⟩ := z.missed_site pure four (by change 441-z.delta < 4*z.H;linarith)
    have void : load z.G z.w x = 0 := by rw [load,hx,sum_empty]
    have zero := z.slack_zero tight x
    have high := z.high_load x
    have f : deg z.F x = 7 := by
      have u := z.load_floor x 8
      have upper : deg z.F x < 8 := by
        by_contra! bad
        specialize u bad
        norm_num at u
        linarith [z.local_le x]
      by_cases low : deg z.F x ≤ 5
      · linarith [z.cover_five x low]
      by_contra ne
      exact z.no_six_empty x (by omega) void
    norm_num [f] at high
    obtain ⟨na,da,off⟩ := z.outside_four (x := x) (by omega)
    apply z.avoid sdiff_subset pure na four x off _ (by linarith)
      (by change 115 + _ ≤ z.H; linarith)
    intro p hp xp
    have m : p ∈ star z.G x := mem_filter.mpr ⟨hp,xp⟩
    simp [hx] at m
  exact z.eleven_mixed t (by omega) (by omega)

end Stars15.Frame78
