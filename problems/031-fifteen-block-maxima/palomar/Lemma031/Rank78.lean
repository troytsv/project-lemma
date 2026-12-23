module

public import Lemma031.Empty78
public import Lemma031.Nine78

@[expose] public section

open Finset
namespace Stars15.Frame78
variable (z : Frame78)

theorem ten : z.F.card = 10 := by
  have lo := z.count
  change 9 ≤ z.F.card at lo
  have ub := z.at_most_eleven
  have nine : z.F.card ≠ 9 := z.nine_out
  have eleven : z.F.card ≠ 11 := z.eleven_out
  omega

theorem max_f (x : Site) : deg z.F x ≤ 5 := z.max_ten z.ten x

theorem ten_mass : z.H = z.D z.F + 91 + z.delta := by
  have a := z.accounting
  norm_num [z.ten] at a
  linarith

theorem ten_budget : z.D z.F + z.S + z.P + 5*z.delta = 35 := by
  have a := z.total
  norm_num [z.ten] at a
  linarith

theorem ten_obstruction : Misses z.F 3 := by
  have t := z.ten
  have small : z.D z.F ≤ 35 := by
    linarith [z.ten_budget,z.P_nonneg,z.S_nonneg,z.dn]
  intro A a h
  have := z.no_eight (.inr (.inl ⟨t,small⟩)) z.max_f a h
  omega

theorem ten_floor : 51 ≤ 2*z.D z.F := by
  have h := z.deficit_floor Subset.rfl z.ten_obstruction (by decide)
  norm_num at h
  exact h

theorem du : z.delta ≤ 9/4 := by
  linarith [z.ten_floor,z.S_nonneg,z.P_nonneg,z.ten_budget]

theorem ten_price : z.highCost z.F + 102 + 10*z.delta ≤ 4*z.D z.F := by
  have h := z.peel Subset.rfl Subset.rfl z.ten_obstruction
    (.inr ⟨le_rfl,by linarith [z.ten_budget,z.P_nonneg,z.S_nonneg,z.dn]⟩)
  rw [z.bill_cost] at h
  have p := z.pay_full
  norm_num [z.ten] at h p
  linarith

theorem ten_quints : 4 ≤ z.Q.card :=
  z.q_count 3 (by norm_num;linarith [z.ten_budget,z.ten_floor,z.ten_mass,z.S_nonneg,z.dn])

theorem full : z.G.card = 5 := by
  have g := z.g_limit
  have ten := z.ten
  have n := z.ranks_card
  have q := z.ten_quints
  by_contra bad
  have pure := z.q_pure (by omega)
  obtain ⟨x,hx⟩ := z.missed_site pure (by omega) (by
    change 441-z.delta < 4*z.H;linarith [z.ten_floor,z.ten_mass,z.dn])
  have u := z.cover_five x (z.max_f x)
  rw [load,hx,sum_empty] at u
  linarith [z.slack_le x,z.ten_budget,z.ten_floor,z.dn,z.P_nonneg]

theorem equality : ∀ i, load z.s z.w i = 78 := z.tight_all (by rw [z.full,z.ten])

theorem coverG (x : Site) : 14 ≤ load z.G z.w x := by
  simpa only [z.slack_zero z.equality x,add_zero] using z.cover_five x (z.max_f x)

theorem star_parts (x : Site) (A B : Family) (dis : Disjoint A B) :
    load (A ∪ B) z.w x = load A z.w x + load B z.w x := by
  simp only [load,star,sum_filter,sum_union dis]

theorem load_parts (x : Site) : load z.Q z.w x + load z.N z.w x = load z.G z.w x := by
  rw [← z.star_parts x _ _ z.disjoint_QN,z.ranks_union]

theorem large_cost (x : Site) : load z.N z.w x ≤ z.P := by
  refine le_trans ?_ (show (∑ p ∈ z.N, z.w p) ≤ z.P by
    rw [← z.premium]
    apply sum_le_sum
    intro p hp
    have : (6:ℝ) ≤ p.card := by exact_mod_cast z.n_size hp
    exact le_mul_of_one_le_left (z.hw p (z.high_in (z.n_sub hp))) (by linarith))
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun p hp _ => z.hw p (z.high_in (z.n_sub hp)))

theorem coverQ (x : Site) : 1 ≤ deg z.Q x := by
  by_contra! lt
  have e : star z.Q x = ∅ := card_eq_zero.mp (show deg z.Q x = 0 by omega)
  have u := z.load_parts x
  rw [load,e,sum_empty] at u
  linarith [z.coverG x,z.large_cost x,z.ten_budget,z.ten_floor,z.S_nonneg,z.dn]

theorem double_site {B : Family} (b : B ⊆ z.Q) (n : B.card = 4)
    (cover : ∀ x, 1 ≤ deg B x) (large : 78 < ∑ q ∈ B, z.w q) : ∃ x, deg B x = 2 := by
  by_contra! no
  have alt (x : Site) : deg B x = 1 + 2*(if deg B x = 3 then 1 else 0) := by
    have h := cover x
    have bound : deg B x < 4 := by
      by_contra! high
      have ex := eq_of_subset_of_card_le (show star B x ⊆ B from filter_subset _ _)
        (show B.card ≤ deg B x by omega)
      have u := z.subload ((b.trans z.q_sub).trans (filter_subset _ _)) x
      rw [load,ex] at u
      linarith
    have := no x
    split <;> omega
  have u := sum_congr (s₁ := (univ : Finset Site)) rfl fun x _ => alt x
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
      all_deg,sum_congr rfl (fun p h => z.q_size (b h)),sum_const,smul_eq_mul,n] at u
  omega

/-- A double site of four quints would have to lie in a four. This
costs one extra quint contact, beyond the entire mixed budget. -/
theorem pure : z.N.card = 0 := by
  by_contra bad
  have count := z.ranks_card
  have n := z.ten_quints
  have five := z.full
  have four : z.Q.card = 4 := by omega
  obtain ⟨x,tr⟩ := z.four_triple Subset.rfl four z.coverQ
  have cap := z.heavy_triple (A := z.Q) Subset.rfl x (by omega)
  obtain ⟨b,hb,_,sg,_,_,_⟩ := z.mixed (by omega)
  have bw := z.premium_bound (show b ∈ z.N by rw [sg]; simp)
  have total := z.q_summand b sg
  have ten := z.ten_mass
  have budget := z.ten_budget
  have lo := z.ten_floor
  have dn := z.dn
  have sl := z.S_nonneg
  have high : 107 ≤ ∑ q ∈ z.Q, z.w q := by linarith
  have price : z.highCost z.F ≤ 13/2 := by linarith [z.ten_price]
  have floor (q : Edge) (hq : q ∈ z.Q) : 10 ≤ z.w q := by
    have l := z.lower_single (B := z.Q) Subset.rfl q hq
    norm_num [four] at l
    linarith
  have low := z.between_floor z.F z.q_sub 10 floor
  have none : between z.F z.Q = 0 := by
    by_contra h
    have t : (1:ℝ) ≤ between z.F z.Q := by exact_mod_cast (show 1 ≤ between z.F z.Q by omega)
    linarith
  obtain ⟨y,dbl⟩ := z.double_site Subset.rfl four z.coverQ (by linarith)
  have top := z.q_le (star z.Q y) (filter_subset _ _)
  unfold deg at dbl
  rw [dbl] at top
  change 4*load z.Q z.w y ≤ _ at top
  norm_num at top
  have live : (star z.F y).Nonempty := by
    by_contra! no
    have p := z.parts y
    rw [load,no,sum_empty,z.equality y] at p
    linarith [z.load_parts y,z.large_cost y]
  obtain ⟨p,hp⟩ := live
  obtain ⟨hf,yp⟩ := mem_filter.mp hp
  have eq := z.contacts (z.q_sub.trans (filter_subset _ _)) (z.in_s hf)
    (fun h => disjoint_left.mp z.disj_parts hf (z.q_sub h))
  have no : ∑ q ∈ z.Q, extra q p = 0 := by
    have u : (∑ q ∈ z.Q, extra p q) ≤ between z.F z.Q :=
      single_le_sum (f := fun r => ∑ q ∈ z.Q, extra r q) (fun _ _ => Nat.zero_le _) hf
    rw [sum_congr rfl (fun q _ => ef q p)]
    exact Nat.eq_zero_of_le_zero (u.trans_eq none)
  have other := sum_le_sum (s := p.erase y) (fun i _ => z.coverQ i)
  rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem yp,z.size_F hf] at other
  rw [← add_sum_erase _ _ yp,no,four] at eq
  unfold deg at eq other
  omega

theorem GQ : z.G ⊆ z.Q := z.q_pure z.pure
theorem quints : ∀ q ∈ z.G, q.card = 5 := (z.all_quints z.pure).2.1
theorem all_mass : z.H = 126 - 4*z.delta := by
  linarith [z.balance,z.total_tight z.equality,(z.all_quints z.pure).1]
theorem maxG (x : Site) : deg z.G x ≤ 3 := by
  by_contra! ge
  have h := z.heavy_triple z.GQ x (by rw [z.full];omega)
  change 4*z.H ≤ _ at h
  linarith [z.all_mass,z.du]
theorem minG (x : Site) : 1 ≤ deg z.G x := by
  by_contra! lo
  have u := z.coverG x
  rw [load,card_eq_zero.mp (show deg z.G x = 0 by omega),sum_empty] at u
  norm_num at u

end Stars15.Frame78
