module

public import Lemma031.Star78

@[expose] public section

open Finset
namespace Stars15.Frame78
variable (z : Frame78)

theorem four_hard (x : Site) (h : deg z.F x = 4) (cost : z.highCost z.F ≤ 4) :
    2 ≤ lost z.F x := by
  by_contra! bad
  have hi := z.high_lower x 1 (by omega)
  have lo := z.cover_four x h.le
  have e := z.pay_slack x
  have slack := z.slack_nonneg x
  have t := z.high_total x
  norm_num at hi
  have up := z.high_load x
  norm_num [h] at up e
  have n : 0 ≤ z.repeatCost (star z.F x) :=
    sum_nonneg fun p _ => sum_nonneg fun q hq => z.extra_nn p q (z.in_s (z.petals_mem.mp hq).1)
  linarith [z.high_nonneg (star z.F x)]

private theorem order_budget
    (counted : ∀ p ∈ z.F, 2 * (∑ q ∈ z.F, extra q p) + 2 ≤ ordered z.F) :
    34 * (ordered z.F : ℝ) + 2*z.highCost z.F ≤ ((ordered z.F : ℝ) + 4)*z.D z.F := by
  have point (p : Edge) (hp : p ∈ z.F) :
      34 * ((∑ q ∈ z.F, extra q p : ℕ) : ℝ) ≤
      2*(∑ q ∈ z.F, (extra q p : ℝ)*z.w p) + ((ordered z.F:ℝ)-2)*(17-z.w p) := by
    have count : 2*((∑ q ∈ z.F, extra q p : ℕ) : ℝ) + 2 ≤ (ordered z.F:ℝ) := by
      exact_mod_cast counted p hp
    rw [← sum_mul,← Nat.cast_sum]
    linarith only [mul_le_mul_of_nonneg_right count (z.deficit p hp)]
  have total := sum_le_sum point
  have hits : (∑ p ∈ z.F, ∑ q ∈ z.F, extra q p) = ordered z.F := sum_comm
  have paid : (∑ p ∈ z.F, ∑ q ∈ z.F, (extra q p : ℝ)*z.w p) = z.repeatCost z.F := sum_comm
  rw [← mul_sum,← Nat.cast_sum,hits,sum_add_distrib,← mul_sum,← mul_sum,paid] at total
  change 34 * (ordered z.F : ℝ) ≤
    2*z.repeatCost z.F + ((ordered z.F:ℝ)-2)*z.D z.F at total
  linarith only [total,z.pay z.F Subset.rfl]

private theorem orders (bad : Misses z.F 2) (small : z.D z.F ≤ 18) :
    ordered z.F = 4 ∧ ∀ p ∈ z.F, (∑ q ∈ z.F, extra q p) ≤ 1 := by
  have step (p : Edge) (hp : p ∈ z.F) :
      2 * (∑ q ∈ z.F, extra q p) + 2 ≤ ordered z.F := by
    rw [ordered_erase _ p hp]
    apply Nat.add_le_add_left
    by_contra! lo
    have h := bad _ (erase_subset _ _) (z.col_linear (erase_subset _ _) lo)
    rw [card_erase_of_mem hp] at h
    omega
  have lo : 4 ≤ ordered z.F := by
    by_contra! small
    have zero (p : Edge) (hp : p ∈ z.F) : (∑ q ∈ z.F, extra q p) = 0 := by
      have := step p hp
      omega
    have eq : ordered z.F = 0 := by
      rw [ordered,sum_comm]
      exact sum_eq_zero zero
    have h := bad _ Subset.rfl (z.col_linear Subset.rfl (by omega))
    omega
  have b := z.order_budget step
  have c := mul_le_mul_of_nonneg_left small (show 0 ≤ (ordered z.F:ℝ)+4 by positivity)
  have cut : (ordered z.F : ℝ) < 5 := by linarith only [b,c,z.high_nonneg z.F]
  have up : ordered z.F < 5 := by exact_mod_cast cut
  exact ⟨by omega,fun p hp => by have := step p hp;omega⟩

private theorem star_four {x : Site} (h : deg z.F x = 4)
    (cost : z.highCost z.F ≤ 4) (ord : ordered z.F = 4)
    (cap : ∀ p ∈ z.F, (∑ q ∈ z.F, extra q p) ≤ 1) :
    star z.F x = z.F.filter (fun p => 0 < ∑ q ∈ z.F, extra q p) := by
  let C := z.F.filter (fun p => 0 < ∑ q ∈ z.F, extra q p)
  have count : C.card ≤ 4 := calc
    _ = ∑ _i ∈ C, 1 := by simp
    _ ≤ ∑ p ∈ C, ∑ q ∈ z.F, extra q p := sum_le_sum (fun _ hp => (mem_filter.mp hp).2)
    _ ≤ ∑ p ∈ z.F, ∑ q ∈ z.F, extra q p := sum_le_sum_of_subset (filter_subset _ _)
    _ = 4 := by rw [sum_comm];exact ord
  apply eq_of_subset_of_card_le _ (count.trans h.ge)
  intro p hp
  have pf := (z.petals_mem.mp hp).1
  refine mem_filter.mpr ⟨pf,?_⟩
  by_contra! zero
  have bd := star_lost z.F x
  have hh := z.four_hard x h cost
  have sub : star z.F x ⊆ z.F := filter_subset _ _
  have eq : ordered (star z.F x) ≤ ∑ p ∈ star z.F x, ∑ q ∈ z.F, extra q p := by
    rw [ordered,sum_comm]
    exact sum_le_sum fun _ _ => sum_le_sum_of_subset sub
  have top := sum_le_sum (s := (star z.F x).erase p) (fun q hq => cap q (sub (mem_erase.mp hq).2))
  rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hp] at top
  rw [← add_sum_erase _ _ hp] at eq
  unfold deg at h
  omega

theorem nine_out (nine : z.F.card = 9) : False := by
  have e := z.total
  norm_num [nine] at e
  have sm : z.D z.F ≤ 18 := by linarith [z.P_nonneg,z.S_nonneg,z.dn]
  have max (x : Site) : deg z.F x ≤ 4 := by
    have u := z.six_upper (by linarith) x
    by_contra! more
    rcases (show deg z.F x = 5 ∨ deg z.F x = 6 by omega) with f|f
    · linarith [z.five_local x f,z.local_le x]
    have l := z.load_floor x 6 f.ge
    norm_num at l
    linarith [z.local_le x]
  have bad : Misses z.F 2 := by
    intro A a l
    have := z.no_eight (.inl ⟨nine,sm⟩) (fun x => (max x).trans (by decide)) a l
    omega
  have r := z.peel Subset.rfl Subset.rfl bad (.inl (by linarith))
  rw [z.bill_cost] at r
  norm_num at r
  have cost : z.highCost z.F ≤ 4 := by linarith [z.pay _ Subset.rfl]
  obtain ⟨ord,cap⟩ := z.orders bad sm
  have few : (univ.filter (fun x => deg z.F x = 4)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    have f := (mem_filter.mp hx).2
    have g := (mem_filter.mp hy).2
    have same := (z.star_four f cost ord cap).trans (z.star_four g cost ord cap).symm
    by_contra ne
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (star z.F x).card by change 0 < deg z.F x; omega)
    have both (q : Edge) (hq : q ∈ star z.F x) : ({x,y} : Edge) ⊆ q :=
      insert_subset (mem_filter.mp hq).2 (singleton_subset_iff.mpr
        (mem_filter.mp (show q ∈ star z.F y from same ▸ hq)).2)
    have count := sum_le_sum (s := (star z.F x).erase p) (fun q hq => show 1 ≤ extra q p by
      obtain ⟨dif,mq⟩ := mem_erase.mp hq
      have c := card_le_card (subset_inter (both q mq) (both p hp))
      rw [card_pair ne] at c
      rw [extra,ite_eq_right dif]; omega)
    rw [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hp] at count
    have one := (sum_le_sum_of_subset (f := fun q => extra q p)
      ((erase_subset p _).trans (show star z.F x ⊆ z.F from filter_subset _ _))).trans
      (cap p (mem_filter.mp hp).1)
    unfold deg at f
    omega
  have u := sum_le_sum (s := (univ : Finset Site)) fun x _ =>
    show 3*(deg z.F x*deg z.F x) ≤ 8*deg z.F x +
      (if 3 ≤ deg z.F x then 3 else 0) + (if deg z.F x = 4 then 13 else 0) by
        generalize eq : deg z.F x = n
        have hi := max x
        rw [eq] at hi
        interval_cases n <;> decide
  have v := sum_le_sum (s := (univ : Finset Site)) fun x _ =>
    show (if 3 ≤ deg z.F x then 3 else 0) + (if deg z.F x = 4 then 1 else 0) ≤ deg z.F x by
      split_ifs <;> omega
  rw [← mul_sum,ordered_eq z.F z.all_fours z.four_hits,sum_add_distrib,sum_add_distrib,← mul_sum,
    sum_deg _ z.all_fours,← sum_filter,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at u
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
    sum_deg _ z.all_fours] at v
  rw [nine,ord] at u
  rw [nine] at v
  omega

end Stars15.Frame78
