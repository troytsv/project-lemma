import Remainder47
import Slack47

open Finset
namespace Stars15.Wide
variable (z : Wide)

theorem six_remainder (x : Site) (six : deg z.F x = 6)
    (small : z.D (star z.F x) ≤ 10) (tight : z.D (star z.F x) ≤ 27/4 + z.slack x) :
    lost z.F x ≤ 4 ∧ ∀ y ∈ univ.erase x, z.remSix x y ≤ 1/2 := by
  have paid := z.pay_slack x
  rw [six] at paid
  norm_num only at paid
  have nn := z.remSix_nn x small
  have bound : (∑ y ∈ univ.erase x, z.remSix x y) + 10*(lost z.F x : ℝ) ≤ 81/2 := by
    rw [z.remSix_total]
    linarith [z.high_nonneg (star z.F x)]
  constructor
  · by_contra! many
    have ge : (5:ℝ) ≤ lost z.F x := by exact_mod_cast (show 5 ≤ lost z.F x by omega)
    linarith [sum_nonneg (s := univ.erase x) (fun y _ => nn y)]
  · intro y hy
    have ge : (4:ℝ) ≤ lost z.F x := by
      exact_mod_cast (show 4 ≤ lost z.F x by have := z.min_lost x; omega)
    linarith [single_le_sum (f := z.remSix x) (fun i _ => nn i) hy]

/-- If a row of deficit at most one half repeats at a second site with q,
then q and the erased maximum-deficit row r alone overspend the budget. -/
theorem six_neighbor (x : Site) (tight : z.D (star z.F x) ≤ 27/4 + z.slack x)
    (r : Edge) (hr : r ∈ star z.F x)
    (maximal : ∀ q ∈ star z.F x, 5-z.w q ≤ 5-z.w r)
    (p q : Edge) (hp : p ∈ star z.F x) (hq : q ∈ star z.F x)
    (qr : q ≠ r) (pair : 1 ≤ extra p q) : 1/2 < 5-z.w p := by
  by_contra! low
  have qs := z.in_s (z.petals_mem.mp hq).1
  have le : z.w q ≤ ∑ t ∈ z.s, (extra p t : ℝ)*z.w t :=
    (le_mul_of_one_le_left (z.hw q qs) (by exact_mod_cast pair : (1:ℝ) ≤ extra p q)).trans
      (single_le_sum (f := fun t => (extra p t : ℝ)*z.w t)
        (fun t ht => mul_nonneg (Nat.cast_nonneg _) (z.hw t ht)) qs)
  have sub : ({q,r} : Family) ⊆ star z.F x := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with eq|eq
    · exact eq ▸ hq
    · exact eq ▸ hr
  have two : (∑ t ∈ ({q,r} : Family), (5-z.w t)) ≤ z.D (star z.F x) :=
    sum_le_sum_of_subset_of_nonneg sub (fun t ht _ => z.deficit t (z.petals_mem.mp ht).1)
  rw [sum_pair qr] at two
  linarith [maximal q hq,z.charge_slack x p hp,z.slack_nonneg x]

/-- At degree six the small local deficit is strictly greater than 27/4
plus slack, regardless of high-edge incidence. -/
theorem six_strict (x : Site) (six : deg z.F x = 6) (small : z.D (star z.F x) ≤ 10) :
    27/4 + z.slack x < z.D (star z.F x) := by
  by_contra! tight
  obtain ⟨lost4,tiny⟩ := z.six_remainder x six small tight
  have few := z.few_large x lost4 tiny
  have c : (star z.F x).card = 6 := six
  obtain ⟨r,hr,maximal⟩ := exists_max_image (star z.F x) (fun t => 5-z.w t)
    (card_pos.mp (by omega))
  obtain ⟨p,hp,q,hq,ne,pair⟩ := z.five_collision x ((star z.F x).erase r)
    (erase_subset _ _) (by rw [card_erase_of_mem hr,c])
  obtain ⟨pr,ps⟩ := mem_erase.mp hp
  obtain ⟨qr,qs⟩ := mem_erase.mp hq
  have pl := z.six_neighbor x tight r hr maximal p q ps qs qr pair
  have rev : 1 ≤ extra q p := by
    simpa only [extra,ite_eq_right ne,ite_eq_right ne.symm,inter_comm q p] using pair
  have ql := z.six_neighbor x tight r hr maximal q p qs ps pr rev
  have rl : 1/2 < 5-z.w r := pl.trans_le (maximal p ps)
  let L := (star z.F x).filter (fun t => 1/2 < 5-z.w t)
  have sub : ({p,q,r} : Family) ⊆ L := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with eq|eq|eq
    · exact eq ▸ (show p ∈ L from mem_filter.mpr ⟨ps,pl⟩)
    · exact eq ▸ (show q ∈ L from mem_filter.mpr ⟨qs,ql⟩)
    · exact eq ▸ (show r ∈ L from mem_filter.mpr ⟨hr,rl⟩)
  have bound := (card_le_card sub).trans few
  simp [ne,pr,qr] at bound

theorem no_six_out (cap : z.C = 93/4) (x : Site) (out : star z.G x = ∅)
    (six : deg z.F x = 6) (small : z.D (star z.F x) ≤ 10) : False := by
  have high := z.high_load x
  rw [load,out,sum_empty,cap,six] at high
  norm_num only at high
  linarith [z.six_strict x six small]

end Stars15.Wide
