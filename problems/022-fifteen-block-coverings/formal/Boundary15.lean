import Mass15

open Finset
namespace Stars15.Model
variable (z : Model)

theorem some_large (ht : 10 ≤ z.F.card) : ∃ x, 4 ≤ deg z.F x := by
  by_contra! bad
  have hi : ∀ p ∈ z.F, ∀ q ∈ z.F, (p ∩ q).Nonempty :=
    fun p hp q hq => z.hi p (z.in_s hp) q (z.in_s hq)
  have ha : ∀ p ∈ z.F, p.card = 4 := fun _ hp => z.size_F hp
  have low := sum_le_sum (s := univ) (fun x _ =>
    Nat.mul_le_mul_right (deg z.F x) (show deg z.F x ≤ 3 by have := bad x; omega))
  rw [ordered_eq _ ha hi,← mul_sum,sum_deg _ ha] at low
  nlinarith [Nat.zero_le (ordered z.F)]

theorem no_little (ht : 10 ≤ z.F.card) (sm : z.D z.F < 5/2) (sl : z.D z.F + 2*z.S < 8) : False := by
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

theorem outside_five (small : z.S ≤ 10) (x : Site) (out : star z.G x = ∅) : 5 ≤ deg z.F x := by
  let L := load z.s z.w x
  have hL : 14 ≤ L := by
    have := (z.slack_le x).trans small
    unfold slack at this
    change 14 ≤ load z.s z.w x
    linarith
  have matchL : (∑ p ∈ star z.F x, z.w p) = L := by
    have h := z.parts x
    have zero : load z.G z.w x = 0 := by simp [load,out]
    rw [zero,add_zero] at h
    exact h
  have local_cap (p : Edge) (hp : p ∈ star z.F x) : 3*z.w p ≤ L-9 := by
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
    linarith [z.hm]
  have ar := sum_le_sum local_cap
  rw [← mul_sum,matchL,sum_const,nsmul_eq_mul] at ar
  by_contra! fail
  have d : ((star z.F x).card:ℝ) ≤ 4 := by
    exact_mod_cast (show (star z.F x).card ≤ 4 from (show deg z.F x ≤ 4 by omega))
  have hl : L ≤ 24 := z.hc x
  linarith [mul_le_mul_of_nonneg_right d (show 0 ≤ L-9 by linarith)]

theorem high_cover (tight : ∀ x, load z.s z.w x = 24) (small : z.D z.F < 11) :
    ∀ x, (star z.G x).Nonempty := by
  intro x
  by_contra! out
  have five := z.outside_five (by rw [z.total_tight tight]; norm_num) x out
  have nn := z.high_load x
  rw [show load z.G z.w x = 0 by simp [load,out], slack,tight] at nn
  have le := z.local_le x
  have atmost : deg z.F x ≤ 6 := by
    by_contra! h
    have d : (7:ℝ) ≤ deg z.F x := by exact_mod_cast (show 7 ≤ deg z.F x by omega)
    linarith
  obtain hf|hs : deg z.F x = 5 ∨ deg z.F x = 6 := by omega
  · rw [hf] at nn
    norm_num at nn
    have less : z.D (star z.F x) ≤ 10 := by linarith
    have p := (z.local_repeat x z.deficit less).1
    have dl : (1:ℝ) ≤ lost z.F x := by
      exact_mod_cast (show 1 ≤ lost z.F x by have := z.min_lost x; omega)
    linarith [mul_le_mul_of_nonneg_left dl (sub_nonneg.mpr less),
      z.pay (star z.F x) (filter_subset _ _),z.high_nonneg (star z.F x)]
  · rw [hs] at nn
    norm_num at nn
    linarith [z.at_six x hs]

end Stars15.Model
