module

public import Lemma031.Large78
public import Lemma031.Star78

@[expose] public section

open Finset
namespace Stars15.Frame78
variable (z : Frame78)

/-- A set of size at least six misses at most nine sites. Thus its extra
contacts with the star plus the repeated slots cover all but nine slots. -/
private theorem mixed_slots (x : Site) (q : Edge) (hq : 6 ≤ q.card) (hx : x ∈ q) :
    3 * deg z.F x ≤ 9 + lost z.F x + ∑ p ∈ star z.F x, extra p q := by
  have e : (∑ y ∈ univ.erase x, if y ∈ q then freq z.F x y else 0) =
      ∑ p ∈ star z.F x, extra p q := by
    calc
      _ = ∑ y ∈ univ.erase x, ∑ p ∈ star z.F x, if y ∈ p ∧ y ∈ q then (1 : ℕ) else 0 := by
        apply sum_congr rfl
        intro y _
        by_cases hy : y ∈ q <;> simp [hy, freq,deg,star]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro p hp
        have ne : p ≠ q := by
          intro he
          subst q
          have := (mem_filter.mp (z.petals_mem.mp hp).1).2
          omega
        rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
        have eq : (univ.erase x).filter (fun y => y ∈ p ∧ y ∈ q) = (p ∩ q).erase x := by
          ext; simp
        rw [eq,card_erase_of_mem (mem_inter.mpr ⟨(z.petals_mem.mp hp).2,hx⟩),
            extra,ite_eq_right ne]
  have count : (∑ y ∈ univ.erase x, if y ∈ q then 0 else (1 : ℕ)) ≤ 9 := by
    have eqn (y : Site) : (if y ∈ q then 0 else (1 : ℕ)) = if y ∉ q then 1 else 0 := by simp
    simp only [eqn]
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    have eq : (univ.erase x).filter (fun y => y ∉ q) = univ \ q := by
      ext i
      simp only [mem_filter,mem_erase,mem_univ,mem_sdiff]
      by_cases hi : i = x <;> simp [hi,hx]
    rw [eq,card_sdiff_of_subset (subset_univ q),card_univ,Fintype.card_fin]
    omega
  have h := sum_le_sum (s := univ.erase x) (f := freq z.F x)
    (g := fun y => (if y ∈ q then 0 else 1) + (freq z.F x y - 1) +
        (if y ∈ q then freq z.F x y else 0)) (fun y _ => by split <;> omega)
  rw [sum_add_distrib,sum_add_distrib,e,z.slots] at h
  unfold lost
  omega

/-- Five incident fours and a single large high set through x demand a
larger local budget than the total premium and deficit can pay. -/
private theorem five_mixed (x : Site) (f : deg z.F x = 5) (q : Edge)
    (hq : q ∈ z.G) (six : 6 ≤ q.card) (hx : x ∈ q)
    (eq : z.w q = z.D (star z.F x) - 7)
    (low : z.D (star z.F x) ≤ 25) : False := by
  let B := z.D (star z.F x)
  let L := lost z.F x
  let J := ∑ p ∈ star z.F x, extra p q
  have b : 21 ≤ B := z.five_local x f
  change B ≤ 25 at low
  change z.w q = B - 7 at eq
  have slots : 6 ≤ L + J := by
    have h := z.mixed_slots x q six hx
    unfold L J
    omega
  have fee : (J : ℝ)*z.w q ≤ z.highCost (star z.F x) := by
    unfold highCost J
    rw [sum_comm,Nat.cast_sum,sum_mul]
    exact single_le_sum (f := fun r => ∑ p ∈ star z.F x, (extra p r : ℝ)*z.w r)
      (fun r hr => sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (z.hw r (z.high_in hr))) hq
  have price : z.repeatCost (star z.F x) + (J : ℝ)*z.w q ≤ 3*B :=
    (add_le_add le_rfl fee).trans (z.pay _ (filter_subset _ _))
  have rep : (34-B)*(L:ℝ) ≤ z.repeatCost (star z.F x) ∧
      34*(L:ℝ) ≤ z.repeatCost (star z.F x) + 3*B :=
    z.local_repeat x z.deficit (show B ≤ 34 by linarith only [low])
  have j : (6:ℝ) ≤ (L:ℝ) + J := by exact_mod_cast slots
  have scaled := mul_le_mul_of_nonneg_right j (z.hw q (z.high_in hq))
  rcases (show L ≤ 3 ∨ 4 ≤ L by omega) with l|l
  · have l3 : (L:ℝ) ≤ 3 := by exact_mod_cast l
    have t := mul_nonneg (sub_nonneg.mpr l3) (show 0 ≤ z.w q - (34-B) by linarith only [eq,b])
    linarith only [low,eq,price,rep.1,scaled,t]
  · have l4 : (4:ℝ) ≤ L := by exact_mod_cast l
    have t := mul_nonneg (sub_nonneg.mpr l4) (show 0 ≤ 34-z.w q by linarith only [eq,low])
    linarith only [low,eq,price,rep.2,scaled,t]

theorem outside_three (c : z.Q.card = 3) : ∃ x, star z.Q x = ∅ := by
  by_contra! no
  have l := z.covered_size z.Q (z.q_sub.trans (filter_subset _ _))
    (card_pos.mp (by omega)) (fun x => card_pos.mpr (no x))
  rw [sum_congr rfl (fun q hq => z.q_size hq),sum_const,smul_eq_mul,c] at l
  omega

theorem lower_q (b : Edge) (sg : z.N = {b}) (q : Edge) (h : q ∈ z.Q) :
    4*(z.H - z.w b - z.w q) ≤ 129*((z.Q.card-1:ℕ):ℝ) := by
  have e := z.q_le (z.Q.erase q) (erase_subset _ _)
  rw [card_erase_of_mem h] at e
  have qsum := z.q_summand b sg
  rw [← add_sum_erase _ _ h] at qsum
  linarith

theorem eleven_mixed (t : z.F.card = 11) (tq : z.Q.card = 3) (tn : z.N.card = 1) :
    False := by
  have m := z.global_floor 3 (by decide) (by omega)
  norm_num at m
  have tight := z.tight_all (by have := z.ranks_card; omega)
  obtain ⟨b,hb,six,sg,pr,top,_⟩ := z.mixed tn
  have e := z.accounting
  have a := z.total
  norm_num [t,tq] at e a top
  have lb : z.w b ≤ z.P := by
    rw [pr]
    apply le_mul_of_one_le_left (z.hw b (z.high_in hb))
    have k : (6:ℝ) ≤ b.card := by exact_mod_cast six
    linarith
  have dn := z.dn
  have sl := z.S_nonneg
  have up : z.D z.F ≤ 299/8 := by linarith
  have max (x : Site) : deg z.F x ≤ 5 := by
    by_contra! ge
    have f := le_antisymm (z.six_upper (by linarith) x) ge
    have lc := z.high_load x
    norm_num [f] at lc
    have small := z.local_le x
    have live : (star z.G x).Nonempty := card_pos.mp (z.meets_all (by linarith) tight x)
    obtain ⟨q,hq⟩ := live
    obtain ⟨qG,xq⟩ := mem_filter.mp hq
    have bound := z.high_at qG xq
    have slack := z.slack_nonneg x
    rcases z.q_or_n qG with h|h
    · have l := z.lower_q b sg q h
      norm_num [tq] at l
      linarith only [l,e,a,sl,dn,lb,bound,slack,lc,small,m]
    · rw [sg,mem_singleton] at h
      rw [h] at bound
      linarith only [e,top,dn,bound,slack,lc,small]
  have low := z.deficit_floor (A := z.F) Subset.rfl (m := 4) (by
    intro A s l
    have := z.no_eight (.inr (.inr ⟨t,up⟩)) max s l
    omega) le_rfl
  norm_num at low
  obtain ⟨x,off⟩ := z.outside_three tq
  have on : star z.G x = {b} := by
    have non : (star z.G x).Nonempty := card_pos.mp (z.meets_all (by linarith) tight x)
    have sub : star z.G x ⊆ ({b} : Family) := by
      intro p hp
      obtain ⟨g,inP⟩ := mem_filter.mp hp
      rcases z.q_or_n g with h|h
      · have hv : p ∈ star z.Q x := mem_filter.mpr ⟨h,inP⟩
        rw [off] at hv
        contradiction
      · rw [← sg];exact h
    exact eq_of_subset_of_card_le sub (by rw [card_singleton];exact card_pos.mpr non)
  have xq := (mem_filter.mp (show b ∈ star z.G x by rw [on];simp)).2
  have load' : load z.G z.w x = z.w b := by rw [load,on,sum_singleton]
  have zero := z.slack_zero tight x
  have five : deg z.F x = 5 := by
    rcases (max x).eq_or_lt with eq|lt
    · exact eq
    linarith [z.cover_four x (by omega)]
  have cost := z.high_load x
  norm_num [five] at cost
  exact z.five_mixed x five b hb six xq (by linarith) (by linarith)

end Stars15.Frame78
