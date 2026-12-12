import Local47
import Six47

open Finset
namespace Stars15.Wide
variable (z : Wide)

/-- Three intersecting quints omit a site of the 15 labels. -/
private theorem off_quints (tq : z.Q.card = 3) :
    ∃ x : Site, ∀ p ∈ z.Q, x ∉ p := by
  obtain ⟨a,b,c,_,_,_,abc⟩ := card_eq_three.mp tq
  have ha : a ∈ z.Q := by simp [abc]
  have hb : b ∈ z.Q := by simp [abc]
  have hc : c ∈ z.Q := by simp [abc]
  have one := card_pos.mpr (z.hi a (z.high_in (z.q_sub ha)) b (z.high_in (z.q_sub hb)))
  have u := card_union_add_card_inter a b
  have v := card_union_add_card_inter (a ∪ b) c
  rw [z.q_size ha,z.q_size hb] at u
  rw [z.q_size hc] at v
  have hp : 0 < (univ \ ((a ∪ b) ∪ c)).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨x,hx⟩ := card_pos.mp hp
  have miss := (mem_sdiff.mp hx).2
  refine ⟨x,fun p h => ?_⟩
  simp only [abc,mem_insert,mem_singleton] at h
  simp only [mem_union,not_or] at miss
  rcases h with rfl|rfl|rfl <;> tauto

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
    (eq : z.w q = z.D (star z.F x) - 7/4)
    (low : z.D (star z.F x) ≤ 31/4) : False := by
  let B := z.D (star z.F x)
  let L := lost z.F x
  let J := ∑ p ∈ star z.F x, extra p q
  have b : 53/8 ≤ B := z.five_local x f
  change B ≤ 31/4 at low
  change z.w q = B - 7/4 at eq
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
  have rep : (10-B)*(L:ℝ) ≤ z.repeatCost (star z.F x) ∧
      10*(L:ℝ) ≤ z.repeatCost (star z.F x) + 3*B :=
    z.local_repeat x z.deficit (show B ≤ 10 by linarith only [low])
  have j : (6:ℝ) ≤ (L:ℝ) + J := by exact_mod_cast slots
  have scaled := mul_le_mul_of_nonneg_right j (z.hw q (z.high_in hq))
  rcases (show L ≤ 3 ∨ 4 ≤ L by omega) with l|l
  · have l3 : (L:ℝ) ≤ 3 := by exact_mod_cast l
    have t := mul_nonneg (sub_nonneg.mpr l3) (show 0 ≤ z.w q - (10-B) by linarith only [eq,b])
    linarith only [low,eq,price,rep.1,scaled,t]
  · have l4 : (4:ℝ) ≤ L := by exact_mod_cast l
    have t := mul_nonneg (sub_nonneg.mpr l4) (show 0 ≤ 10-z.w q by linarith only [eq,low])
    linarith only [low,eq,price,rep.2,scaled,t]

/-- With eleven fours, three quints and one larger set, the load and
deficit constraints are incompatible at the fixed capacity. -/
theorem mixed47 (cap : z.C = 93/4) (t : z.F.card = 11)
    (tq : z.Q.card = 3) (tn : z.N.card = 1)
    (tight : ∀ x, load z.s z.w x = z.C) (lower : 53/8 ≤ z.D z.F) : False := by
  obtain ⟨q,hq,six,one,pr,_,_⟩ := z.mixed tn
  have dn := z.delta_nonneg
  have bal := z.balance
  have acc := z.accounting
  norm_num [t] at acc
  have zero := z.total_tight tight
  have premium : z.w q ≤ z.P := by
    have hi : (6:ℝ) ≤ q.card := by exact_mod_cast six
    rw [pr]
    exact le_mul_of_one_le_left (z.hw q (z.high_in hq)) (by linarith only [hi])
  have budget : z.D z.F + z.w q ≤ 55/4 := by linarith
  have quint (p : Edge) (hp : p ∈ z.Q) : z.w p ≤ 153/16 := by
    have bound := z.weight_cap p (z.high_in (z.q_sub hp))
    norm_num [z.q_size hp] at bound
    linarith only [bound,dn,cap]
  have total := sum_le_sum quint
  rw [sum_const,nsmul_eq_mul,tq] at total
  norm_num at total
  have highs := z.ranks_sum z.w
  rw [one,sum_singleton] at highs
  change _ + z.w q = z.H at highs
  have margin : z.D z.F ≤ z.w q + 91/16 := by linarith
  have upper : z.D z.F ≤ 311/32 := by linarith only [budget,margin]
  obtain ⟨x,missing⟩ := z.off_quints tq
  have le := z.local_le x
  have tiny : z.D (star z.F x) ≤ 10 := by linarith only [upper,le]
  have deg6 : deg z.F x ≤ 6 := by
    by_contra! bad
    have bound := z.load_floor x 7 (by omega)
    norm_num at bound
    linarith only [tiny,bound,cap]
  have unique (r : Edge) (hr : r ∈ star z.G x) : r = q := by
    obtain ⟨hg,hx⟩ := mem_filter.mp hr
    rcases z.q_or_n hg with h|h
    · exact (missing r h hx).elim
    · simpa [one] using h
  have eq := z.high_load x
  rw [slack,tight,sub_self,sub_zero,cap] at eq
  have hx : x ∈ q := by
    by_contra absent
    have out : star z.G x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact absent ((unique p hp) ▸ (mem_filter.mp hp).2)
    have ge := z.outside_five (by linarith) x out
    rcases (show deg z.F x = 5 ∨ deg z.F x = 6 by omega) with h|h
    · rw [load,out,sum_empty,h] at eq
      norm_num at eq
      linarith only [eq,z.five_local x h]
    · exact z.no_six_out cap x out h tiny
  have single : star z.G x = {q} := by
    ext r
    rw [mem_singleton]
    exact ⟨unique r,fun e => e.symm ▸ (show q ∈ star z.G x from mem_filter.mpr ⟨hq,hx⟩)⟩
  rw [load,single,sum_singleton] at eq
  rcases (show deg z.F x ≤ 3 ∨ deg z.F x = 4 ∨ deg z.F x = 5 ∨ deg z.F x = 6
      by omega) with f|f|f|f
  · have d : (deg z.F x : ℝ) ≤ 3 := by exact_mod_cast f
    linarith only [eq,d,z.petal_deficit x,budget,lower]
  · norm_num [f] at eq
    linarith only [eq,z.four_local x f,budget,lower]
  · norm_num [f] at eq
    exact z.five_mixed x f q hq six hx (by linarith only [eq]) (by linarith only [budget,eq,le])
  · norm_num [f] at eq
    linarith only [eq,margin,le]

end Stars15.Wide
