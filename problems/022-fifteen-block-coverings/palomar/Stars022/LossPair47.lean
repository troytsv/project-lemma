module

public import Stars022.Local47
public import Stars022.OriginalTriple47
public import Stars022.Outside47

@[expose] public section

-- Mixed47.lean
section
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
end

-- Pure47.lean
section
open Finset
namespace Stars15.Wide

private theorem pure_incidence (A : Family) (f : Site → ℕ) :
    (∑ x, deg A x * f x) = ∑ p ∈ A, ∑ x ∈ p, f x := by
  calc
    _ = ∑ x : Site, ∑ p ∈ A, if x ∈ p then f x else 0 := by
      apply sum_congr rfl
      intro x _
      rw [← sum_filter,sum_const,smul_eq_mul]
      rfl
    _ = _ := by
      rw [sum_comm]
      simp only [← sum_filter, filter_mem_eq_inter, univ_inter]

/-- Eight rows of total size 36 cannot avoid one site while each pair meets once.
    The intersection count gives 92 for the degree square sum, but the integer
    bound d² ≥ 5d-6 on the remaining fourteen sites gives at least 96. -/
private theorem pure_moment (A : Family) (x : Site) (size : A.card = 8)
    (tot : (∑ p ∈ A, p.card) = 36) (off : ∀ p ∈ A, x ∉ p)
    (linear : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → (p ∩ q).card = 1) : False := by
  have sum : (∑ y, deg A y) = 36 := by
    simpa using (pure_incidence A (fun _ => 1)).trans (by simpa using tot :
      (∑ p ∈ A, ∑ _y ∈ p, (1:ℕ)) = 36)
  have row (p : Edge) (hp : p ∈ A) : (∑ y ∈ p, deg A y) = p.card + 7 := by
    calc
      _ = ∑ y ∈ p, ∑ q ∈ A, if y ∈ q then 1 else 0 := by simp [deg,star]
      _ = ∑ q ∈ A, (p ∩ q).card := by
        rw [sum_comm]
        apply sum_congr rfl
        intro q _
        rw [← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,mul_one]
      _ = _ := by
        rw [← add_sum_erase A (fun q => (p ∩ q).card) hp, inter_self]
        have h : (∑ q ∈ A.erase p, (p ∩ q).card) = ∑ _q ∈ A.erase p, 1 :=
          sum_congr rfl fun q hq => linear p hp q (mem_erase.mp hq).2 (mem_erase.mp hq).1.symm
        rw [h,sum_const,smul_eq_mul,mul_one,card_erase_of_mem hp,size]
  have squares : (∑ y, deg A y * deg A y) = 92 := by
    rw [pure_incidence A (deg A),sum_congr rfl row,sum_add_distrib,tot,
      sum_const,smul_eq_mul,size]
  have zero : deg A x = 0 := by
    rw [deg,star,card_eq_zero,filter_eq_empty_iff]
    exact off
  have point (y : Site) : 5*deg A y ≤ deg A y * deg A y + 6 := by
    by_cases lo : deg A y ≤ 2
    · interval_cases deg A y <;> decide
    · have a : 3 ≤ deg A y := by omega
      nlinarith [Nat.mul_le_mul_left (deg A y - 3) (show 2 ≤ deg A y by omega)]
  have bound := sum_le_sum (s := univ.erase x) (fun y _ => point y)
  rw [← add_sum_erase _ _ (mem_univ x),zero] at sum squares
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,
    card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin] at bound
  omega

variable (z : Wide)

private theorem pure_seven (cap : z.C = 93/4) (x : Site) (miss : star z.G x = ∅)
    (tight : ∀ y, load z.s z.w y = z.C) (bd : z.D z.F ≤ 55/4) :
    deg z.F x = 7 ∧ z.D (star z.F x) = 47/4 := by
  have slack : z.slack x = 0 := sub_eq_zero.mpr (tight x).symm
  have eq := z.high_load x
  rw [load,miss,sum_empty,slack,cap] at eq
  have low := z.outside_five (by rw [z.total_tight tight]; norm_num) x miss
  have upper := (z.local_le x).trans bd
  have lim : deg z.F x ≤ 7 := by
    by_contra! large
    have h : (8:ℝ) ≤ deg z.F x := by exact_mod_cast (show 8 ≤ deg z.F x by omega)
    linarith
  rcases (show deg z.F x = 5 ∨ deg z.F x = 6 ∨ deg z.F x = 7 by omega) with h|h|h
  · norm_num [h] at eq
    linarith [z.five_local x h]
  · norm_num [h] at eq
    exact (z.no_six_out cap x miss h (by linarith)).elim
  · norm_num [h] at eq
    exact ⟨h, by linarith⟩

/-- A second contact consumes the weight of the other row. -/
private theorem pure_contact (p q : Edge) (hp : p ∈ z.s) (hq : q ∈ z.s)
    (ne : p ≠ q) (twice : 2 ≤ (p ∩ q).card) :
    z.w q + ((p.card:ℝ)-1)*z.w p ≤ z.C*(p.card:ℝ)-(4*z.C-15)-z.delta := by
  have unit : 1 ≤ extra p q := by
    rw [extra,ite_eq_right ne]
    omega
  have bound : z.w q ≤ ∑ r ∈ z.s, (extra p r : ℝ) * z.w r :=
    (le_mul_of_one_le_left (z.hw q hq) (by exact_mod_cast unit : (1:ℝ) ≤ extra p q)).trans
      (single_le_sum (f := fun r => (extra p r : ℝ) * z.w r)
        (fun r hr => mul_nonneg (Nat.cast_nonneg _) (z.hw r hr)) hq)
  exact (add_le_add bound le_rfl).trans (z.edge_charge p hp)

private theorem pure_complement (cap : z.C = 93/4) (G : Family) (sg : G ⊆ z.G) (card : G.card = 4)
    (quints : ∀ q ∈ G, q.card = 5) (A : Family) (sub : A ⊆ G) :
    4 * ((∑ p ∈ G, z.w p) - ∑ p ∈ A, z.w p) ≤ (4-(A.card:ℝ)) * (153/4-z.delta) := by
  have single (p : Edge) (hp : p ∈ G \ A) : 4*z.w p ≤ 153/4-z.delta := by
    have hg := (mem_sdiff.mp hp).1
    have h := z.weight_cap p (z.high_in (sg hg))
    norm_num [quints p hg,cap] at h
    linarith
  have h := sum_le_sum single
  have part : (∑ p ∈ G \ A, z.w p) + (∑ p ∈ A, z.w p) = (∑ p ∈ G, z.w p) := sum_sdiff sub
  rw [← mul_sum,sum_const,nsmul_eq_mul,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),
    card] at h
  norm_num only at h
  linarith

private theorem pure_linear (cap : z.C = 93/4) (G : Family) (sg : G ⊆ z.G) (card : G.card = 4)
    (quints : ∀ q ∈ G, q.card = 5)
    (hm : 139/4 ≤ ∑ p ∈ G, z.w p)
    (R : Family) (sub : R ⊆ z.F) (d : z.D R ≤ 2) :
    ∀ p ∈ R ∪ G, ∀ q ∈ R ∪ G, p ≠ q → (p ∩ q).card = 1 := by
  have inc : R ∪ G ⊆ z.s :=
    union_subset (sub.trans (filter_subset _ _)) (sg.trans (filter_subset _ _))
  have upper := pure_complement z cap G sg card quints
  have weight (p : Edge) (hp : p ∈ G) : 6 < z.w p := by
    have h := upper {p} (singleton_subset_iff.mpr hp)
    norm_num at h
    linarith only [hm,z.delta_nonneg,h]
  have mixed (p : Edge) (hp : p ∈ R) (q : Edge) (hq : q ∈ G)
      (e : z.w q + ((p.card:ℝ)-1)*z.w p ≤ z.C*(p.card:ℝ)-(4*z.C-15)-z.delta) : False := by
    have b : 5-z.w p ≤ z.D R :=
      single_le_sum (f := fun t => 5-z.w t) (fun t ht => z.deficit t (sub ht)) hp
    norm_num [z.size_F (sub hp)] at e
    linarith only [e,b,d,weight q hq,z.delta_nonneg]
  intro p hp q hq ne
  have pos := card_pos.mpr (z.hi p (inc hp) q (inc hq))
  by_contra notone
  have two : 2 ≤ (p ∩ q).card := by omega
  have a := pure_contact z p q (inc hp) (inc hq) ne two
  have b := pure_contact z q p (inc hq) (inc hp) ne.symm (by rw [inter_comm]; exact two)
  rcases mem_union.mp hp with pr|pg <;> rcases mem_union.mp hq with qr|qg
  · have ss : ({p,q} : Family) ⊆ R := by simp [insert_subset_iff,pr,qr]
    have h : (∑ r ∈ ({p,q} : Family), (5-z.w r)) ≤ z.D R :=
      sum_le_sum_of_subset_of_nonneg ss (fun u hu _ => z.deficit u (sub hu))
    rw [sum_pair ne] at h
    norm_num [z.size_F (sub pr),z.size_F (sub qr)] at a b
    linarith only [h,a,b,d,z.delta_nonneg]
  · exact mixed p pr q qg a
  · exact mixed q qr p pg b
  · have h := upper {p,q} (by simp [insert_subset_iff,pg,qg])
    norm_num [quints p pg,quints q qg,cap,ne,sum_pair ne] at a b h
    linarith only [h,a,b,hm,z.delta_nonneg]

/-- A common endgame for eleven fours at degree seven and ten at degree six.
    Four fours off x leave at most two deficit units. Four heavy quints off x
    force the same eight linear rows in either case. -/
theorem off_four47 (cap : z.C = 93/4) (x : Site) (G : Family) (sg : G ⊆ z.G)
    (card : G.card = 4) (quints : ∀ q ∈ G, q.card = 5)
    (mass : 139/4 ≤ ∑ q ∈ G, z.w q) (away : ∀ q ∈ G, x ∉ q)
    (four : (z.F \ star z.F x).card = 4) (residual : z.D (z.F \ star z.F x) ≤ 2) : False := by
  let R := z.F \ star z.F x
  have sub : R ⊆ z.F := sdiff_subset
  change R.card = 4 at four
  have disjoint := (z.disj_parts.mono_left sub).mono_right sg
  refine pure_moment (R ∪ G) x ?_ ?_ ?_
    (pure_linear z cap G sg card quints mass R sub residual)
  · rw [card_union_of_disjoint disjoint,card,four]
  · have r (p : Edge) (hp : p ∈ R) : p.card = 4 := z.size_F (sub hp)
    rw [sum_union disjoint,sum_congr rfl r,sum_congr rfl quints,sum_const,sum_const,
      smul_eq_mul,smul_eq_mul,card,four]
  · intro p hp hx
    rcases mem_union.mp hp with pr|pg
    · exact (mem_sdiff.mp pr).2 (mem_filter.mpr ⟨sub pr,hx⟩)
    · exact away p pg hx

theorem pure47 (z : Wide) (cap : z.C = 93/4) (t : z.F.card = 11) (card : z.G.card = 4)
    (quints : ∀ q ∈ z.G, q.card = 5) (tight : ∀ x, load z.s z.w x = z.C)
    (out : ∃ x, star z.G x = ∅) (small : z.delta ≤ 15/32) : False := by
  have premium0 : z.P = 0 := by
    unfold P
    exact sum_eq_zero fun q hq => by norm_num [quints q hq]
  have mass : z.H = 147/4 - 4*z.delta := by
    linarith only [z.balance,z.total_tight tight,premium0,cap]
  have bd : z.D z.F ≤ 55/4 := by
    have a := z.accounting
    norm_num [t] at a
    linarith only [a, mass, cap, z.delta_nonneg]
  obtain ⟨x,miss⟩ := out
  obtain ⟨seven,used⟩ := pure_seven z cap x miss tight bd
  let R := z.F \ star z.F x
  have under : star z.F x ⊆ z.F := filter_subset _ _
  have residual : z.D R ≤ 2 := by
    have h : z.D R + z.D (star z.F x) = z.D z.F := sum_sdiff under
    linarith only [h,bd,used]
  have four : R.card = 4 := by
    rw [deg] at seven
    rw [show R = z.F \ star z.F x from rfl,card_sdiff_of_subset under,t,seven]
  refine off_four47 z cap x z.G Subset.rfl card quints ?_ ?_ four residual
  · change 139/4 ≤ z.H
    linarith only [mass,small]
  · intro p pg hx
    have m : p ∈ star z.G x := mem_filter.mpr ⟨pg,hx⟩
    simp [miss] at m

end Stars15.Wide
end

-- Bounds47.lean
section
open Finset
namespace Stars15.Wide
variable (z : Wide)

theorem ceiling47 (cap : z.C = 93/4) : z.delta ≤ 15/32 := by
  have bound := Inverse.fractional z.s (fun p => 4/93 * z.w p) z.hi
    (fun p hp => mul_nonneg (by norm_num) (z.hw p hp)) (by
      intro x
      rw [← mul_sum]
      change 4 / 93 * load z.s z.w x ≤ 1
      linarith [z.hc x])
  rw [← mul_sum] at bound
  unfold delta
  linarith

theorem five_cap47 (cap : z.C = 93/4) (p : Edge) (hp : p ∈ z.G) (r : p.card = 5) :
    4*z.w p ≤ 153/4-z.delta := by
  have h := z.weight_cap p (z.high_in hp)
  norm_num [r] at h
  linarith

theorem upper47 (cap : z.C = 93/4) (n : ℕ) (hn : z.Q.card ≤ n) :
    4*(z.H-z.P) ≤ (n:ℝ)*(153/4) := by
  have le : (∑ q ∈ z.N, z.w q) ≤ z.P := by
    rw [← z.premium]
    apply sum_le_sum
    intro q hq
    have h : (6:ℝ) ≤ q.card := by exact_mod_cast z.n_size hq
    exact le_mul_of_one_le_left (z.hw q (z.high_in (z.n_sub hq))) (by linarith)
  have h : (∑ q ∈ z.Q, z.w q) + (∑ q ∈ z.N, z.w q) = z.H := z.ranks_sum z.w
  have ub := sum_le_sum (s := z.Q) (fun p hp =>
    (show 4*z.w p ≤ 153/4 by
      linarith [z.five_cap47 cap p (z.q_sub hp) (z.q_size hp),z.delta_nonneg]))
  rw [← mul_sum,sum_const,nsmul_eq_mul] at ub
  have card : (z.Q.card:ℝ) ≤ n := Nat.cast_le.mpr hn
  linarith

theorem eleven_form (cap : z.C = 93/4) (t : z.F.card = 11) (bound : z.s.card ≤ 15)
    (full : z.s.card = 15 → ∀ x, load z.s z.w x = z.C) :
    z.G.card = 4 ∧ (∀ q ∈ z.G, q.card = 5) ∧ (∀ x, load z.s z.w x = z.C) ∧
      (∃ x, star z.G x = ∅) := by
  have lo := z.eleven_floor t.ge
  have a := z.accounting
  norm_num [t] at a
  have sz := z.sizes
  have rk := z.ranks_card
  have hq : 3 ≤ z.Q.card := by
    by_contra! lt
    have ub := z.upper_const 2 (by omega)
    norm_num at ub
    linarith [z.balance,z.delta_nonneg,z.S_nonneg]
  have four : z.G.card = 4 := by
    by_contra ne
    have zero := (z.all_quints (by omega)).1
    have u := z.upper_const 3 (by omega)
    norm_num at u
    linarith [z.delta_nonneg]
  have tight := full (by omega)
  have none : z.N.card = 0 := by
    by_contra ne
    exact z.mixed47 cap t (by omega) (by omega) tight lo
  obtain ⟨zero,quints,_⟩ := z.all_quints none
  refine ⟨four,quints,tight,z.quint_out47 four quints ?_⟩
  intro q h
  linarith [z.five_cap47 cap q h (quints q h),z.balance,z.total_tight tight,z.ceiling47 cap]

theorem reduction47 (cap : z.C = 93/4) (bound : z.s.card ≤ 15)
    (full : z.s.card = 15 → ∀ x, load z.s z.w x = z.C)
    (bad : ¬Envelope.Nine z.s) : z.F.card = 10 := by
  have low := z.count_floor
  have high : z.F.card < 12 := by
    by_contra! many
    exact z.high_cases47 cap many bound full
      (fun h => by linarith [z.eleven_floor (by omega),z.S_nonneg]) (z.cover_tight47 cap)
  have hn : z.F.card ≠ 9 := fun h => bad (z.nine_rule h)
  by_contra ne
  have el : z.F.card = 11 := by omega
  obtain ⟨four,quints,tight,out⟩ := z.eleven_form cap el bound full
  exact z.pure47 cap el four quints tight out (z.ceiling47 cap)

theorem five_high47 (cap : z.C = 93/4) (bound : z.s.card ≤ 15)
    (full : z.s.card = 15 → ∀ x, load z.s z.w x = z.C)
    (bad : ¬Envelope.Nine z.s) :
    z.F.card = 10 ∧ z.G.card = 5 ∧ 4 ≤ z.Q.card ∧ (∀ x, load z.s z.w x = z.C) ∧
    5 ≤ z.D z.F ∧ z.D z.F ≤ 35/4 ∧ z.highCost z.F ≤ 4*z.D z.F - 20 := by
  have t := z.reduction47 cap bound full bad
  obtain ⟨lo,hi⟩ := z.ten_repeat47 cap t bad
  have a := z.accounting
  norm_num [t] at a
  have sz := z.sizes
  have rk := z.ranks_card
  have hq : 4 ≤ z.Q.card := by
    by_contra! lt
    have ub := z.upper47 cap 3 (by omega)
    norm_num at ub
    linarith [z.balance,z.delta_nonneg,z.S_nonneg]
  have h1 : z.D z.F + z.S ≤ 35/4 := by linarith [z.balance,z.P_nonneg,z.delta_nonneg]
  have h2 : z.D z.F ≤ 35/4 := by linarith [z.S_nonneg]
  have c : z.G.card = 5 := by
    by_contra ne
    have qs := (z.all_quints (by omega)).2.1
    obtain ⟨x,hx⟩ := z.quint_out47 (by omega) qs (by
      intro q h
      linarith [z.five_cap47 cap q h (qs q h),z.delta_nonneg])
    exact (z.cover_small47 cap (by linarith) (by linarith) x).ne_empty hx
  exact ⟨t,c,hq,full (by omega),lo,h2,hi⟩

end Stars15.Wide
end

-- DegreeSix47.lean
section
open Finset
namespace Stars15.Wide

/-- At most four high rows carrying 139/4 must be precisely four quints.
Each larger row can contribute at most its part of the rank premium. -/
private theorem heavy_four47 (z : Wide) (cap : z.C = 93/4) (cheap : z.P ≤ 15/4)
    (A : Family) (sub : A ⊆ z.G) (few : A.card ≤ 4) (mass : 139/4 ≤ ∑ p ∈ A, z.w p) :
    A.card = 4 ∧ ∀ q ∈ A, q.card = 5 := by
  let T := A.filter (fun p => p.card = 5)
  have point (p : Edge) (hp : p ∈ A) :
      z.w p ≤ (if p.card = 5 then 153/16 else 0) + ((p.card:ℝ)-5)*z.w p := by
    by_cases q : p.card = 5
    · have bound := z.weight_cap p (z.high_in (sub hp))
      norm_num [q,cap] at bound ⊢
      linarith [z.delta_nonneg]
    · have large : (6:ℝ) ≤ p.card := by
        exact_mod_cast (show 6 ≤ p.card by have := z.size_G (sub hp); omega)
      rw [ite_eq_right q,zero_add]
      exact le_mul_of_one_le_left (z.hw p (z.high_in (sub hp))) (by linarith)
  have bound := sum_le_sum point
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at bound
  have premium : (∑ p ∈ A, ((p.card:ℝ)-5)*z.w p) ≤ z.P :=
    sum_le_sum_of_subset_of_nonneg sub fun p hp _ => z.cost_nonneg p hp
  have four : 4 ≤ T.card := by
    by_contra! small
    have small' : (T.card:ℝ) ≤ 3 := by exact_mod_cast (show T.card ≤ 3 by omega)
    unfold T at small'
    linarith only [bound,cheap,premium,mass,small']
  have ss : T ⊆ A := filter_subset _ _
  have eq : T = A := eq_of_subset_of_card_le ss (few.trans four)
  rw [eq] at four
  refine ⟨le_antisymm few four, ?_⟩
  intro p hp
  have pt : p ∈ T := eq.symm ▸ hp
  exact (mem_filter.mp pt).2

theorem ten_degree47 (z : Wide) (cap : z.C = 93/4) (t : z.F.card = 10) (c : z.G.card = 5)
    (tight : ∀ x, load z.s z.w x = z.C) (lower : 5 ≤ z.D z.F) :
    ∀ x, deg z.F x ≤ 5 := by
  have account : z.H = 28 + z.D z.F + z.delta := by
    have h := z.accounting
    norm_num [t,cap] at h
    linarith only [h]
  have budget : z.D z.F + z.P ≤ 35/4 := by
    linarith only [account,z.balance,z.delta_nonneg,z.total_tight tight,cap]
  have bd : z.D z.F ≤ 35/4 := by linarith only [budget,z.P_nonneg]
  intro x
  by_contra! many
  have six : deg z.F x = 6 := by
    by_contra h
    have high := z.load_floor x 7 (by omega)
    norm_num [cap] at high
    linarith only [high,z.local_le x,bd]
  have localbd := (z.local_le x).trans bd
  have slack : z.slack x = 0 := sub_eq_zero.mpr (tight x).symm
  have paid := z.six_strict x six (by linarith only [localbd])
  have loadEq := z.high_load x
  norm_num [six,slack,cap] at loadEq
  have used : (star z.G x).Nonempty := by
    by_contra empty
    have zero : load z.G z.w x = 0 := by simp [load,not_nonempty_iff_eq_empty.mp empty]
    linarith only [paid,slack,loadEq,zero]
  let A := z.G \ star z.G x
  have inc : star z.G x ⊆ z.G := filter_subset _ _
  have few : A.card ≤ 4 := by
    unfold A
    rw [card_sdiff_of_subset inc,c]
    have := card_pos.mpr used
    omega
  have mass : 139/4 ≤ ∑ p ∈ A, z.w p := by
    have eq : (∑ p ∈ A, z.w p) + load z.G z.w x = z.H := sum_sdiff inc
    linarith only [eq,loadEq,account,z.local_le x,z.delta_nonneg]
  obtain ⟨four,quints⟩ := heavy_four47 z cap (by linarith only [budget,lower]) A
    sdiff_subset few mass
  have sub : star z.F x ⊆ z.F := filter_subset _ _
  refine z.off_four47 cap x A sdiff_subset four quints mass ?_ ?_ ?_
  · intro p hp hx
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,hx⟩)
  · rw [deg] at six
    rw [card_sdiff_of_subset sub,t,six]
  · have eq : z.D (z.F \ star z.F x) + z.D (star z.F x) = z.D z.F := sum_sdiff sub
    linarith only [eq,bd,paid,slack]

end Stars15.Wide
end

-- Peak47.lean
section
open Finset
namespace Stars15.Wide
variable (z : Wide)

theorem high_floor47 (cap : z.C = 93/4)
    (tight : ∀ x, load z.s z.w x = z.C) (maxf : ∀ x, deg z.F x ≤ 5) (x : Site) :
    39/8 ≤ load z.G z.w x := by
  have pay := z.high_load x
  rw [slack,tight,sub_self,sub_zero,cap] at pay
  have h := maxf x
  rcases (show deg z.F x ≤ 3 ∨ deg z.F x = 4 ∨ deg z.F x = 5 by omega) with a|a|a
  · have b : (deg z.F x:ℝ) ≤ 3 := by exact_mod_cast a
    linarith [z.petal_deficit x]
  · norm_num [a] at pay
    linarith [z.four_local x a]
  · norm_num [a] at pay
    linarith [z.five_local x a]

/-- At degree five the high edges need at least two extra meetings
unless the positions lost at the site already cost too much. -/
theorem no_five47 (x : Site) (h : deg z.F x = 5)
    (large : 39/8 ≤ load z.G z.w x) (small : z.D z.F ≤ 55/8)
    (cost : z.highCost z.F ≤ 15/2) : False := by
  have upper := z.local_le x
  have pay := z.pay (star z.F x) (filter_subset _ _)
  have r := (z.local_repeat x z.deficit (by linarith)).2
  rcases (show lost z.F x ≤ 3 ∨ lost z.F x = 4 ∨ 5 ≤ lost z.F x by omega) with a|a|a
  · have k := z.high_lower x 2 (by omega)
    norm_num at k
    linarith [z.high_total x]
  · have k := z.high_lower x 1 (by omega)
    norm_num [a] at k r
    linarith
  · have n : (5:ℝ) ≤ lost z.F x := by exact_mod_cast a
    linarith [z.high_nonneg (star z.F x)]

theorem two_lost47 (cap : z.C = 93/4) (tight : ∀ x, load z.s z.w x = z.C)
    (cost : z.highCost z.F ≤ 15/2) (small : z.D z.F ≤ 55/8)
    (x : Site) (h : deg z.F x = 4) : 2 ≤ lost z.F x := by
  have high := z.high_load x
  rw [slack,tight,sub_self,sub_zero,cap,h] at high
  norm_num at high
  have total := z.high_total x
  have pay := z.pay (star z.F x) (filter_subset _ _)
  by_contra! lt
  rcases (show lost z.F x = 0 ∨ lost z.F x = 1 by omega) with eq|eq
  · have k := z.high_lower x 2 (by omega)
    norm_num at k
    linarith [z.four_local x h]
  · have k := z.high_lower x 1 (by omega)
    have r := z.repeat_at_least x (by linarith [z.local_le x]) 1 (by omega)
    norm_num at k r
    linarith

theorem low_mass47 (cap : z.C = 93/4)
    (tight : ∀ x, load z.s z.w x = z.C) (maxf : ∀ x, deg z.F x ≤ 5)
    (cost : z.highCost z.F ≤ 4*z.D z.F-20) (sm : z.D z.F ≤ 55/8) :
    (∀ x, deg z.F x ≤ 4) ∧ ∀ x, deg z.F x = 4 → 2 ≤ lost z.F x := by
  refine ⟨?_,z.two_lost47 cap tight (by linarith) sm⟩
  intro x
  by_contra! more
  exact z.no_five47 x (by have h := maxf x; omega) (z.high_floor47 cap tight maxf x)
    sm (by linarith)

end Stars15.Wide
end

-- LossPair47.lean
section
open Finset
namespace Stars15.Wide.Loss

-- Incidence identities including repeated intersections.
/-- An ordered pair contributes once at each common site in the chosen set. -/
private theorem pair_stars (A : Family) (u : Edge) (w : Edge → Edge → ℕ) :
    (∑ x ∈ u, ∑ p ∈ star A x, ∑ q ∈ star A x, w p q) =
      ∑ p ∈ A, ∑ q ∈ A, (u ∩ (p ∩ q)).card * w p q := by
  calc
    _ = ∑ x ∈ u, ∑ p ∈ A, ∑ q ∈ A, if x ∈ p ∩ q then w p q else 0 := by
      apply sum_congr rfl
      intro x _
      rw [star, sum_filter]
      apply sum_congr rfl
      intro p _
      by_cases h : x ∈ p
      · simp [h, sum_filter]
      · simp [h]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      rw [← sum_filter, show u.filter (fun x => x ∈ p ∩ q) = u ∩ (p ∩ q) by ext x; simp]
      simp

private theorem pair_count (B : Family) :
    2 * (B.card - 1) ≤ ∑ p ∈ B, ∑ q ∈ B, if p = q then 0 else 1 := by
  have row (p : Edge) (hp : p ∈ B) :
      (∑ q ∈ B, if p = q then 0 else 1) = B.card - 1 := by
    rw [← sum_erase_add B (fun q => if p = q then 0 else 1) hp]
    simp only [ite_true, add_zero]
    calc
      _ = ∑ _q ∈ B.erase p, 1 := sum_congr rfl fun q hq => ite_eq_right (mem_erase.mp hq).1.symm
      _ = _ := by simp [card_erase_of_mem hp]
  rw [sum_congr rfl row, sum_const, nsmul_eq_mul]
  by_cases h : 2 ≤ B.card
  · exact Nat.mul_le_mul_right _ h
  · rw [show B.card - 1 = 0 by omega, mul_zero, mul_zero]

/-- Repeated off-center slots are bounded by the ordered extra contacts in a star. -/
theorem star_lost (A : Family) (x : Site) : 2 * lost A x ≤ ordered (star A x) := by
  let w (p q : Edge) : ℕ := if p = q then 0 else 1
  rw [lost, mul_sum]
  calc
    _ ≤ ∑ y ∈ univ.erase x, ∑ p ∈ star (star A x) y, ∑ q ∈ star (star A x) y, w p q :=
      sum_le_sum fun y _ => pair_count (star (star A x) y)
    _ = _ := by
      rw [pair_stars, ordered]
      apply sum_congr rfl
      intro p hp
      apply sum_congr rfl
      intro q hq
      have hx : x ∈ p ∩ q := mem_inter.mpr ⟨(mem_filter.mp hp).2, (mem_filter.mp hq).2⟩
      have he : univ.erase x ∩ (p ∩ q) = (p ∩ q).erase x := by
        ext y
        simp
      rw [he,card_erase_of_mem hx]
      by_cases h : p = q <;> simp [w,extra,h]

theorem bound_lost (A : Family) (m : ℕ)
    (h : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → (p ∩ q).card ≤ m) :
    2 * (∑ x, lost A x) ≤ m * ordered A := by
  calc
    _ ≤ ∑ x, ordered (star A x) := by rw [mul_sum]; exact sum_le_sum fun x _ => star_lost A x
    _ = ∑ p ∈ A, ∑ q ∈ A, (p ∩ q).card * extra p q := by
      simpa only [ordered,univ_inter] using pair_stars A univ extra
    _ ≤ _ := by
      rw [ordered,mul_sum]
      apply sum_le_sum
      intro p hp
      rw [mul_sum]
      apply sum_le_sum
      intro q hq
      by_cases he : p = q
      · simp [extra,he]
      exact Nat.mul_le_mul_right _ (h p hp q hq he)



private def chargeOn (A : Family) (p q : Edge) :=
  if p ∈ A ∧ q ∈ A then extra p q else 0

private theorem charge_sum (A B : Family) (sub : B ⊆ A) :
    (∑ p ∈ A, ∑ q ∈ A, chargeOn B p q) = ordered B := by
  have eq : A.filter (fun p => p ∈ B) = B := by
    rw [filter_mem_eq_inter,inter_eq_right.mpr sub]
  have row (p : Edge) (_ : p ∈ A) :
      (∑ q ∈ A, chargeOn B p q) = if p ∈ B then ∑ q ∈ B, extra p q else 0 := by
    by_cases hp : p ∈ B <;> simp [chargeOn,hp,inter_eq_right.mpr sub]
  rw [sum_congr rfl row,← sum_filter,eq,ordered]

/-- If neither star contains both members of P, ordered weights for
P and the two stars fit the full budget after removing the overlap. -/
private theorem union_charge (A P X Y : Family) (sp : P ⊆ A) (sx : X ⊆ A) (sy : Y ⊆ A)
    (avoid : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ¬ (p ∈ X ∧ q ∈ X) ∧ ¬ (p ∈ Y ∧ q ∈ Y)) :
    ordered P + ordered X + ordered Y ≤ ordered A + ordered (X ∩ Y) := by
  rw [← charge_sum A P sp,← charge_sum A X sx,← charge_sum A Y sy,
    ← charge_sum A (X ∩ Y) (inter_subset_left.trans sx)]
  unfold ordered
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro p _
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro q _
  by_cases same : p = q
  · subst q
    simp [chargeOn,extra]
  by_cases both : p ∈ P ∧ q ∈ P
  · obtain ⟨ap,bp⟩ := avoid p both.1 q both.2 same
    rw [chargeOn,ite_eq_left both,chargeOn,ite_eq_right ap,chargeOn,ite_eq_right bp]
    omega
  rw [chargeOn,ite_eq_right both,zero_add]
  by_cases xx : p ∈ X ∧ q ∈ X
  · by_cases yy : p ∈ Y ∧ q ∈ Y
    · simp [chargeOn,xx.1,xx.2,yy.1,yy.2]
    rw [chargeOn,ite_eq_left xx,chargeOn,ite_eq_right yy]
    omega
  rw [chargeOn,ite_eq_right xx,zero_add]
  unfold chargeOn
  split <;> omega

theorem charge_bound (A : Family) (a b : Edge) (ha : a ∈ A) (hb : b ∈ A)
    (ab : a ≠ b) (tr : 3 ≤ (a ∩ b).card)
    (x y : Site) (hx : x ∉ a ∩ b) (hy : y ∉ a ∩ b) :
    4 + ordered (star A x) + ordered (star A y) ≤
      ordered A + ordered (star A x ∩ star A y) := by
  have sub : ({a,b} : Family) ⊆ A := by simp [insert_subset_iff,ha,hb]
  have cost : 4 ≤ ordered ({a,b} : Family) := by
    simp only [ordered,sum_pair ab,extra,ite_eq_right ab,ite_eq_right ab.symm,
      ite_true,inter_comm b a]
    omega
  have off (t : Site) (ht : t ∉ a ∩ b) (p : Edge) (hp : p ∈ ({a,b} : Family))
      (q : Edge) (hq : q ∈ ({a,b} : Family)) (ne : p ≠ q) :
      ¬ (p ∈ star A t ∧ q ∈ star A t) := by
    rintro ⟨u,v⟩
    have tp := (mem_filter.mp u).2
    have tq := (mem_filter.mp v).2
    simp only [mem_insert,mem_singleton] at hp hq
    rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;>
      first | exact ne rfl | exact ht (mem_inter.mpr ⟨tp,tq⟩) | exact ht (mem_inter.mpr ⟨tq,tp⟩)
  exact (Nat.add_le_add_right (Nat.add_le_add_right cost _) _).trans
    (union_charge A _ _ _ sub (filter_subset _ _) (filter_subset _ _)
      (fun p hp q hq ne => ⟨off x hx p hp q hq ne,off y hy p hp q hq ne⟩))

theorem extra_four (M : Family) (exactly : ordered M = 4)
    (pairs : ∀ p ∈ M, ∀ q ∈ M, 2 ≤ (p ∩ q).card) :
    ∃ p ∈ M, ∃ q ∈ M, p ≠ q ∧ 3 ≤ (p ∩ q).card := by
  by_contra! none
  have row (p : Edge) (hp : p ∈ M) : (∑ q ∈ M, extra p q) = M.card-1 := by
    rw [← sum_erase_add M (fun q => extra p q) hp,
      show extra p p = 0 by simp [extra],add_zero]
    calc
      _ = ∑ _q ∈ M.erase p, 1 := by
        apply sum_congr rfl
        intro q hq
        obtain ⟨ne,h⟩ := mem_erase.mp hq
        have hi := none p hp q h ne.symm
        have lo := pairs p hp q h
        rw [extra,ite_eq_right ne.symm]
        omega
      _ = _ := by simp [card_erase_of_mem hp]
  rw [ordered,sum_congr rfl row,sum_const,smul_eq_mul] at exactly
  by_cases h : M.card ≤ 2
  · have := Nat.mul_le_mul h (show M.card - 1 ≤ 1 by omega)
    omega
  have := Nat.mul_le_mul (show 3 ≤ M.card by omega) (show 2 ≤ M.card-1 by omega)
  omega

end Stars15.Wide.Loss
end
