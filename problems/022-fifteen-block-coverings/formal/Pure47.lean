import Local47
import Six47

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
