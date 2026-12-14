module

public import Stars022.Physical15

@[expose] public section

-- Mass15.lean
section
open Finset
namespace Stars15.Model
variable (z : Model)

noncomputable def delta : ℝ := (∑ p ∈ z.s, z.w p) - 81
noncomputable def H : ℝ := ∑ p ∈ z.G, z.w p
noncomputable def P : ℝ := ∑ p ∈ z.G, ((p.card : ℝ)-5) * z.w p

theorem delta_nonneg : 0 ≤ z.delta := sub_nonneg.mpr z.hm

theorem in_s {p : Edge} (hp : p ∈ z.F) : p ∈ z.s := (mem_filter.mp hp).1
theorem high_in {p : Edge} (hp : p ∈ z.G) : p ∈ z.s := (mem_filter.mp hp).1
theorem size_F {p : Edge} (hp : p ∈ z.F) : p.card = 4 := (mem_filter.mp hp).2
theorem size_G {p : Edge} (hp : p ∈ z.G) : 5 ≤ p.card := (mem_filter.mp hp).2
theorem cost_nonneg (p : Edge) (hp : p ∈ z.G) : 0 ≤ ((p.card : ℝ)-5)*z.w p :=
  mul_nonneg (sub_nonneg.mpr (by exact_mod_cast z.size_G hp)) (z.hw p (z.high_in hp))
theorem P_nonneg : 0 ≤ z.P := sum_nonneg z.cost_nonneg
theorem d_nonneg : 0 ≤ z.D z.F := sum_nonneg z.deficit

theorem sum_over (p : Edge) :
    (∑ x ∈ p, load z.s z.w x) = ∑ q ∈ z.s, ((p ∩ q).card : ℝ) * z.w q := by
  simp only [load,star,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul]

theorem load_le (p : Edge) :
    (∑ q ∈ z.s, ((p ∩ q).card : ℝ) * z.w q) ≤ (p.card : ℝ) * 24 := by
  rw [← z.sum_over, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun x _ => z.hc x

theorem size_ge (p : Edge) (hp : p ∈ z.s) : 4 ≤ p.card := by
  have lower : (∑ q ∈ z.s, z.w q) ≤ (p.card : ℝ) * 24 := by
    refine le_trans ?_ (z.load_le p)
    apply sum_le_sum
    intro q hq
    have one : (1 : ℝ) ≤ (p ∩ q).card := by exact_mod_cast card_pos.mpr (z.hi p hp q hq)
    exact le_mul_of_one_le_left (z.hw q hq) one
  by_contra! small
  have three : (p.card : ℝ) ≤ 3 := by exact_mod_cast (show p.card ≤ 3 by omega)
  linarith [z.hm]

theorem disj_parts : Disjoint z.F z.G := by
  apply disjoint_left.mpr
  intro p hf hg
  have eq : p.card = 4 := (mem_filter.mp hf).2
  have gt : 4 < p.card := (mem_filter.mp hg).2
  omega

theorem all_parts : z.F ∪ z.G = z.s := by
  ext p
  simp only [F,G,mem_union,mem_filter]
  constructor
  · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
  · intro h
    have := z.size_ge p h
    by_cases eq : p.card = 4
    · exact Or.inl ⟨h,eq⟩
    · exact Or.inr ⟨h,by omega⟩

theorem sizes : z.F.card + z.G.card = z.s.card := by
  rw [← card_union_of_disjoint z.disj_parts,z.all_parts]

theorem combine (f : Edge → ℝ) :
    (∑ p ∈ z.F, f p) + (∑ p ∈ z.G, f p) = ∑ p ∈ z.s, f p := by
  rw [← sum_union z.disj_parts,z.all_parts]

theorem accounting : z.D z.F + 81 + z.delta = 5 * (z.F.card:ℝ) + z.H := by
  unfold D H delta
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  linarith [z.combine z.w]

theorem balance : z.S + z.P + z.H + 4*z.delta = 36 := by
  have total := z.sum_over univ
  simp only [univ_inter] at total
  rw [← z.combine] at total
  have linear : (∑ p ∈ z.F, (p.card:ℝ)*z.w p) = 4*∑ p ∈ z.F, z.w p := by
    rw [mul_sum]
    exact sum_congr rfl (fun p hp => by norm_num [z.size_F hp])
  unfold S slack P H delta
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul,card_univ,Fintype.card_fin,
    sub_mul, ← mul_sum]
  push_cast
  linarith [z.combine z.w]

theorem edge_charge (p : Edge) (hp : p ∈ z.s) :
    (∑ q ∈ z.s, (extra p q : ℝ) * z.w q) + ((p.card:ℝ)-1)*z.w p ≤
      24*(p.card:ℝ)-81-z.delta := by
  have term (q : Edge) (hq : q ∈ z.s) :
      ((p ∩ q).card : ℝ) * z.w q =
        (extra p q : ℝ) * z.w q + z.w q + (if p = q then ((p.card:ℝ)-1)*z.w p else 0) := by
    by_cases same : p = q
    · subst q
      simp [extra]
      ring
    · have pos : 1 ≤ (p ∩ q).card := card_pos.mpr (z.hi p hp q hq)
      rw [extra,ite_eq_right same,ite_eq_right same,Nat.cast_sub pos,Nat.cast_one]
      ring
  have bound := z.load_le p
  rw [sum_congr rfl term,sum_add_distrib,sum_add_distrib] at bound
  simp only [sum_ite_eq,ite_eq_left hp] at bound
  unfold delta
  linarith

theorem weight_cap (p : Edge) (hp : p ∈ z.s) :
    ((p.card:ℝ)-1)*z.w p ≤ 24*(p.card:ℝ)-81-z.delta :=
  le_trans (le_add_of_nonneg_left (sum_nonneg fun q hq =>
    mul_nonneg (Nat.cast_nonneg _) (z.hw q hq))) (z.edge_charge p hp)

theorem four_cap (p : Edge) (hp : p ∈ z.F) : 3*z.w p ≤ 15-z.delta := by
  have h := z.weight_cap p (z.in_s hp)
  norm_num [z.size_F hp] at h
  linarith

theorem quint_cap (p : Edge) (hp : p ∈ z.G) (r : p.card = 5) : 4*z.w p ≤ 39-z.delta := by
  have h := z.weight_cap p (z.high_in hp)
  norm_num [r] at h
  linarith

theorem sext_cap (p : Edge) (hp : p ∈ z.G) (r : p.card = 6) : 5*z.w p ≤ 63-z.delta := by
  have h := z.weight_cap p (z.high_in hp)
  norm_num [r] at h
  linarith

theorem d_min : z.delta * (z.F.card:ℝ) ≤ 3 * z.D z.F := by
  have h := sum_le_sum (s := z.F) (fun p hp =>
    (show z.delta ≤ 3*(5-z.w p) by linarith [z.four_cap p hp]))
  rw [sum_const,nsmul_eq_mul,← mul_sum,mul_comm] at h
  exact h

theorem total_tight (tight : ∀ i, load z.s z.w i = 24) : z.S = 0 := by
  simp [S,slack,tight]

end Stars15.Model
end

-- Boundary15.lean
section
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
end

-- Ranks15.lean
section
open Finset
namespace Stars15.Model
variable (z : Model)

def Q : Family := z.G.filter (fun q => q.card = 5)
def N : Family := z.G.filter (fun q => 5 < q.card)

theorem q_sub : z.Q ⊆ z.G := filter_subset _ _
theorem n_sub : z.N ⊆ z.G := filter_subset _ _
theorem q_size {q : Edge} (h : q ∈ z.Q) : q.card = 5 := (mem_filter.mp h).2
theorem n_size {q : Edge} (h : q ∈ z.N) : 6 ≤ q.card := (mem_filter.mp h).2

theorem q_or_n {q : Edge} (h : q ∈ z.G) : q ∈ z.Q ∨ q ∈ z.N := by
  rcases eq_or_lt_of_le (z.size_G h) with e|e
  · exact Or.inl (mem_filter.mpr ⟨h,e.symm⟩)
  · exact Or.inr (mem_filter.mpr ⟨h,e⟩)

theorem disjoint_QN : Disjoint z.Q z.N := by
  apply disjoint_left.mpr
  intro p h k
  have := z.q_size h
  have := z.n_size k
  omega

theorem ranks_union : z.Q ∪ z.N = z.G := by
  apply Subset.antisymm (union_subset z.q_sub z.n_sub)
  exact fun _ hp => mem_union.mpr (z.q_or_n hp)

theorem ranks_card : z.Q.card + z.N.card = z.G.card := by
  rw [← card_union_of_disjoint z.disjoint_QN,z.ranks_union]

theorem ranks_sum {α : Type} [AddCommMonoid α] (f : Edge → α) :
    (∑ q ∈ z.Q, f q) + (∑ q ∈ z.N, f q) = ∑ q ∈ z.G, f q := by
  rw [← sum_union z.disjoint_QN,z.ranks_union]

theorem premium : (∑ q ∈ z.N, ((q.card:ℝ)-5)*z.w q) = z.P := by
  unfold P
  rw [← z.ranks_sum]
  have zero : (∑ q ∈ z.Q, ((q.card:ℝ)-5)*z.w q) = 0 :=
    sum_eq_zero (fun q hq => by norm_num [z.q_size hq])
  rw [zero,zero_add]

theorem q_bound (A : Family) (h : A ⊆ z.Q) :
    4 * (∑ q ∈ A, z.w q) ≤ (A.card:ℝ) * (39-z.delta) := by
  have hh := sum_le_sum (s := A) (fun q hq => z.quint_cap q (z.q_sub (h hq)) (z.q_size (h hq)))
  rwa [← mul_sum,sum_const,nsmul_eq_mul] at hh

theorem upper_H :
    4*(z.H-z.P) ≤ (z.Q.card:ℝ)*(39-z.delta) := by
  have le : (∑ q ∈ z.N, z.w q) ≤ z.P := by
    rw [← z.premium]
    apply sum_le_sum
    intro q hq
    have h : (6:ℝ) ≤ q.card := by exact_mod_cast z.n_size hq
    exact le_mul_of_one_le_left (z.hw q (z.high_in (z.n_sub hq))) (by linarith)
  have h : (∑ q ∈ z.Q, z.w q) + (∑ q ∈ z.N, z.w q) = z.H := z.ranks_sum z.w
  linarith [z.q_bound _ Subset.rfl]

theorem upper_const (n : ℕ) (small : z.Q.card ≤ n) :
    4*(z.H-z.P) ≤ (n:ℝ)*39 := by
  have le : (z.Q.card:ℝ) ≤ n := by exact_mod_cast small
  linarith [z.upper_H, mul_nonneg (Nat.cast_nonneg (α := ℝ) z.Q.card) z.delta_nonneg]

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

theorem rank_upper (p : Edge) (hp : p ∈ z.G) : ((p.card:ℝ)-4)*z.w p ≤ 36-4*z.delta := by
  have low : ((p.card:ℝ)-5)*z.w p ≤ z.P := single_le_sum z.cost_nonneg hp
  have l : z.w p ≤ z.H := single_le_sum (fun q hq => z.hw q (z.high_in hq)) hp
  linarith [z.balance,z.S_nonneg]

end Stars15.Model
end

-- Union15.lean
section
open Finset
namespace Stars15.Model

variable (z : Model)

private theorem count_covered (cov : ∀ x, (star z.G x).Nonempty) (u : Edge) :
    u.card ≤ ∑ q ∈ z.G, (u ∩ q).card := by
  have one (x : Site) (_ : x ∈ u) : 1 ≤ ∑ q ∈ z.G, if x ∈ q then (1 : ℕ) else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    exact card_pos.mpr (cov x)
  have count := sum_le_sum one
  rw [sum_const, smul_eq_mul, mul_one, sum_comm] at count
  refine count.trans_eq ?_
  apply sum_congr rfl
  intro q _
  rw [← sum_filter, filter_mem_eq_inter, sum_const, smul_eq_mul, mul_one]

/-- After fixing a high edge, each remaining one contributes at most its
size minus one to coverage outside the fixed edge. -/
theorem union_size (cov : ∀ x, (star z.G x).Nonempty) :
    15 + z.G.card ≤ 1 + ∑ q ∈ z.G, q.card := by
  obtain ⟨q,hq⟩ := cov 0
  have hqG := (mem_filter.mp hq).1
  let u : Edge := univ \ q
  have size : u.card + q.card = 15 := by
    simpa [u,Site] using card_sdiff_add_card_eq_card (subset_univ q)
  have count := z.count_covered cov u
  have disj : u ∩ q = ∅ := by ext x; simp [u]
  rw [← sum_erase_add z.G (fun p => (u ∩ p).card) hqG, disj, card_empty, add_zero] at count
  have step (p : Edge) (hp : p ∈ z.G.erase q) : (u ∩ p).card + 1 ≤ p.card := by
    have hpG := (mem_erase.mp hp).2
    have hit := card_pos.mpr (z.hi p (mem_filter.mp hpG).1 q (mem_filter.mp hqG).1)
    rw [show u ∩ p = p \ q by ext x; simp [u,and_comm]]
    have eq := card_sdiff_add_card_inter p q
    omega
  have bound := sum_le_sum step
  rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, card_erase_of_mem hqG] at bound
  rw [← sum_erase_add z.G (fun p => p.card) hqG]
  omega

/-- Covering all four sites with three high edges costs at least one
extra meeting per four, charged at the minimum high weight. -/
theorem three_cost (t : z.F.card = 12) (h : z.G.card = 3)
    (cov : ∀ x, (star z.G x).Nonempty)
    (lower : ∀ q ∈ z.G, (3:ℝ)/2 ≤ z.w q) : 6 ≤ z.D z.F := by
  have charge (p : Edge) (hp : p ∈ z.F) :
      (3 : ℝ)/2 ≤ ∑ q ∈ z.G, (extra p q : ℝ) * z.w q := by
    have hp4 : p.card = 4 := (mem_filter.mp hp).2
    have hits := z.count_covered cov p
    have step (q : Edge) (hq : q ∈ z.G) : (p ∩ q).card ≤ extra p q + 1 := by
      have hq5 : 4 < q.card := (mem_filter.mp hq).2
      have hne : p ≠ q := by intro eq; subst q; omega
      rw [extra, ite_eq_right hne]
      omega
    have total := sum_le_sum step
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, h] at total
    have one : (1 : ℝ) ≤ ((∑ q ∈ z.G, extra p q) : ℕ) := by
      exact_mod_cast (show 1 ≤ ∑ q ∈ z.G, extra p q by omega)
    calc
      _ ≤ ((∑ q ∈ z.G, extra p q : ℕ) : ℝ) * (3/2) :=
        le_mul_of_one_le_left (by norm_num) one
      _ ≤ _ := by
        rw [Nat.cast_sum, sum_mul]
        exact sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (lower q hq) (Nat.cast_nonneg _)
  have total := sum_le_sum charge
  rw [sum_const, nsmul_eq_mul, t] at total
  change (12 : ℕ) * ((3 : ℝ)/2) ≤ z.highCost z.F at total
  norm_num at total
  have nonneg : 0 ≤ z.repeatCost z.F := sum_nonneg fun _ _ => sum_nonneg fun q hq =>
    mul_nonneg (Nat.cast_nonneg _) (z.hw q (mem_filter.mp hq).1)
  linarith only [total, nonneg, z.pay z.F Subset.rfl]

end Stars15.Model
end

-- High15.lean
section
open Finset
namespace Stars15.Model
variable (z : Model)

/-- No single high edge can carry more than the bound for a six-set,
since larger sets cost at least three units of excess load per unit of weight. -/
theorem high_weight (q : Edge) (hq : q ∈ z.G) : 5*z.w q ≤ 63 := by
  have r := z.size_G hq
  obtain a|b|c : q.card = 5 ∨ q.card = 6 ∨ 7 ≤ q.card := by omega
  · linarith [z.quint_cap q hq a,z.delta_nonneg]
  · linarith [z.sext_cap q hq b,z.delta_nonneg]
  have ge : (7:ℝ) ≤ q.card := by exact_mod_cast c
  have h := mul_le_mul_of_nonneg_right ge (z.hw q (z.high_in hq))
  linarith [z.rank_upper q hq,z.delta_nonneg]

theorem high_count : 5*z.H ≤ (z.G.card:ℝ)*63 := by
  have h := sum_le_sum z.high_weight
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h
  exact h

private theorem thirteen (t : z.F.card = 13) (bound : z.s.card ≤ 15)
    (full : z.s.card = 15 → ∀ x, load z.s z.w x = 24) : False := by
  have acc := z.accounting
  norm_num [t] at acc
  have b := z.balance
  have dn := z.delta_nonneg
  have dd := z.d_nonneg
  have sizes := z.sizes
  have h : z.G.card = 2 := by
    by_contra! fail
    have r : (z.G.card:ℝ) ≤ 1 := by exact_mod_cast (show z.G.card ≤ 1 by omega)
    linarith [z.high_count]
  have tight := full (by omega)
  have zero := z.total_tight tight
  have rc := z.ranks_card
  obtain n|n|n : z.Q.card = 0 ∨ z.Q.card = 1 ∨ z.Q.card = 2 := by omega
  · have cap := z.upper_const 0 (by omega)
    norm_num at cap
    exact z.no_little (by omega) (by linarith) (by linarith)
  · obtain ⟨q,hq,r,_,p,m,sum⟩ := z.mixed (by omega)
    norm_num [n] at m sum
    have c : 25/4 + z.D z.F ≤ z.w q := by linarith
    have hi : q.card ≤ 9 := by
      by_contra! bad
      have r10 : (10:ℝ) ≤ q.card := by exact_mod_cast (show 10 ≤ q.card by omega)
      have nn := mul_le_mul_of_nonneg_right r10 (z.hw q (z.high_in hq))
      linarith [z.rank_upper q hq]
    have ge : (6:ℝ) ≤ q.card := by exact_mod_cast r
    have pc : z.w q ≤ z.P := by
      rw [p]
      exact le_mul_of_one_le_left (z.hw q (z.high_in hq)) (by linarith)
    have cov := z.high_cover tight (by linarith)
    have := z.union_size cov
    omega
  · have cap := z.upper_const 2 (by omega)
    norm_num at cap
    have none := (z.all_quints (by omega)).1
    have floorD := z.d_min
    norm_num [t] at floorD
    linarith

private theorem twelve (t : z.F.card = 12) (bound : z.s.card ≤ 15)
    (full : z.s.card = 15 → ∀ x, load z.s z.w x = 24) : False := by
  have acc := z.accounting
  norm_num [t] at acc
  have b := z.balance
  have sn := z.S_nonneg
  have dn := z.delta_nonneg
  have dd := z.d_nonneg
  have sizes := z.sizes
  have rc := z.ranks_card
  have minq : 2 ≤ z.Q.card := by
    by_contra! fail
    have cap := z.upper_const 1 (by omega)
    norm_num at cap
    exact z.no_little (by omega) (by linarith) (by linarith)
  have h : z.G.card = 3 := by
    by_contra! fail
    have cap := z.upper_const 2 (by omega)
    norm_num at cap
    have none := (z.all_quints (by omega)).1
    linarith
  have tight := full (by omega)
  have zero := z.total_tight tight
  have q2 : z.Q.card = 2 := by
    by_contra! fail
    have none := (z.all_quints (by omega)).1
    have cap := z.upper_H
    have e : z.Q.card = 3 := by omega
    norm_num [e] at cap
    have floorD := z.d_min
    norm_num [t] at floorD
    linarith
  obtain ⟨q,hq,r,n,p,m,sum⟩ := z.mixed (by omega)
  norm_num [q2] at m sum
  have c : 3/2 + z.D z.F ≤ z.w q := by linarith
  have qw := z.hw q (z.high_in hq)
  have pc : z.w q ≤ z.P := by
    have ge : (6:ℝ) ≤ q.card := by exact_mod_cast r
    rw [p]
    exact le_mul_of_one_le_left qw (by linarith)
  have cov := z.high_cover tight (by linarith)
  have us := z.union_size cov
  have ge : (7:ℝ) ≤ q.card := by exact_mod_cast (show 7 ≤ q.card by omega)
  have pc2 : 2*z.w q ≤ z.P := by
    rw [p]
    exact mul_le_mul_of_nonneg_right (by linarith) qw
  have low (a : Edge) (ha : a ∈ z.G) : (3:ℝ)/2 ≤ z.w a := by
    by_cases same : a = q
    · subst a
      linarith
    linarith [z.other_quint q2 q n a ha same]
  linarith [z.three_cost t h cov low]

theorem high_cases (lo : 12 ≤ z.F.card) (bound : z.s.card ≤ 15)
    (full : z.s.card = 15 → ∀ x, load z.s z.w x = 24) : False := by
  have sz := z.sizes
  by_cases t12 : z.F.card = 12
  · exact z.twelve t12 bound full
  by_cases t13 : z.F.card = 13
  · exact z.thirteen t13 bound full
  have h := z.high_count
  have a := z.accounting
  have dm := z.d_nonneg
  have dn := z.delta_nonneg
  by_cases e : z.G.card = 0
  · have t : (z.F.card:ℝ) ≤ 15 := by exact_mod_cast (show z.F.card ≤ 15 by omega)
    norm_num [e] at h
    linarith
  have t : z.F.card = 14 := by omega
  have e1 : z.G.card = 1 := by omega
  norm_num [e1] at h
  norm_num [t] at a
  have tight := full (by omega)
  have zero := z.total_tight tight
  exact z.no_little (by omega) (by linarith) (by linarith)

end Stars15.Model
end

-- Small15.lean
section
open Finset
namespace Stars15.Model

variable (z : Model)

/-- With little deficit, a tight star has at most four petals. Four petals
force both a repeated site and at least four units of deficit. -/
private theorem small_star (tight : ∀ x, load z.s z.w x = 24)
    (small : z.D z.F ≤ 53/8) (x : Site) :
    deg z.F x ≤ 4 ∧ (deg z.F x = 4 → 1 ≤ lost z.F x ∧ 4 ≤ z.D (star z.F x)) := by
  let A := star z.F x
  let d := z.D A
  have hd : d ≤ 53/8 := (z.local_le x).trans small
  have pay : z.repeatCost A + z.highCost A ≤ 3*d := z.pay _ (filter_subset _ _)
  have costs : (10-d) * (lost z.F x : ℝ) ≤ z.repeatCost A ∧
      10 * (lost z.F x : ℝ) ≤ z.repeatCost A + 3*d :=
    z.local_repeat x z.deficit (show d ≤ 10 by linarith only [hd])
  have cap : (lost z.F x : ℝ) < 4 := by
    linarith only [costs.2, pay, hd, z.high_nonneg A]
  have cap' : lost z.F x < 4 := by exact_mod_cast cap
  have load_eq : load z.G z.w x = 24 - 5 * (deg z.F x : ℝ) + d := by
    rw [z.high_load,slack,tight,sub_self,sub_zero]
  have use_high (n : ℕ) (h : n + 10 + lost z.F x ≤ 3 * deg z.F x) :
      (10-d) * (lost z.F x : ℝ) + n * load z.G z.w x ≤ 3*d := by
    exact (add_le_add costs.1 (z.high_lower x n h)).trans pay
  have slots := z.min_lost x
  constructor
  · by_contra! more
    have five : deg z.F x = 5 := by omega
    rw [five] at load_eq
    norm_num at load_eq
    obtain l | l | l : lost z.F x = 1 ∨ lost z.F x = 2 ∨ lost z.F x = 3 := by omega
    · have h := use_high 4 (by omega)
      norm_num [l] at h
      linarith only [load_eq,h]
    · have h := use_high 3 (by omega)
      norm_num [l] at h
      linarith only [load_eq,h,hd]
    · have h := use_high 2 (by omega)
      norm_num [l] at h
      linarith only [load_eq,h,hd]
  · intro four
    rw [four] at load_eq
    norm_num at load_eq
    have pos : 1 ≤ lost z.F x := by
      by_contra! bad
      have h := use_high 2 (by omega)
      norm_num [show lost z.F x = 0 by omega] at h
      linarith only [load_eq,h,hd]
    refine ⟨pos,?_⟩
    change 4 ≤ d
    by_cases l : lost z.F x = 1
    · have h := use_high 1 (by omega)
      norm_num [l] at h
      linarith only [load_eq,h]
    · have lo : (2 : ℝ) ≤ lost z.F x := by exact_mod_cast (show 2 ≤ lost z.F x by omega)
      have lower := mul_le_mul_of_nonneg_left lo (show 0 ≤ 10-d by linarith only [hd])
      linarith only [lower,costs.1,pay,z.high_nonneg A]

private theorem total_star_deficit :
    (∑ x, z.D (star z.F x)) = 4 * z.D z.F := by
  simp only [D,star,sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro p hp
  have h : p.card = 4 := (mem_filter.mp hp).2
  rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,h]
  norm_num

/-- Eleven fours would need more degree-four sites than the deficit and
the number of repeated contacts together allow. -/
theorem small_eleven (t : z.F.card = 11) (tight : ∀ x, load z.s z.w x = 24)
    (small : z.D z.F ≤ 53/8) : False := by
  let B : Finset Site := univ.filter fun x => deg z.F x = 4
  have ha : ∀ p ∈ z.F, p.card = 4 := fun _ hp => (mem_filter.mp hp).2
  have hi : ∀ p ∈ z.F, ∀ q ∈ z.F, (p ∩ q).Nonempty :=
    fun p hp q hq => z.hi p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
  have stars := z.small_star tight small
  have atB (x : Site) (hx : x ∈ B) := (stars x).2 (mem_filter.mp hx).2
  have budget : 4 * (B.card : ℝ) ≤ 4 * z.D z.F := by
    calc
      _ = ∑ _x ∈ B, (4 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ x ∈ B, z.D (star z.F x) := sum_le_sum fun x hx => (atB x hx).2
      _ ≤ ∑ x, z.D (star z.F x) := by
        apply sum_le_sum_of_subset_of_nonneg (subset_univ B)
        intro x _ _
        exact sum_nonneg fun p hp => z.deficit p (mem_filter.mp hp).1
      _ = _ := z.total_star_deficit
  have bound : B.card < 7 := by
    exact_mod_cast (show (B.card : ℝ) < 7 by linarith only [budget,small])
  have losses : B.card ≤ ∑ x, lost z.F x := by
    calc
      _ = ∑ _x ∈ B, 1 := by simp
      _ ≤ ∑ x ∈ B, lost z.F x := sum_le_sum fun x hx => (atB x hx).1
      _ ≤ _ := sum_le_sum_of_subset (subset_univ B)
  have point (x : Site) (_ : x ∈ univ) :
      deg z.F x * deg z.F x ≤ 3 * deg z.F x + (if deg z.F x = 4 then 4 else 0) := by
    have h := (stars x).1
    generalize deg z.F x = n at h ⊢
    interval_cases n <;> decide
  have moments := sum_le_sum point
  rw [ordered_eq _ ha hi,sum_add_distrib,← mul_sum,sum_deg _ ha,
    ← sum_filter,sum_const,smul_eq_mul,t] at moments
  have contacts := sum_lost _ ha
  unfold B at bound losses
  omega

end Stars15.Model
end
