module

public import Stars022.Local47
public import Stars022.OriginalTriple47

@[expose] public section

-- Moment47.lean
section
open Finset
namespace Stars15.Wide

variable (z : Wide)

theorem all_fours : ∀ p ∈ z.F, p.card = 4 := fun _ hp => z.size_F hp
theorem four_hits : ∀ p ∈ z.F, ∀ q ∈ z.F, (p ∩ q).Nonempty :=
  fun p hp q hq => z.hi p (z.in_s hp) q (z.in_s hq)

theorem local_lost (x : Site) (h : deg z.F x = 4) :
    13 ≤ 2*z.D (star z.F x) + 5*(lost z.F x:ℝ) := by
  by_cases l : lost z.F x = 0
  · by_contra! lt
    have price := z.pay_slack x
    have total := z.high_load x
    have hg := z.high_lower x 2 (by omega)
    norm_num [h,l] at price total hg lt
    have r := z.repeat_at_least x (by linarith) 0 (by omega)
    norm_num at r
    linarith [z.lo,z.slack_nonneg x]
  · have h1 : (1:ℝ) ≤ lost z.F x := by exact_mod_cast (show 1 ≤ lost z.F x by omega)
    linarith [z.four_local x h]

/-- Small deficit forces six degree-four sites and at most two ordered
extra meetings, too few to pay for all six stars. -/
theorem eleven_floor (t : 11 ≤ z.F.card) : 53/8 ≤ z.D z.F := by
  by_contra! lt
  let B := univ.filter (fun x => deg z.F x = 4)
  have b4 (x : Site) (hx : x ∈ B) : deg z.F x = 4 := (mem_filter.mp hx).2
  have budget : 4 * (B.card:ℝ) ≤ 4*z.D z.F := by
    calc
      _ = ∑ _x ∈ B, (4 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ x ∈ B, z.D (star z.F x) := sum_le_sum fun x hx => z.four_local x (b4 x hx)
      _ ≤ ∑ x, z.D (star z.F x) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ B) fun x _ _ => z.petal_deficit x
      _ = _ := z.total_deficit
  have bound : B.card < 7 := by
    exact_mod_cast (show (B.card : ℝ) < 7 by linarith)
  have point (x : Site) (_ : x ∈ univ) :
      deg z.F x * deg z.F x ≤ 3 * deg z.F x + (if deg z.F x = 4 then 4 else 0) := by
    have h : deg z.F x ≤ 4 := by
      by_contra! more
      linarith [z.from_five x more,z.local_le x]
    generalize deg z.F x = n at h ⊢
    interval_cases n <;> decide
  have moments := sum_le_sum point
  rw [ordered_eq _ z.all_fours z.four_hits,sum_add_distrib,← mul_sum,sum_deg _ z.all_fours,
    ← sum_filter,sum_const,smul_eq_mul] at moments
  have excess : 22 + ordered z.F ≤ B.card * 4 := by
    unfold B
    nlinarith
  have both := small_lost z.F (by omega)
  have few : (∑ x, (lost z.F x:ℝ)) ≤ 2 := by
    exact_mod_cast (show (∑ x, lost z.F x) ≤ 2 by omega)
  have cost : 13 * (B.card:ℝ) ≤ 2*(4*z.D z.F) + 5*(∑ x, (lost z.F x:ℝ)) := by
    rw [← z.total_deficit, mul_sum, mul_sum, ← sum_add_distrib]
    calc
      _ = ∑ _x ∈ B, (13:ℝ) := by simp [mul_comm]
      _ ≤ ∑ x ∈ B, (2*z.D (star z.F x) + 5*(lost z.F x:ℝ)) :=
        sum_le_sum fun x hx => z.local_lost x (b4 x hx)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ B)
        fun x _ _ => add_nonneg (mul_nonneg (by norm_num) (z.petal_deficit x)) (by positivity)
  have six : B.card = 6 := by omega
  norm_num [six] at cost
  linarith

theorem count_floor : 9 ≤ z.F.card := by
  by_contra! lt
  have t : (z.F.card:ℝ) ≤ 8 := by exact_mod_cast (show z.F.card ≤ 8 by omega)
  linarith [z.accounting,z.lo,z.balance,z.delta_nonneg,z.d_nonneg,z.S_nonneg,z.P_nonneg]

theorem nine_rule (t : z.F.card = 9) : Envelope.Nine z.s := by
  have a := z.accounting
  norm_num [t] at a
  have small : z.D z.F ≤ 15/4 := by
    linarith [z.lo,z.balance,z.delta_nonneg,z.S_nonneg,z.P_nonneg]
  have low (x : Site) : deg z.F x ≤ 3 := by
    by_contra! lt
    linarith [z.from_four x lt,z.local_le x]
  have mo := sum_le_sum (s := univ) (fun x _ => Nat.mul_le_mul_right (deg z.F x) (low x))
  rw [ordered_eq _ z.all_fours z.four_hits,← mul_sum,sum_deg _ z.all_fours,t] at mo
  have zero : ordered z.F = 0 := by omega
  refine ⟨z.F,filter_subset _ _,t,z.all_fours,?_⟩
  intro p hp q hq ne
  have c := card_pos.mpr (z.four_hits p hp q hq)
  have u : extra p q ≤ ∑ r ∈ z.F, extra p r := single_le_sum (fun _ _ => Nat.zero_le _) hq
  have v : (∑ r ∈ z.F, extra p r) ≤ ordered z.F :=
    single_le_sum (f := fun a => ∑ r ∈ z.F, extra a r) (fun _ _ => Nat.zero_le _) hp
  rw [extra,ite_eq_right ne] at u
  omega

end Stars15.Wide
end

-- Ranks47.lean
section
open Finset
namespace Stars15.Wide

variable (z : Wide)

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
private theorem union_size (cov : ∀ x, (star z.G x).Nonempty) :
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
private theorem three_cost (t : z.F.card = 12) (h : z.G.card = 3)
    (cov : ∀ x, (star z.G x).Nonempty)
    (lower : ∀ q ∈ z.G, z.D z.F / 3 ≤ z.w q) (pos : 0 < z.D z.F) : False := by
  have charge (p : Edge) (hp : p ∈ z.F) :
      z.D z.F / 3 ≤ ∑ q ∈ z.G, (extra p q : ℝ) * z.w q := by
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
      _ ≤ ((∑ q ∈ z.G, extra p q : ℕ) : ℝ) * (z.D z.F / 3) :=
        le_mul_of_one_le_left (by positivity) one
      _ ≤ _ := by
        rw [Nat.cast_sum, sum_mul]
        exact sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (lower q hq) (Nat.cast_nonneg _)
  have total := sum_le_sum charge
  rw [sum_const, nsmul_eq_mul, t] at total
  change (12 : ℕ) * (z.D z.F / 3) ≤ z.highCost z.F at total
  norm_num at total
  have nonneg : 0 ≤ z.repeatCost z.F := sum_nonneg fun _ _ => sum_nonneg fun q hq =>
    mul_nonneg (Nat.cast_nonneg _) (z.hw q (mem_filter.mp hq).1)
  linarith only [total, pos, nonneg, z.pay z.F Subset.rfl]

/-- With only two quints and twelve fours the deficit is at most 3/2.
Any degree-four star is linear and needs slack at least 5/2. -/
private theorem two_quints (cap : z.C = 93/4) (t : z.F.card = 12)
    (tiny : z.D z.F ≤ 3/2) (sl : z.S ≤ 75/4) : False := by
  have point (x : Site) (_ : x ∈ univ) :
      5 * ((deg z.F x * deg z.F x : ℕ) : ℝ) ≤ 15 * (deg z.F x : ℝ) + 8*z.slack x := by
    by_cases low : deg z.F x ≤ 3
    · have le : ((deg z.F x * deg z.F x : ℕ) : ℝ) ≤ 3 * (deg z.F x : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right (deg z.F x) low
      linarith only [le,z.slack_nonneg x]
    have le := z.local_le x
    have cost := z.pay (star z.F x) (filter_subset _ _)
    have high := z.high_nonneg (star z.F x)
    have rep := (z.local_repeat x z.deficit (by linarith only [tiny,le])).1
    have zero : lost z.F x = 0 := by
      by_contra! h
      have p : (1:ℝ) ≤ lost z.F x := by exact_mod_cast (show 1 ≤ lost z.F x by omega)
      linarith only [tiny,le,cost,high,rep,mul_le_mul_of_nonneg_left p
        (show 0 ≤ 10-z.D (star z.F x) by linarith only [tiny,le])]
    have four : deg z.F x = 4 := by have := z.min_lost x; omega
    have paid := z.high_lower x 2 (by omega)
    rw [z.high_load,four] at paid
    norm_num [zero,four] at rep paid ⊢
    linarith only [cap,paid,tiny,le,cost,rep]
  have hi : ∀ p ∈ z.F, ∀ q ∈ z.F, (p ∩ q).Nonempty :=
    fun p hp q hq => z.hi p (z.in_s hp) q (z.in_s hq)
  have ha : ∀ p ∈ z.F, p.card = 4 := fun _ hp => z.size_F hp
  have count := sum_le_sum point
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← Nat.cast_sum,← Nat.cast_sum,
      ordered_eq z.F ha hi,sum_deg z.F ha,t] at count
  norm_num at count
  unfold S at sl
  linarith only [count,sl,Nat.cast_nonneg (α := ℝ) (ordered z.F)]

private theorem twelve (cap : z.C = 93/4) (t : z.F.card = 12) (bound : z.s.card ≤ 15)
    (full : z.s.card = 15 → ∀ x, load z.s z.w x = z.C)
    (small : 2*z.D z.F + z.S ≤ 43/4 → False)
    (cover : (∀ x, load z.s z.w x = z.C) → z.D z.F < 11 → ∀ x, (star z.G x).Nonempty) :
    False := by
  have acc := z.accounting
  norm_num [t] at acc
  have b := z.balance
  have dn := z.delta_nonneg
  have dd := z.d_nonneg
  have sizes := z.sizes
  have rc := z.ranks_card
  have minq : 2 ≤ z.Q.card := by
    by_contra! fail
    have lim := z.upper_const 1 (by omega)
    norm_num at lim
    exact small (by linarith)
  have h : z.G.card = 3 := by
    by_contra! fail
    have lim := z.upper_const 2 (by omega)
    norm_num at lim
    have none := (z.all_quints (by omega)).1
    exact z.two_quints cap t (by linarith) (by linarith)
  have tight := full (by omega)
  have zero := z.total_tight tight
  have big : 43/8 < z.D z.F := by by_contra! bad; exact small (by linarith)
  have q2 : z.Q.card = 2 := by
    by_contra! fail
    have none := (z.all_quints (by omega)).1
    have lim := z.upper_H
    have e : z.Q.card = 3 := by omega
    norm_num [e] at lim
    have floorD := z.d_min
    norm_num [t] at floorD
    linarith
  obtain ⟨q,hq,r,n,p,m,sum⟩ := z.mixed (by omega)
  norm_num [q2] at m sum
  have qw := z.hw q (z.high_in hq)
  have pc : z.w q ≤ z.P := by
    have ge : (6:ℝ) ≤ q.card := by exact_mod_cast r
    rw [p]
    exact le_mul_of_one_le_left qw (by linarith)
  have cov := cover tight (by linarith)
  have us := z.union_size cov
  have ge : (7:ℝ) ≤ q.card := by exact_mod_cast (show 7 ≤ q.card by omega)
  have pc2 : 2*z.w q ≤ z.P := by
    rw [p]
    exact mul_le_mul_of_nonneg_right (by linarith) qw
  have low (a : Edge) (ha : a ∈ z.G) : z.D z.F / 3 ≤ z.w a := by
    by_cases same : a = q
    · subst a
      linarith
    linarith [z.other_quint q2 q n a ha same]
  exact z.three_cost t h cov low (by linarith)

private theorem thirteen (cap : z.C = 93/4) (t : z.F.card = 13) (bound : z.s.card ≤ 15)
    (full : z.s.card = 15 → ∀ x, load z.s z.w x = z.C)
    (small : 2*z.D z.F + z.S ≤ 43/4 → False)
    (cover : (∀ x, load z.s z.w x = z.C) → z.D z.F < 11 → ∀ x, (star z.G x).Nonempty) :
    False := by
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
  have big : 43/8 < z.D z.F := by by_contra! bad; exact small (by linarith)
  have rc := z.ranks_card
  obtain n|n|n : z.Q.card = 0 ∨ z.Q.card = 1 ∨ z.Q.card = 2 := by omega
  · have lim := z.upper_const 0 (by omega)
    norm_num at lim
    linarith
  · obtain ⟨q,hq,r,_,p,m,sum⟩ := z.mixed (by omega)
    norm_num [n] at m sum
    have ge : (6:ℝ) ≤ q.card := by exact_mod_cast r
    have qw := z.hw q (z.high_in hq)
    have pc : z.w q ≤ z.P := by
      rw [p]
      exact le_mul_of_one_le_left qw (by linarith)
    have cov := cover tight (by linarith)
    have us := z.union_size cov
    have ge11 : (11:ℝ) ≤ q.card := by exact_mod_cast (show 11 ≤ q.card by omega)
    linarith [z.rank_upper q hq, mul_le_mul_of_nonneg_right ge11 qw]
  · have lim := z.upper_const 2 (by omega)
    norm_num at lim
    have none := (z.all_quints (by omega)).1
    have floorD := z.d_min
    norm_num [t] at floorD
    linarith

/-- Eliminate all ranks from twelve fours upwards at the fixed capacity.
The local small-deficit and tight-site estimates are separate hypotheses. -/
theorem high_cases47 (cap : z.C = 93/4) (lo : 12 ≤ z.F.card) (bound : z.s.card ≤ 15)
    (full : z.s.card = 15 → ∀ x, load z.s z.w x = z.C)
    (small : 2*z.D z.F + z.S ≤ 43/4 → False)
    (cover : (∀ x, load z.s z.w x = z.C) → z.D z.F < 11 → ∀ x, (star z.G x).Nonempty) :
    False := by
  have sz := z.sizes
  by_cases t12 : z.F.card = 12
  · exact z.twelve cap t12 bound full small cover
  by_cases t13 : z.F.card = 13
  · exact z.thirteen cap t13 bound full small cover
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
  exact small (by linarith)

end Stars15.Wide
end

-- Repeat47.lean
section
open Finset
namespace Stars15.Wide

/- Repeated intersections. All row estimates keep the full ambient family,
   so other repetitions, including triple intersections, cost at least zero. -/
private structure Contact47 (z : Wide) (a b : Edge) : Prop where
  left : a ∈ z.F
  right : b ∈ z.F
  ne : a ≠ b
  twice : 2 ≤ (a ∩ b).card

variable {z : Wide} {a b c d : Edge}

private theorem Contact47.rev (ab : Contact47 z a b) : Contact47 z b a :=
  ⟨ab.right,ab.left,ab.ne.symm,by rw [inter_comm]; exact ab.twice⟩

private noncomputable def row47 (z : Wide) (a : Edge) : ℝ :=
  ∑ b ∈ z.F, (extra a b : ℝ) * z.w b

private theorem take47 (z : Wide) {A : Family} (inc : A ⊆ z.F) :
    (∑ p ∈ A, row47 z p) ≤ z.repeatCost z.F ∧
    (∑ p ∈ A, (5-z.w p)) ≤ z.D z.F := by
  constructor
  · exact sum_le_sum_of_subset_of_nonneg inc fun _ _ _ =>
      sum_nonneg fun q hq => mul_nonneg (Nat.cast_nonneg _) (z.hw q (z.in_s hq))
  · exact sum_le_sum_of_subset_of_nonneg inc fun p hp _ => z.deficit p hp

private theorem Contact47.cost (ab : Contact47 z a b) :
    z.w b ≤ (extra a b : ℝ) * z.w b := by
  apply le_mul_of_one_le_left (z.hw b (z.in_s ab.right))
  have h : 1 ≤ extra a b := by
    rw [extra,ite_eq_right ab.ne]
    have := ab.twice
    omega
  exact_mod_cast h

private theorem Contact47.one (ab : Contact47 z a b) : z.w b ≤ row47 z a :=
  ab.cost.trans (single_le_sum (f := fun q => (extra a q : ℝ) * z.w q)
    (fun q hq => mul_nonneg (Nat.cast_nonneg _) (z.hw q (z.in_s hq))) ab.right)

private theorem Contact47.two (ab : Contact47 z a b) (ac : Contact47 z a c)
    (bc : b ≠ c) : z.w b + z.w c ≤ row47 z a := by
  have sub : ({b,c} : Family) ⊆ z.F := by simp [insert_subset_iff,ab.right,ac.right]
  have h : (∑ q ∈ ({b,c} : Family), (extra a q : ℝ) * z.w q) ≤ row47 z a :=
    sum_le_sum_of_subset_of_nonneg sub
      (fun q hq _ => mul_nonneg (Nat.cast_nonneg _) (z.hw q (z.in_s hq)))
  rw [sum_pair bc] at h
  exact (add_le_add ab.cost ac.cost).trans h

private theorem matching47 (ab : Contact47 z a b) (cd : Contact47 z c d)
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) :
    20 - z.D z.F ≤ z.repeatCost z.F := by
  have sub : ({a,b,c,d} : Family) ⊆ z.F := by
    simp [insert_subset_iff,ab.left,ab.right,cd.left,cd.right]
  obtain ⟨r,h⟩ := take47 z sub
  have ha : a ∉ ({b,c,d} : Family) := by simp [ab.ne,ac,ad]
  have hb : b ∉ ({c,d} : Family) := by simp [bc,bd]
  rw [sum_insert ha,sum_insert hb,sum_pair cd.ne] at r h
  linarith only [r,h,ab.one,ab.rev.one,cd.one,cd.rev.one]

private theorem triangle47 (ab : Contact47 z a b) (bc : Contact47 z b c)
    (ca : Contact47 z c a) (small : z.D z.F ≤ 10) :
    20 - z.D z.F ≤ z.repeatCost z.F := by
  have sub : ({a,b,c} : Family) ⊆ z.F := by simp [insert_subset_iff,ab.left,ab.right,bc.right]
  obtain ⟨r,h⟩ := take47 z sub
  have ha : a ∉ ({b,c} : Family) := by simp [ab.ne,ca.ne.symm]
  rw [sum_insert ha,sum_pair bc.ne] at r h
  linarith only [r,h,small,ab.two ca.rev bc.ne,bc.two ab.rev ca.ne,ca.two bc.rev ab.ne]

/-- Every deletion still leaves a contact. -/
private theorem avoid47 (z : Wide) (ten : z.F.card = 10) (bad : ¬ Stars15.Envelope.Nine z.s)
    (a : Edge) (ha : a ∈ z.F) :
    ∃ b c, Contact47 z b c ∧ b ≠ a ∧ c ≠ a := by
  by_contra none
  apply bad
  refine ⟨z.F.erase a, (erase_subset _ _).trans (filter_subset _ _),
    by rw [card_erase_of_mem ha,ten], fun p hp => z.size_F (mem_erase.mp hp).2, ?_⟩
  intro p hp q hq ne
  obtain ⟨pa,pf⟩ := mem_erase.mp hp
  obtain ⟨qa,qf⟩ := mem_erase.mp hq
  have pos := card_pos.mpr (z.hi p (z.in_s pf) q (z.in_s qf))
  by_contra notone
  exact none ⟨p,q,⟨pf,qf,ne,by omega⟩,pa,qa⟩

theorem ten_repeat47 (z : Wide) (cap : z.C = 93/4) (ten : z.F.card = 10)
    (bad : ¬ Stars15.Envelope.Nine z.s) :
    5 ≤ z.D z.F ∧ z.highCost z.F ≤ 4*z.D z.F - 20 := by
  have small : z.D z.F ≤ 10 := by
    have h := z.accounting
    rw [ten] at h
    norm_num at h
    linarith only [h,z.balance,cap,z.S_nonneg,z.P_nonneg,z.delta_nonneg]
  have bound : 20 - z.D z.F ≤ z.repeatCost z.F := by
    by_contra fail
    -- In the absence of disjoint contacts, extend any oriented contact
    -- by another one avoiding its first endpoint. Three steps close a triangle.
    have extend {a b : Edge} (ab : Contact47 z a b) :
        ∃ c, Contact47 z b c ∧ c ≠ a := by
      obtain ⟨c,d,cd,ca,da⟩ := avoid47 z ten bad a ab.left
      by_cases bc : b = c
      · subst c; exact ⟨d,cd,da⟩
      by_cases bd : b = d
      · subst d; exact ⟨c,cd.rev,ca⟩
      exact (fail (matching47 ab cd ca.symm da.symm bc bd)).elim
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < z.F.card by omega)
    obtain ⟨a,b,ab,_,_⟩ := avoid47 z ten bad x hx
    obtain ⟨c,bc,ca⟩ := extend ab
    obtain ⟨d,cd,db⟩ := extend bc
    by_cases ad : a = d
    · subst d; exact fail (triangle47 ab bc cd small)
    exact fail (matching47 ab cd ca.symm ad bc.ne db.symm)
  constructor <;> linarith only [bound,z.pay z.F Subset.rfl,z.high_nonneg z.F]

end Stars15.Wide
end

-- Remainder47.lean
section
open Finset
namespace Stars15.Wide
variable (z : Wide)

/-- Keep the difference in the second local repeat inequality at each position. -/
noncomputable def remSix (x y : Site) : ℝ :=
    (freq z.F x y : ℝ) * load (star z.F x) z.w y - load (star z.F x) z.w y +
      load (star z.F x) (fun p => 5-z.w p) y - 10*((freq z.F x y - 1 : ℕ) : ℝ)

theorem remSix_nn (x : Site) (small : z.D (star z.F x) ≤ 10) (y : Site) :
    0 ≤ z.remSix x y := by
  let A := star z.F x
  let m := freq z.F x y
  let b := load A (fun p => 5-z.w p) y
  let L := load A z.w y
  have non : 0 ≤ b := sum_nonneg fun p hp =>
    z.deficit p (z.petals_mem.mp (mem_filter.mp hp).1).1
  have le : b ≤ z.D A := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun p hp _ => z.deficit p (z.petals_mem.mp hp).1)
  have eq : b = 5 * (m : ℝ) - L := by
    unfold b L load
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  change z.D A ≤ 10 at small
  change 0 ≤ (m : ℝ)*L - L + b - 10*((m-1 : ℕ) : ℝ)
  by_cases h : m ≤ 2
  · obtain h | h | h : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    all_goals norm_num [h] at eq ⊢; linarith
  have hn : (3 : ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have good : 0 ≤ 5*((m : ℝ)-1) - b := by linarith
  nlinarith only [eq,congrArg (fun a => (m : ℝ)*a) eq,
    mul_nonneg (by linarith : 0 ≤ (m : ℝ)-2) good]

theorem remSix_total (x : Site) :
    (∑ y ∈ univ.erase x, z.remSix x y) = z.repeatCost (star z.F x) +
      3*z.D (star z.F x) - 10*(lost z.F x : ℝ) := by
  simp only [remSix,lost,D,sum_sub_distrib,sum_add_distrib,← mul_sum,
    z.petals_sum,z.weighted_slots,← Nat.cast_sum]
  ring

/-- At a singleton the remainder pays the entire deficit of the sole row. -/
theorem remSix_one (x y : Site) (single : freq z.F x y = 1)
    (p : Edge) (hp : p ∈ star z.F x) (yp : y ∈ p) :
    5-z.w p ≤ z.remSix x y := by
  norm_num [remSix,single]
  rw [← sub_le_iff_le_add]
  exact single_le_sum (f := fun q => 5-z.w q)
    (fun q hq => z.deficit q (z.petals_mem.mp (mem_filter.mp hq).1).1)
    (mem_filter.mpr ⟨hp,yp⟩ : p ∈ star (star z.F x) y)

theorem subset_slots (x : Site) (A : Family) (sub : A ⊆ star z.F x) :
    (∑ y ∈ univ.erase x, deg A y) = 3*A.card := by
  have self : star A x = A :=
    filter_true_of_mem (fun p hp => (z.petals_mem.mp (sub hp)).2)
  have eq := sum_deg A (fun p hp => z.size_F (z.petals_mem.mp (sub hp)).1)
  rw [← sum_erase_add _ _ (mem_univ x),show deg A x = A.card by rw [deg,self]] at eq
  omega

theorem five_collision (x : Site) (A : Family) (sub : A ⊆ star z.F x)
    (size : A.card = 5) : ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ 1 ≤ extra p q := by
  have hit : ∃ y ∈ univ.erase x, 1 < deg A y := by
    by_contra! low
    have b := sum_le_sum low
    rw [z.subset_slots x A sub,size] at b
    norm_num [Site] at b
  obtain ⟨y,hy,many⟩ := hit
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp many
  obtain ⟨pa,yp⟩ := mem_filter.mp hp
  obtain ⟨qa,yq⟩ := mem_filter.mp hq
  have pair : 1 < (p ∩ q).card := one_lt_card.mpr
    ⟨y,mem_inter.mpr ⟨yp,yq⟩,x,mem_inter.mpr
       ⟨(z.petals_mem.mp (sub pa)).2,(z.petals_mem.mp (sub qa)).2⟩,(mem_erase.mp hy).1⟩
  refine ⟨p,pa,q,qa,ne,?_⟩
  rw [extra,ite_eq_right ne]
  omega

/-- A row with deficit over one half uses only repeated slots. -/
theorem few_large (x : Site) (lost4 : lost z.F x ≤ 4)
    (tiny : ∀ y ∈ univ.erase x, z.remSix x y ≤ 1/2) :
    ((star z.F x).filter (fun p => 1/2 < 5-z.w p)).card ≤ 2 := by
  let A := (star z.F x).filter (fun p => 1/2 < 5-z.w p)
  have sub : A ⊆ star z.F x := filter_subset _ _
  have point (y : Site) (hy : y ∈ univ.erase x) :
      deg A y ≤ 2 * (freq z.F x y - 1) := by
    have le : deg A y ≤ freq z.F x y := card_le_card (filter_subset_filter _ sub)
    by_cases one : freq z.F x y = 1
    · by_contra! fail
      obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (star A y).card from
        (show 0 < deg A y by omega))
      obtain ⟨ha,yp⟩ := mem_filter.mp hp
      exact (mem_filter.mp ha).2.not_ge ((z.remSix_one x y one p (sub ha) yp).trans (tiny y hy))
    omega
  have tot := sum_le_sum point
  rw [z.subset_slots x A sub,← mul_sum] at tot
  change 3*A.card ≤ 2 * lost z.F x at tot
  change A.card ≤ 2
  omega

end Stars15.Wide
end

-- Six47.lean
section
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
end

-- Outside47.lean
section
open Finset
namespace Stars15.Wide

/-- A high-free site would need seven fours. If it had six and all
loads were tight, its local deficit would be exactly 27/4. -/
private theorem cover_aux47 (z : Wide) (cap : z.C = 93/4)
    (ss : z.S ≤ 11) (small : z.D z.F < 11) (bound : z.D z.F ≤ 10 ∨ z.S = 0) :
    ∀ x, (star z.G x).Nonempty := by
  intro x
  by_contra no
  have out : star z.G x = ∅ := not_nonempty_iff_eq_empty.mp no
  have five := z.outside_five ss x out
  have loc := z.local_le x
  have site := z.high_load x
  rw [load,out,sum_empty,cap] at site
  rcases (show deg z.F x = 5 ∨ deg z.F x = 6 ∨ 7 ≤ deg z.F x by omega) with f|f|f
  · have pay := z.pay_slack x
    have nn : 0 ≤ z.repeatCost (star z.F x) :=
      sum_nonneg fun _ _ => sum_nonneg fun p hp =>
        mul_nonneg (Nat.cast_nonneg _) (z.hw p (z.in_s (z.petals_mem.mp hp).1))
    norm_num [f] at pay site
    linarith [z.five_local x f,z.high_nonneg (star z.F x)]
  · apply z.no_six_out cap x out f
    rcases bound with weak|zero
    · exact loc.trans weak
    norm_num [f] at site
    linarith [z.slack_le x]
  · have high := z.load_floor x 7 f
    norm_num [cap] at high
    linarith

theorem cover_small47 (z : Wide) (cap : z.C = 93/4) (ss : z.S ≤ 11)
    (small : z.D z.F ≤ 10) : ∀ x, (star z.G x).Nonempty :=
  cover_aux47 z cap ss (by linarith) (Or.inl small)

theorem cover_tight47 (z : Wide) (cap : z.C = 93/4) (tight : ∀ x, load z.s z.w x = z.C)
    (small : z.D z.F < 11) : ∀ x, (star z.G x).Nonempty :=
  cover_aux47 z cap (by rw [z.total_tight tight]; norm_num) small (Or.inr (z.total_tight tight))

-- Count repeated incidences between four-element and five-element types.
private theorem quint_row (A : Family) (p : Edge) :
    (∑ x ∈ p, deg A x) = ∑ q ∈ A, (p ∩ q).card := by
  calc
    _ = ∑ x ∈ p, ∑ q ∈ A, if x ∈ q then 1 else 0 := by simp [deg,star]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      simp only [← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,mul_one]

/-- Four intersecting quints covering fifteen sites must share a site
among at least three of them: their degree squares sum to at least 32,
but degrees one and two alone would give 30. -/
private theorem quint_triple (z : Wide) (h : z.G.card = 4)
    (quints : ∀ q ∈ z.G, q.card = 5) (cover : ∀ x, (star z.G x).Nonempty) :
    ∃ x, 3 ≤ deg z.G x := by
  by_contra! no
  have total : (∑ x, deg z.G x) = 20 := by
    rw [quint_row]
    simp only [univ_inter]
    rw [sum_congr rfl quints]
    simp [h]
  have small (x : Site) : deg z.G x * deg z.G x + 2 ≤ 3 * deg z.G x := by
    have lo : 0 < deg z.G x := card_pos.mpr (cover x)
    have hi := no x
    interval_cases deg z.G x <;> decide
  have low (p) (hp : p ∈ z.G) : 8 ≤ ∑ x ∈ p, deg z.G x := by
    have atLeast (q) (hq : q ∈ z.G.erase p) : 1 ≤ (p ∩ q).card :=
      card_pos.mpr (z.hi p (z.high_in hp) q (z.high_in (mem_of_mem_erase hq)))
    have lower := sum_le_sum atLeast
    simp only [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hp,h] at lower
    rw [quint_row,← sum_erase_add z.G (fun q => (p ∩ q).card) hp,inter_self,quints p hp]
    omega
  have double : (∑ x, deg z.G x * deg z.G x) = ∑ p ∈ z.G, ∑ x ∈ p, deg z.G x := by
    calc
      _ = ∑ x : Site, ∑ p ∈ z.G, if x ∈ p then deg z.G x else 0 := by
        apply sum_congr rfl
        intro x _
        rw [← sum_filter,sum_const,smul_eq_mul]
        rfl
      _ = _ := by
        rw [sum_comm]
        simp only [← sum_filter,filter_mem_eq_inter,univ_inter]
  have lb := sum_le_sum low
  have ub := sum_le_sum (s := (univ : Edge)) (fun x _ => small x)
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
    h,total,double] at lb ub
  omega


theorem quint_out47 (z : Wide) (card : z.G.card = 4)
    (quints : ∀ q ∈ z.G, q.card = 5)
    (big : ∀ q ∈ z.G, z.C < z.H - z.w q) : ∃ x, star z.G x = ∅ := by
  by_contra! no
  obtain ⟨x,hx⟩ := quint_triple z card quints no
  let A := star z.G x
  have sub : A ⊆ z.G := filter_subset _ _
  have limit : (z.G \ A).card ≤ 1 := by
    have h : 3 ≤ A.card := hx
    have := card_sdiff_add_card_eq_card sub
    omega
  have high : load z.G z.w x ≤ z.C := by
    have nn : 0 ≤ load z.F z.w x := sum_nonneg
      (fun q hq => z.hw q (z.in_s (mem_filter.mp hq).1))
    linarith [z.parts x,z.hc x]
  have split : (∑ p ∈ z.G \ A, z.w p) + load z.G z.w x = z.H := sum_sdiff sub
  by_cases all : z.G \ A = ∅
  · obtain ⟨q,hq⟩ := card_pos.mp (show 0 < z.G.card by omega)
    rw [all,sum_empty] at split
    linarith [big q hq,z.hw q (z.high_in hq)]
  have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr all)
  obtain ⟨q,eq⟩ := card_eq_one.mp (show (z.G \ A).card = 1 by omega)
  have hq : q ∈ z.G \ A := by rw [eq]; exact mem_singleton_self q
  rw [eq,sum_singleton] at split
  linarith [big q (mem_sdiff.mp hq).1]

end Stars15.Wide
end
