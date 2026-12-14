module

public import Stars022.LossPair47
public import Stars022.Outside47

@[expose] public section

-- Loss47.lean
section
open Finset
namespace Stars15.Wide
namespace Loss

private theorem pair_weight (z : Wide) {a b : Edge} (ha : a ∈ z.F)
    (hb : b ∈ z.F) (ne : a ≠ b) (tr : 3 ≤ (a ∩ b).card) :
    2*z.w b ≤ 3*(5-z.w a) := by
  have lb : 2 ≤ extra a b := by rw [extra,ite_eq_right ne]; omega
  have qs := z.in_s hb
  refine le_trans ?_ (z.charge a ha)
  exact (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ extra a b by exact_mod_cast lb)
    (z.hw b qs)).trans (single_le_sum (f := fun t => (extra a t : ℝ)*z.w t)
      (fun t ht => mul_nonneg (Nat.cast_nonneg _) (z.hw t ht)) qs)

private theorem pair_cost (z : Wide) {a b : Edge} (ha : a ∈ z.F)
    (hb : b ∈ z.F) (ne : a ≠ b) (tr : 3 ≤ (a ∩ b).card) :
    4 ≤ (5-z.w a)+(5-z.w b) := by
  linarith only [pair_weight z ha hb ne tr,
    pair_weight z hb ha ne.symm (by rw [inter_comm]; exact tr)]

/-- If two degree-four sites lie outside a triple, the four remaining ordered
units have to be entirely on rows common to both stars. This forces a second
triple with neither row in the original pair. -/
theorem outside_pair (z : Wide) (limit : ordered z.F ≤ 8)
    (a b : Edge) (ha : a ∈ z.F) (hb : b ∈ z.F)
    (ne : a ≠ b) (tr : 3 ≤ (a ∩ b).card)
    (x y : Site) (xy : x ≠ y) (hx : x ∉ a ∩ b) (hy : y ∉ a ∩ b)
    (lx : 2 ≤ lost z.F x) (ly : 2 ≤ lost z.F y) : 8 ≤ z.D z.F := by
  let M := star z.F x ∩ star z.F y
  have one := charge_bound z.F a b ha hb ne tr x x hx hx
  rw [inter_self] at one
  have joint := charge_bound z.F a b ha hb ne tr x y hx hy
  have inc : M ⊆ star z.F x := inter_subset_left
  have mono : ordered M ≤ ordered (star z.F x) := by
    calc
      _ ≤ ∑ p ∈ M, ∑ q ∈ star z.F x, extra p q :=
        sum_le_sum fun _ _ => sum_le_sum_of_subset inc
      _ ≤ _ := sum_le_sum_of_subset inc
  have mx := star_lost z.F x
  have my := star_lost z.F y
  change _ ≤ ordered z.F + ordered M at joint
  have exact4 : ordered M = 4 := by omega
  have both (p : Edge) (hp : p ∈ M) : p ∈ z.F ∧ x ∈ p ∧ y ∈ p := by
    obtain ⟨u,v⟩ := mem_inter.mp hp
    exact ⟨(mem_filter.mp u).1,(mem_filter.mp u).2,(mem_filter.mp v).2⟩
  have high (p : Edge) (hp : p ∈ M) (q : Edge) (hq : q ∈ M) : 2 ≤ (p ∩ q).card :=
    one_lt_card.mpr ⟨x,mem_inter.mpr ⟨(both p hp).2.1,(both q hq).2.1⟩,
      y,mem_inter.mpr ⟨(both p hp).2.2,(both q hq).2.2⟩,xy⟩
  have off (p : Edge) (hp : p ∈ M) (r : Edge) (sub : a ∩ b ⊆ r) : r ≠ p := by
    rintro rfl
    obtain ⟨rf,xr,yr⟩ := both r hp
    have cover : insert x (insert y (a ∩ b)) ⊆ r :=
      insert_subset xr (insert_subset yr sub)
    have count := card_le_card cover
    rw [card_insert_of_notMem (by simp [xy,hx]),card_insert_of_notMem hy,z.size_F rf] at count
    omega
  obtain ⟨c,hc,d,hd,cd,pair⟩ := extra_four M exact4 high
  have cf := (both c hc).1
  have df := (both d hd).1
  have all : ({a,b,c,d} : Family) ⊆ z.F := by
    simp [insert_subset_iff,ha,hb,cf,df]
  have charge : (∑ p ∈ ({a,b,c,d} : Family), (5-z.w p)) ≤ z.D z.F :=
    sum_le_sum_of_subset_of_nonneg all (fun p hp _ => z.deficit p hp)
  have na : a ∉ ({b,c,d} : Family) := by
    simp [ne,off c hc a inter_subset_left,off d hd a inter_subset_left]
  have nb : b ∉ ({c,d} : Family) := by
    simp [off c hc b inter_subset_right,off d hd b inter_subset_right]
  rw [sum_insert na,sum_insert nb,sum_pair cd] at charge
  linarith only [charge,pair_cost z ha hb ne tr,pair_cost z cf df cd pair]

theorem sites (z : Wide) (B : Edge) (lower : ∀ x ∈ B, 2 ≤ lost z.F x)
    (limit : ordered z.F ≤ 8) (pairs : 4 ≤ ordered z.F)
    (mom : 10 + ordered z.F ≤ 4 * B.card) : 8 ≤ z.D z.F := by
  by_cases hit : ∃ a ∈ z.F, ∃ b ∈ z.F, a ≠ b ∧ 3 ≤ (a ∩ b).card
  · obtain ⟨a,ha,b,hb,ne,tr⟩ := hit
    have three : (a ∩ b).card ≤ 3 := by
      by_contra! too_many
      have p : a ∩ b = a := eq_of_subset_of_card_le inter_subset_left
        (by rw [z.size_F ha]; omega)
      have q : a ∩ b = b := eq_of_subset_of_card_le inter_subset_right
        (by rw [z.size_F hb]; omega)
      exact ne (p.symm.trans q)
    have cover : B ⊆ (a ∩ b) ∪ (B \ (a ∩ b)) := by
      intro i hi
      by_cases h : i ∈ a ∩ b
      · exact mem_union.mpr (Or.inl h)
      exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hi,h⟩))
    have size := (card_le_card cover).trans (card_union_le _ _)
    have full : ordered z.F = 8 := by
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (B \ (a ∩ b)).card by omega)
      obtain ⟨xb,xn⟩ := mem_sdiff.mp hx
      have paid := charge_bound z.F a b ha hb ne tr x x xn xn
      rw [inter_self] at paid
      have l := lower x xb
      have r := star_lost z.F x
      omega
    obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (show 1 < (B \ (a ∩ b)).card by omega)
    obtain ⟨xb,xn⟩ := mem_sdiff.mp hx
    obtain ⟨yb,yn⟩ := mem_sdiff.mp hy
    exact outside_pair z limit a b ha hb ne tr x y xy xn yn (lower x xb) (lower y yb)
  push Not at hit
  have upper := bound_lost z.F 2 (fun a ha b hb ne => by have := hit a ha b hb ne; omega)
  have sub : ∑ x ∈ B, lost z.F x ≤ ∑ x, lost z.F x := sum_le_sum_of_subset (subset_univ B)
  have lo := sum_le_sum lower
  rw [sum_const,smul_eq_mul] at lo
  omega

end Loss

theorem loss47 (z : Wide) (t : z.F.card = 10) (maxf : ∀ x, deg z.F x ≤ 4)
    (many : ∀ x, deg z.F x = 4 → 2 ≤ lost z.F x) (pairs : 4 ≤ ordered z.F)
    (limit : ordered z.F ≤ 8) (small : z.D z.F ≤ 55/8) : False := by
  let B := univ.filter (fun x => deg z.F x = 4)
  have lower (x : Site) (hx : x ∈ B) : 2 ≤ lost z.F x := many x (mem_filter.mp hx).2
  have point (x : Site) (_ : x ∈ univ) :
      deg z.F x * deg z.F x ≤ 3*deg z.F x + (if deg z.F x = 4 then 4 else 0) := by
    have h := maxf x
    generalize deg z.F x = n at h ⊢
    interval_cases n <;> decide
  have moment := sum_le_sum point
  rw [ordered_eq _ z.all_fours z.four_hits,sum_add_distrib,← mul_sum,sum_deg _ z.all_fours,
    ← sum_filter,sum_const,smul_eq_mul,t] at moment
  have target : 10 + ordered z.F ≤ 4 * B.card := by unfold B; omega
  linarith only [small,Loss.sites z B lower limit pairs target]

end Stars15.Wide
end

-- Ordered47.lean
section
open Finset
namespace Stars15.Wide

/-- Removing a row erases its contacts in both directions. The count
includes all excess meetings when a pair intersects more than twice. -/
theorem ordered_erase47 (A : Family) (p : Edge) (hp : p ∈ A) :
    ordered A = 2 * (∑ q ∈ A, extra q p) + ordered (A.erase p) := by
  have rev : (∑ q ∈ A, extra p q) = ∑ q ∈ A, extra q p := by
    apply sum_congr rfl
    intro q _
    by_cases eq : p = q
    · subst p; rfl
    simp [extra,eq,Ne.symm eq,inter_comm]
  have rest : (∑ q ∈ A.erase p, ∑ r ∈ A, extra q r) =
      ordered (A.erase p) + ∑ q ∈ A.erase p, extra q p := by
    rw [ordered,← sum_add_distrib]
    exact sum_congr rfl fun q _ => (sum_erase_add A (fun r => extra q r) hp).symm
  have diagonal := sum_erase_add A (fun q => extra q p) hp
  rw [show extra p p = 0 by simp [extra],add_zero] at diagonal
  change (∑ q ∈ A, ∑ r ∈ A, extra q r) = _
  rw [← sum_erase_add A (fun q => ∑ r ∈ A, extra q r) hp,rest,diagonal,rev]
  omega

variable (z : Wide)

/-- A surviving contact outside every row reserves at least two ordered
meetings after that row is deleted. -/
theorem ordered_row47 (t : z.F.card = 10) (bad : ¬ Stars15.Envelope.Nine z.s)
    (p : Edge) (hp : p ∈ z.F) :
    2 * (∑ q ∈ z.F, extra q p) + 2 ≤ ordered z.F := by
  rw [ordered_erase47 z.F p hp]
  apply Nat.add_le_add_left
  by_contra! low
  apply bad
  refine ⟨z.F.erase p,(erase_subset _ _).trans (filter_subset _ _),
    by rw [card_erase_of_mem hp,t], fun a ha => z.size_F (mem_erase.mp ha).2,?_⟩
  intro a ha b hb ne
  have pos := card_pos.mpr (z.four_hits a (mem_erase.mp ha).2 b (mem_erase.mp hb).2)
  have cost : extra a b ≤ ∑ q ∈ z.F.erase p, extra q b :=
    single_le_sum (f := fun q => extra q b) (fun _ _ => Nat.zero_le _) ha
  have eq := ordered_erase47 (z.F.erase p) b hb
  rw [extra,ite_eq_right ne] at cost
  omega

/-- Each four pays its own deficit once per incident excess meeting.
The row inequality bounds this total without a case split on the graph. -/
theorem ordered_cost47 (t : z.F.card = 10) (bad : ¬ Stars15.Envelope.Nine z.s) :
    10 * (ordered z.F : ℝ) + 2*z.highCost z.F ≤ ((ordered z.F : ℝ) + 4)*z.D z.F := by
  have point (p : Edge) (hp : p ∈ z.F) :
      10 * ((∑ q ∈ z.F, extra q p : ℕ) : ℝ) ≤
      2*(∑ q ∈ z.F, (extra q p : ℝ)*z.w p) + ((ordered z.F:ℝ)-2)*(5-z.w p) := by
    have count : 2*((∑ q ∈ z.F, extra q p : ℕ) : ℝ) + 2 ≤ (ordered z.F:ℝ) := by
      exact_mod_cast z.ordered_row47 t bad p hp
    rw [← sum_mul,← Nat.cast_sum]
    linarith only [mul_le_mul_of_nonneg_right count (z.deficit p hp)]
  have total := sum_le_sum point
  have hits : (∑ p ∈ z.F, ∑ q ∈ z.F, extra q p) = ordered z.F := sum_comm
  have paid : (∑ p ∈ z.F, ∑ q ∈ z.F, (extra q p : ℝ)*z.w p) = z.repeatCost z.F := sum_comm
  rw [← mul_sum,← Nat.cast_sum,hits,sum_add_distrib,← mul_sum,← mul_sum,paid] at total
  change 10 * (ordered z.F : ℝ) ≤
    2*z.repeatCost z.F + ((ordered z.F:ℝ)-2)*z.D z.F at total
  linarith only [total,z.pay z.F Subset.rfl]

theorem orders47 (cap : z.C = 93/4) (t : z.F.card = 10)
    (bad : ¬ Stars15.Envelope.Nine z.s) (small : z.D z.F ≤ 55/8) :
    4 ≤ ordered z.F ∧ ordered z.F ≤ 8 := by
  constructor
  · by_contra! low
    have zero (p : Edge) (hp : p ∈ z.F) : (∑ q ∈ z.F, extra q p) = 0 := by
      have := z.ordered_row47 t bad p hp
      omega
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < z.F.card by omega)
    have pos := z.ordered_row47 t bad p hp
    have eq : ordered z.F = 0 := by
      rw [ordered,sum_comm]
      exact sum_eq_zero zero
    omega
  · have floor := (z.ten_repeat47 cap t bad).1
    have paid := z.ordered_cost47 t bad
    have high := z.high_nonneg z.F
    have bound := mul_le_mul_of_nonneg_left small
      (show 0 ≤ (ordered z.F:ℝ)+4 by positivity)
    have upper : (ordered z.F:ℝ) < 9 := by linarith only [paid,high,bound]
    have h : ordered z.F < 9 := by exact_mod_cast upper
    omega

end Stars15.Wide
end

-- Missing47.lean
section
open Finset
namespace Stars15.Wide

-- Generalize the incidence count in Outside47 to any four quints among the highs.
private theorem subset_row47 (A : Family) (p : Edge) :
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
private theorem subset_triple47 (z : Wide) (A : Family) (sub : A ⊆ z.G) (h : A.card = 4)
    (quints : ∀ q ∈ A, q.card = 5) (cover : ∀ x, (star A x).Nonempty) :
    ∃ x, 3 ≤ deg A x := by
  by_contra! no
  have total : (∑ x, deg A x) = 20 := by
    rw [subset_row47]
    simp only [univ_inter]
    rw [sum_congr rfl quints]
    simp [h]
  have small (x : Site) : deg A x * deg A x + 2 ≤ 3 * deg A x := by
    have lo : 0 < deg A x := card_pos.mpr (cover x)
    have hi := no x
    interval_cases deg A x <;> decide
  have low (p) (hp : p ∈ A) : 8 ≤ ∑ x ∈ p, deg A x := by
    have atLeast (q) (hq : q ∈ A.erase p) : 1 ≤ (p ∩ q).card :=
      card_pos.mpr (z.hi p (z.high_in (sub hp)) q (z.high_in (sub (mem_of_mem_erase hq))))
    have lower := sum_le_sum atLeast
    simp only [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hp,h] at lower
    rw [subset_row47,← sum_erase_add A (fun q => (p ∩ q).card) hp,inter_self,quints p hp]
    omega
  have double : (∑ x, deg A x * deg A x) = ∑ p ∈ A, ∑ x ∈ p, deg A x := by
    calc
      _ = ∑ x : Site, ∑ p ∈ A, if x ∈ p then deg A x else 0 := by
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

/-- A row lighter than the high-load floor cannot cover a site by itself.
Thus the four remaining quints cover all sites, three share one site, and
the fourth contributes at most its own quint cap above that site's load. -/
theorem missing47 (z : Wide) (cap : z.C = 93/4) (c : z.G.card = 5)
    (low : ∀ x, 39/8 ≤ load z.G z.w x) (p : Edge) (hp : p ∈ z.G)
    (quints : ∀ q ∈ z.G.erase p, q.card = 5) :
    39/8 ≤ z.w p ∨ z.H - z.w p ≤ z.C + 153/16 - z.delta/4 := by
  by_cases big : 39/8 ≤ z.w p
  · exact Or.inl big
  right
  let A := z.G.erase p
  have sub : A ⊆ z.G := erase_subset _ _
  have card : A.card = 4 := by rw [show A = z.G.erase p by rfl,card_erase_of_mem hp,c]
  have cover (x : Site) : (star A x).Nonempty := by
    by_contra none
    have only : star z.G x ⊆ {p} := by
      intro q hq
      obtain ⟨qg,xq⟩ := mem_filter.mp hq
      apply mem_singleton.mpr
      by_contra ne
      exact none ⟨q,mem_filter.mpr ⟨mem_erase.mpr ⟨ne,qg⟩,xq⟩⟩
    have bound : load z.G z.w x ≤ ∑ q ∈ ({p} : Family), z.w q :=
      sum_le_sum_of_subset_of_nonneg only (fun q hq _ =>
        z.hw q (z.high_in (singleton_subset_iff.mpr hp hq)))
    rw [sum_singleton] at bound
    exact big ((low x).trans bound)
  obtain ⟨x,hx⟩ := subset_triple47 z A sub card quints cover
  let U := star A x
  have inc : U ⊆ A := filter_subset _ _
  have high : (∑ q ∈ U, z.w q) ≤ z.C := by
    have le : U ⊆ star z.s x := by
      intro q hq
      obtain ⟨qa,xq⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨z.high_in (sub qa),xq⟩
    exact (sum_le_sum_of_subset_of_nonneg le (fun q hq _ => z.hw q (mem_filter.mp hq).1)).trans
      (z.hc x)
  have size : ((A \ U).card:ℝ) ≤ 1 := by
    have h : 3 ≤ U.card := hx
    have := card_sdiff_add_card_eq_card inc
    exact_mod_cast (show (A \ U).card ≤ 1 by omega)
  have single (q : Edge) (hq : q ∈ A \ U) : z.w q ≤ 153/16-z.delta/4 := by
    have qa := (mem_sdiff.mp hq).1
    linarith only [z.five_cap47 cap q (sub qa) (quints q qa)]
  have last := sum_le_sum single
  rw [sum_const,nsmul_eq_mul] at last
  have pos : 0 ≤ 153/16-z.delta/4 := by
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < A.card by omega)
    linarith only [z.hw q (z.high_in (sub hq)),z.five_cap47 cap q (sub hq) (quints q hq)]
  have miss := last.trans (mul_le_of_le_one_left pos size)
  have total : z.w p + ∑ q ∈ A, z.w q = z.H := add_sum_erase z.G z.w hp
  have split : (∑ q ∈ A \ U, z.w q) + (∑ q ∈ U, z.w q) = ∑ q ∈ A, z.w q :=
    sum_sdiff inc
  linarith only [split,high,miss,total]

end Stars15.Wide
end

-- Core47.lean
section
open Finset
namespace Stars15.Wide
variable (z : Wide)

/-- The classification remaining at the exact envelope endpoint. -/
structure Core47 (z : Wide) : Prop where
  cap : z.C = 93/4
  ten : z.F.card = 10
  five : z.G.card = 5
  quints : ∀ q ∈ z.G, q.card = 5
  tight : ∀ x, load z.s z.w x = z.C
  mass : z.H = 147/4 - 4*z.delta
  delta : z.delta < 3/8
  deficit : z.D z.F = 35/4 - 5*z.delta
  weight : ∀ q ∈ z.G, 63/16 - 15/4*z.delta ≤ z.w q
  price : z.highCost z.F ≤ 15 - 20*z.delta
  degree : ∀ x, deg z.F x ≤ 5
  site : ∀ x, 39/8 ≤ load z.G z.w x

theorem core47 (cap : z.C = 93/4) (bound : z.s.card ≤ 15)
    (full : z.s.card = 15 → ∀ x, load z.s z.w x = z.C)
    (bad : ¬Envelope.Nine z.s) : Core47 z := by
  obtain ⟨t,c,hq,tight,lo,_,cost⟩ := z.five_high47 cap bound full bad
  have maxf := z.ten_degree47 cap t c tight lo
  have site := z.high_floor47 cap tight maxf
  have large : 55/8 < z.D z.F := by
    by_contra! sm
    obtain ⟨u,v⟩ := z.low_mass47 cap tight maxf cost sm
    obtain ⟨r,s⟩ := z.orders47 cap t bad sm
    exact z.loss47 t u v r s sm
  have a := z.accounting
  norm_num [t] at a
  have b := z.balance
  have st := z.total_tight tight
  have dn := z.delta_nonneg
  have n0 : z.N.card = 0 := by
    by_contra nz
    have ranks := z.ranks_card
    obtain ⟨q,hg,ge,one,pr,_,_⟩ := z.mixed (by omega)
    have le : z.w q ≤ z.P := by
      rw [pr]
      have r : (6:ℝ) ≤ q.card := by exact_mod_cast ge
      exact le_mul_of_one_le_left (z.hw q (z.high_in hg)) (by linarith)
    have rest (p) (hp : p ∈ z.G.erase q) : p.card = 5 := by
      rcases z.q_or_n (mem_of_mem_erase hp) with h|h
      · exact z.q_size h
      rw [one,mem_singleton] at h
      exact ((mem_erase.mp hp).1 h).elim
    rcases z.missing47 cap c site q hg rest with h|h <;> linarith
  obtain ⟨pz,qs,_⟩ := z.all_quints n0
  refine ⟨cap,t,c,qs,tight,by linarith,by linarith,by linarith,?_,by linarith,maxf,site⟩
  intro q h
  rcases z.missing47 cap c site q h (fun p hp => qs p (mem_of_mem_erase hp)) with u|u <;>
    linarith

end Stars15.Wide
end

-- Weights47.lean
section
open Finset
namespace Stars15.Wide

noncomputable def tipCost (z : Wide) (q : Edge) : ℝ := ∑ p ∈ z.F, (extra q p:ℝ)*z.w p
def tipCount (z : Wide) (q : Edge) := ∑ p ∈ z.F, extra q p

private theorem tip_symm (z : Wide) (p q : Edge) (hp : p ∈ z.F) (hq : q ∈ z.G) :
    extra p q = extra q p := by
  have ne : p ≠ q := by
    intro e
    exact disjoint_left.mp z.disj_parts hp (e.symm ▸ hq)
  simp only [extra,ite_eq_right ne,ite_eq_right ne.symm,inter_comm q p]

/-- A repeated meeting with a quint consumes at least its weight in the
four-row budget. Here we keep the mass increment in that budget. -/
private theorem tip_unit (z : Wide) (q : Edge) (hq : q ∈ z.G) (p : Edge) (hp : p ∈ z.F)
    (contact : 0 < extra q p) : z.w p ≤ 5-(z.w q+z.delta)/3 := by
  have unit : (1:ℝ) ≤ extra p q := by rw [tip_symm z p q hp hq]; exact_mod_cast contact
  have le : z.w q ≤ ∑ r ∈ z.s, (extra p r:ℝ)*z.w r :=
    (le_mul_of_one_le_left (z.hw q (z.high_in hq)) unit).trans
      (single_le_sum (f := fun r => (extra p r:ℝ)*z.w r)
        (fun r hr => mul_nonneg (Nat.cast_nonneg _) (z.hw r hr)) (z.high_in hq))
  have paid := z.edge_charge p (z.in_s hp)
  norm_num [z.size_F hp] at paid
  linarith only [le,paid]

theorem tip47 (z : Wide) (h : Core47 z) (q : Edge) (hq : q ∈ z.G) :
    4*z.w q + (∑ r ∈ z.G, (extra q r:ℝ)*z.w r) + z.tipCost q = 153/4-z.delta ∧
    0 ≤ z.tipCost q ∧ z.tipCost q ≤ (z.tipCount q:ℝ)*(5-(z.w q+z.delta)/3) := by
  refine ⟨?_,?_,?_⟩
  · have row := z.accounted q (z.high_in hq)
    have tight : ∑ x ∈ q, z.slack x = 0 := sum_eq_zero fun x _ => sub_eq_zero.mpr (h.tight x).symm
    rw [tight,← z.combine] at row
    norm_num [h.quints q hq,h.cap] at row
    unfold tipCost
    linarith only [row]
  · exact sum_nonneg fun p hp => mul_nonneg (Nat.cast_nonneg _) (z.hw p (z.in_s hp))
  · unfold tipCost tipCount
    rw [Nat.cast_sum,sum_mul]
    apply sum_le_sum
    intro p hp
    by_cases zero : extra q p = 0
    · simp [zero]
    exact mul_le_mul_of_nonneg_left (tip_unit z q hq p hp (Nat.pos_of_ne_zero zero))
      (Nat.cast_nonneg _)

/-- Count the same contacts from the two sides, weighting each by the quint. -/
private theorem tip_switch (z : Wide) :
    (∑ q ∈ z.G, (z.tipCount q:ℝ)*z.w q) = z.highCost z.F := by
  unfold highCost tipCount
  simp only [Nat.cast_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro q hq
  rw [tip_symm z p q hp hq]

theorem extras47 (z : Wide) (h : Core47 z) :
    (∑ q ∈ z.G, z.tipCount q) ≤ 3 ∧
    (∑ q ∈ z.G, (z.tipCount q:ℝ)*z.w q) ≤ 15-20*z.delta ∧
    (∑ q ∈ z.G, z.tipCost q) ≤ 177/16 + 11/4*z.delta := by
  have price := (tip_switch z).trans_le h.price
  have count : (∑ q ∈ z.G, z.tipCount q) ≤ 3 := by
    by_contra! many
    have four : (4:ℝ) ≤ ∑ q ∈ z.G, (z.tipCount q:ℝ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast (show 4 ≤ ∑ q ∈ z.G, z.tipCount q by omega)
    have pos : 0 ≤ 63/16-15/4*z.delta := by linarith only [h.delta]
    have total := sum_le_sum (s := z.G) (fun q hq => mul_le_mul_of_nonneg_left
      (h.weight q hq) (Nat.cast_nonneg (z.tipCount q)))
    rw [← sum_mul] at total
    linarith only [total,price,mul_le_mul_of_nonneg_right four pos,z.delta_nonneg]
  refine ⟨count,price,?_⟩
  let b := 5-((63/16-15/4*z.delta)+z.delta)/3
  have point (q : Edge) (hq : q ∈ z.G) : z.tipCost q ≤ (z.tipCount q:ℝ)*b := by
    exact (z.tip47 h q hq).2.2.trans (mul_le_mul_of_nonneg_left
      (by unfold b; linarith only [h.weight q hq]) (Nat.cast_nonneg _))
  have upper := sum_le_sum point
  rw [← sum_mul] at upper
  have cast : (∑ q ∈ z.G, (z.tipCount q:ℝ)) ≤ 3 := by rw [← Nat.cast_sum]; exact_mod_cast count
  have non : 0 ≤ b := by unfold b; linarith only [z.delta_nonneg]
  refine upper.trans ((mul_le_mul_of_nonneg_right cast non).trans ?_)
  unfold b
  linarith

end Stars15.Wide
end

-- Single47.lean
section
open Finset
namespace Stars15.Wide

/-- The extra contacts of a quint count the excess above ten in the
four-degrees of its five sites. -/
theorem tip_degree47 (z : Wide) (h : Core47 z) (q : Edge) (hq : q ∈ z.G) :
    (∑ x ∈ q, deg z.F x) = z.tipCount q + 10 := by
  calc
    _ = ∑ x ∈ q, ∑ p ∈ z.F, if x ∈ p then 1 else 0 := by simp [deg,star]
    _ = ∑ p ∈ z.F, (q ∩ p).card := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul,mul_one]
    _ = ∑ p ∈ z.F, (extra q p + 1) := by
      apply sum_congr rfl
      intro p hp
      have pos := card_pos.mpr (z.hi q (z.high_in hq) p (z.in_s hp))
      have ne : q ≠ p := by rintro rfl; exact disjoint_left.mp z.disj_parts hp hq
      rw [extra,ite_eq_right ne]
      omega
    _ = _ := by rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,h.ten,tipCount]

private theorem single_lost (z : Wide) (q : Edge) (hq : q ∈ z.G) (x : Site)
    (hx : x ∈ q) (five : deg z.F x = 5) (one : z.tipCount q ≤ 1) :
    4 ≤ lost z.F x := by
  have le : (∑ p ∈ star z.F x, extra p q) ≤ z.tipCount q := by
    have rev (p : Edge) (hp : p ∈ star z.F x) : extra p q = extra q p := by
      have ne : p ≠ q := by
        intro eq
        exact disjoint_left.mp z.disj_parts (z.petals_mem.mp hp).1 (eq.symm ▸ hq)
      simp only [extra,ite_eq_right ne,ite_eq_right ne.symm,inter_comm q p]
    rw [sum_congr rfl rev]
    exact sum_le_sum_of_subset (filter_subset _ _)
  have slots := z.high_slots x q hq hx
  omega

private theorem single_load (z : Wide) (h : Core47 z) (x : Site) :
    load z.G z.w x = 93/4 - 5 * (deg z.F x:ℝ) + z.D (star z.F x) := by
  rw [z.high_load x,slack,h.tight,sub_self,sub_zero,h.cap]

theorem single47 (z : Wide) (h : Core47 z) (q : Edge) (hq : q ∈ z.G)
    (single : ∃ x, star z.G x = {q}) :
    39/8 ≤ z.w q ∧ (z.tipCount q ≤ 1 → 59/10 ≤ z.w q) := by
  obtain ⟨x,s⟩ := single
  have hx : x ∈ q := (mem_filter.mp (show q ∈ star z.G x by rw [s]; simp)).2
  have high : load z.G z.w x = z.w q := by rw [load,s,sum_singleton]
  have eq := single_load z h x
  rw [high] at eq
  refine ⟨high ▸ h.site x, ?_⟩
  intro one
  rcases (show deg z.F x ≤ 3 ∨ deg z.F x = 4 ∨ deg z.F x = 5 by
      have := h.degree x; omega) with f|f|f
  · have le : (deg z.F x:ℝ) ≤ 3 := by exact_mod_cast f
    linarith only [eq,le,z.petal_deficit x]
  · norm_num [f] at eq
    linarith only [eq,z.four_local x f]
  · norm_num [f] at eq
    have lost4 := single_lost z q hq x hx f one
    have small : z.D (star z.F x) ≤ 10 := by
      linarith only [z.local_le x,h.deficit,z.delta_nonneg]
    have pay := z.pay (star z.F x) (filter_subset _ _)
    have repeats := (z.local_repeat x z.deficit small).2
    rcases lost4.eq_or_lt with a|a
    · have fee := z.high_lower x 1 (by omega)
      norm_num [high,a.symm] at fee repeats
      linarith only [eq,pay,repeats,fee]
    · have five : (5:ℝ) ≤ lost z.F x := by exact_mod_cast (show 5 ≤ lost z.F x by omega)
      linarith only [eq,pay,repeats,five,z.high_nonneg (star z.F x)]

/-- Otherwise each singleton requires four incident fours, and the chosen
double requires three. Eleven contacts are impossible at zero extras. -/
theorem single_cut47 (z : Wide) (h : Core47 z) (q p : Edge) (ne : p ≠ q)
    (zero : z.tipCount q = 0)
    (singles : ∃ x y, x ≠ y ∧ star z.G x = {q} ∧ star z.G y = {q})
    (pair : ∃ u, star z.G u = {q,p}) :
    33/4 ≤ z.w q ∨ 53/4 ≤ z.w p + z.w q := by
  by_contra! both
  obtain ⟨x,y,xy,sx,sy⟩ := singles
  obtain ⟨u,su⟩ := pair
  have xq : q ∈ star z.G x := by rw [sx]; simp
  have yq : q ∈ star z.G y := by rw [sy]; simp
  have uq : q ∈ star z.G u := by rw [su]; simp
  have up : p ∈ star z.G u := by rw [su]; simp
  have xu : x ≠ u := by
    intro eq
    rw [← eq,sx,mem_singleton] at up
    exact ne up
  have yu : y ≠ u := by
    intro eq
    rw [← eq,sy,mem_singleton] at up
    exact ne up
  have total := z.tip_degree47 h q (mem_filter.mp xq).1
  rw [zero] at total
  have sub : ({x,y,u} : Edge) ⊆ q := by
    simp [insert_subset_iff,(mem_filter.mp xq).2,(mem_filter.mp yq).2,(mem_filter.mp uq).2]
  have count : (∑ t ∈ ({x,y,u} : Edge), deg z.F t) ≤ ∑ t ∈ q, deg z.F t :=
    sum_le_sum_of_subset sub
  rw [sum_insert (by simp [xy,xu] : x ∉ ({y,u} : Edge)),sum_pair yu,total] at count
  have four (t : Site) (s : star z.G t = {q}) : 4 ≤ deg z.F t := by
    by_contra! lt
    have le : (deg z.F t:ℝ) ≤ 3 := by exact_mod_cast (show deg z.F t ≤ 3 by omega)
    have eq := single_load z h t
    rw [load,s,sum_singleton] at eq
    linarith only [le,eq,both.1,z.petal_deficit t]
  have three : 3 ≤ deg z.F u := by
    by_contra! lt
    have le : (deg z.F u:ℝ) ≤ 2 := by exact_mod_cast (show deg z.F u ≤ 2 by omega)
    have eq := single_load z h u
    rw [load,su,sum_pair ne.symm] at eq
    linarith only [le,eq,both.2,z.petal_deficit u]
  have l := four x sx
  have r := four y sy
  omega

end Stars15.Wide
end

-- Triple47.lean
section
open Finset
namespace Stars15.Wide

variable (z : Wide)

/-- A site sees a positive high load. With four quints through it the
single remaining weight could not account for all the omitted mass. -/
theorem sites47 (h : Core47 z) : ∀ x, 1 ≤ deg z.G x ∧ deg z.G x ≤ 3 := by
  intro x
  constructor
  · by_contra! none
    have empty : star z.G x = ∅ := card_eq_zero.mp (show deg z.G x = 0 by omega)
    have pos := h.site x
    rw [load,empty,sum_empty] at pos
    norm_num at pos
  · by_contra! four
    have sub : star z.G x ⊆ z.G := filter_subset _ _
    have one : ((z.G \ star z.G x).card:ℝ) ≤ 1 := by
      have sum := card_sdiff_add_card_eq_card sub
      have five := h.five
      unfold deg at four
      exact_mod_cast (show (z.G \ star z.G x).card ≤ 1 by omega)
    have cap (q) (hq : q ∈ z.G \ star z.G x) : z.w q ≤ 39/4 := by
      have qg := (mem_sdiff.mp hq).1
      linarith only [z.quint_cap q qg (h.quints q qg),z.delta_nonneg]
    have miss := sum_le_sum cap
    rw [sum_const,nsmul_eq_mul] at miss
    have split : (∑ q ∈ z.G \ star z.G x, z.w q) + load z.G z.w x = z.H :=
      sum_sdiff sub
    have lo : 0 ≤ load z.F z.w x :=
      sum_nonneg fun p hp => z.hw p (z.in_s (mem_filter.mp hp).1)
    linarith only [miss,one,split,lo,z.parts x,z.hc x,h.cap,h.delta,h.mass]

/-- Count quint memberships on any subset of sites. -/
theorem site_sum47 (h : Core47 z) (A : Edge) :
    (∑ x ∈ A, deg z.G x) = A.card + (A.filter (fun x => deg z.G x = 2)).card +
      2*(A.filter (fun x => deg z.G x = 3)).card := by
  have point (x : Site) (_ : x ∈ A) :
      deg z.G x = 1 + (if deg z.G x = 2 then 1 else 0) + (if deg z.G x = 3 then 2 else 0) := by
    obtain ⟨lo,hi⟩ := z.sites47 h x
    interval_cases deg z.G x <;> decide
  rw [sum_congr rfl point,sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter]
  simp [mul_comm]

/-- The 25 incidences contribute 20 ordered meetings of distinct quints
before any excess. The diagonal contributes a further 25. -/
private theorem quint_moment47 (h : Core47 z) :
    (∑ x, deg z.G x * deg z.G x) = 45 + ordered z.G := by
  have row (p : Edge) (hp : p ∈ z.G) :
      (∑ x ∈ p, deg z.G x) = 9 + ∑ q ∈ z.G, extra p q := by
    have step (q : Edge) (hq : q ∈ z.G) :
        (p ∩ q).card = 1 + (if p = q then 4 else 0) + extra p q := by
      by_cases same : p = q
      · subst q; simp [extra,h.quints p hp]
      have meet := card_pos.mpr (z.hi p (z.high_in hp) q (z.high_in hq))
      rw [extra,ite_eq_right same,ite_eq_right same]
      omega
    rw [← Inverse.incidences_one,sum_congr rfl step]
    simp [sum_add_distrib,h.five,hp]
  calc
    _ = ∑ x : Site, ∑ p ∈ z.G, if x ∈ p then deg z.G x else 0 := by
      apply sum_congr rfl
      intro x _
      rw [← sum_filter,sum_const,smul_eq_mul]
      rfl
    _ = ∑ p ∈ z.G, ∑ x ∈ p, deg z.G x := by
      rw [sum_comm]
      simp only [← sum_filter,filter_mem_eq_inter,univ_inter]
    _ = _ := by rw [sum_congr rfl row,sum_add_distrib,sum_const,smul_eq_mul,h.five,ordered]

theorem count_sites47 (h : Core47 z) :
    (univ.filter (fun x => deg z.G x = 2)).card +
      2*(univ.filter (fun x => deg z.G x = 3)).card = 10 ∧
    ordered z.G = 2*(univ.filter (fun x => deg z.G x = 3)).card := by
  have total : (∑ x, deg z.G x) = 25 := by
    rw [← Inverse.incidences_one]
    simp only [univ_inter]
    rw [sum_congr rfl h.quints,sum_const,smul_eq_mul,h.five]
  have point (x : Site) (_ : x ∈ univ) :
      deg z.G x * deg z.G x + 2 = 3 * deg z.G x + (if deg z.G x = 3 then 2 else 0) := by
    obtain ⟨lo,hi⟩ := z.sites47 h x
    interval_cases deg z.G x <;> decide
  have m := sum_congr (s₂ := univ) rfl point
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter,
      sum_const,sum_const,smul_eq_mul,smul_eq_mul,z.quint_moment47 h,total] at m
  have n := z.site_sum47 h univ
  rw [total] at n
  simp only [card_univ,Fintype.card_fin] at m n
  omega

/-- Five compulsory meetings are spread over four sites. -/
theorem four_quint_hits47 (h : Core47 z) (p : Edge) (hp : p ∈ z.F) :
    (∑ x ∈ p, deg z.G x) = 5 + ∑ q ∈ z.G, extra p q := by
  have step (q : Edge) (hq : q ∈ z.G) : (p ∩ q).card = 1 + extra p q := by
    have ne : p ≠ q := by
      intro same
      subst q
      have := h.quints p hq
      have := z.size_F hp
      omega
    have meet := card_pos.mpr (z.hi p (z.in_s hp) q (z.high_in hq))
    rw [extra,ite_eq_right ne]
    omega
  rw [← Inverse.incidences_one,sum_congr rfl step,sum_add_distrib,sum_const,smul_eq_mul,h.five]

theorem triple_row47 (h : Core47 z) (p : Edge) (hp : p ∈ z.F) :
    (p.filter (fun x => deg z.G x = 3)).card ≤ ∑ q ∈ z.G, extra p q := by
  have degree := z.site_sum47 h p
  rw [z.size_F hp,z.four_quint_hits47 h p hp] at degree
  omega

theorem four_nonsingle47 (h : Core47 z) (p : Edge) (hp : p ∈ z.F) :
    ∃ x ∈ p, 2 ≤ deg z.G x := by
  by_contra! none
  have few := sum_le_sum (s := p) (fun x hx => show deg z.G x ≤ 1 by have := none x hx; omega)
  rw [z.four_quint_hits47 h p hp,sum_const,smul_eq_mul,z.size_F hp] at few
  omega

end Stars15.Wide
end
