module

public import Stars022.Outside47
public import Stars022.Triple47

@[expose] public section

-- Multiple47.lean
section
open Finset
namespace Stars15.Wide

variable (z : Wide)

/-- Every four either contains a double site or pays an extra contact.
Counting its weight once gives a lower bound on the load at doubles. -/
private theorem double_load (h : Core47 z) :
    (∑ p ∈ z.F, z.w p) ≤
      (∑ x ∈ univ.filter (fun x => deg z.G x = 2), load z.F z.w x) +
      ∑ q ∈ z.G, z.tipCost q := by
  let D : Edge := univ.filter (fun x => deg z.G x = 2)
  have step (p : Edge) (hp : p ∈ z.F) :
      1 ≤ (D ∩ p).card + ∑ q ∈ z.G, extra q p := by
    obtain ⟨x,xp,two⟩ := z.four_nonsingle47 h p hp
    have hi := (z.sites47 h x).2
    rcases (show deg z.G x = 2 ∨ deg z.G x = 3 by omega) with d|d
    · have mem : x ∈ D := mem_filter.mpr ⟨mem_univ _,d⟩
      have := card_pos.mpr (show (D ∩ p).Nonempty from ⟨x,mem_inter.mpr ⟨mem,xp⟩⟩)
      omega
    · have hit := card_pos.mpr (show (p.filter (fun y => deg z.G y = 3)).Nonempty from
        ⟨x,mem_filter.mpr ⟨xp,d⟩⟩)
      have sym : (∑ q ∈ z.G, extra q p) = ∑ q ∈ z.G, extra p q := by
        apply sum_congr rfl
        intro q hq
        have ne : p ≠ q := by
          rintro rfl
          exact disjoint_left.mp z.disj_parts hp hq
        simp [extra,ne,ne.symm,inter_comm]
      have := z.triple_row47 h p hp
      omega
  have pay (p : Edge) (hp : p ∈ z.F) :
      z.w p ≤ ((D ∩ p).card:ℝ)*z.w p + ∑ q ∈ z.G, (extra q p:ℝ)*z.w p := by
    rw [← sum_mul,← Nat.cast_sum,← add_mul]
    exact le_mul_of_one_le_left (z.hw p (z.in_s hp)) (by exact_mod_cast step p hp)
  have total := sum_le_sum pay
  rw [sum_add_distrib,Inverse.load_sum,sum_comm (s := z.F) (t := z.G)] at total
  exact total

/-- At most two double sites cannot account for the required load if both
carry a large quint load. The other double need not use the same pair. -/
private theorem light_double (h : Core47 z)
    (many : 4 ≤ (univ.filter (fun x => deg z.G x = 3)).card) :
    ∃ x, deg z.G x = 2 ∧ load z.G z.w x ≤ 33/4-z.delta := by
  let D : Edge := univ.filter (fun x => deg z.G x = 2)
  have few : (D.card:ℝ) ≤ 2 := by
    have := (z.count_sites47 h).1
    exact_mod_cast (show D.card ≤ 2 by unfold D; omega)
  by_contra! high
  have point (x) (hx : x ∈ D) : load z.F z.w x ≤ 15 + z.delta := by
    linarith only [high x (mem_filter.mp hx).2,z.parts x,z.hc x,h.cap]
  have bound := sum_le_sum point
  rw [sum_const,nsmul_eq_mul] at bound
  have n := mul_le_mul_of_nonneg_right few (show 0 ≤ 15+z.delta by linarith [z.delta_nonneg])
  have four : (∑ p ∈ z.F, z.w p) = 165/4 + 5*z.delta := by
    have mass := z.combine z.w
    change (∑ p ∈ z.F, z.w p) + z.H = _ at mass
    have inc : (∑ p ∈ z.s, z.w p) = 4*z.C-15+z.delta := by unfold delta; ring
    linarith only [mass,h.mass,inc,h.cap]
  have d := z.double_load h
  unfold D at n bound
  linarith only [bound,n,four,d,(z.extras47 h).2.2,z.delta_nonneg]

/-- Count all meetings between the two subfamilies by site. -/
private theorem cross_count (A B : Family) :
    (∑ b ∈ B, ∑ a ∈ A, (b ∩ a).card) = ∑ y : Site, deg B y * deg A y := by
  simp_rw [Inverse.incidences_one]
  calc
    _ = ∑ b ∈ B, ∑ y : Site, if y ∈ b then deg A y else 0 := by
      simp only [← sum_filter,filter_mem_eq_inter,univ_inter]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      rw [← sum_filter,sum_const,smul_eq_mul]
      rfl

/-- If the three complementary quints have mass above one capacity, then
every triple site meets both groups. Each such site gives two cross pairs. -/
private theorem at_least_two_extras (h : Core47 z)
    (many : 4 ≤ (univ.filter (fun x => deg z.G x = 3)).card)
    (A : Family) (sub : A ⊆ z.G) (a2 : A.card = 2)
    (heavy : z.C < ∑ b ∈ z.G \ A, z.w b) :
    2 ≤ ∑ b ∈ z.G \ A, ∑ a ∈ A, extra b a := by
  let B := z.G \ A
  have b3 : B.card = 3 := by
    rw [show B = z.G \ A by rfl,card_sdiff_of_subset sub,h.five,a2]
  have bsub : B ⊆ z.G := sdiff_subset
  have bs (y : Site) : deg B y ≤ 2 := by
    by_contra! big
    have full : star B y = B := eq_of_subset_of_card_le (filter_subset _ _)
      (show B.card ≤ deg B y by omega)
    have inside : B ⊆ star z.s y := by
      intro b hb
      have mem : b ∈ star B y := full.symm ▸ hb
      exact mem_filter.mpr ⟨z.high_in (bsub hb),(mem_filter.mp mem).2⟩
    have pay : (∑ b ∈ B, z.w b) ≤ load z.s z.w y :=
      sum_le_sum_of_subset_of_nonneg inside (fun b hb _ => z.hw b (mem_filter.mp hb).1)
    exact (not_lt_of_ge (pay.trans (z.hc y))) heavy
  have site (y : Site) (hy : y ∈ univ.filter (fun x => deg z.G x = 3)) :
      2 ≤ deg B y * deg A y := by
    have da : deg A y ≤ 2 := (card_le_card (filter_subset _ _)).trans a2.le
    have db := bs y
    have de : deg B y + deg A y = 3 := by
      have eq : star B y ∪ star A y = star z.G y := by
        rw [star,star,star,← filter_union,sdiff_union_of_subset sub]
      have dj : Disjoint (star B y) (star A y) := by
        apply disjoint_left.mpr
        intro q hb ha
        exact (mem_sdiff.mp (mem_filter.mp hb).1).2 (mem_filter.mp ha).1
      rw [deg,deg,← card_union_of_disjoint dj,eq]
      exact (mem_filter.mp hy).2
    have la : 1 ≤ deg A y := by omega
    have lb : 1 ≤ deg B y := by omega
    interval_cases deg A y <;> interval_cases deg B y <;> omega
  have lb := (sum_le_sum site).trans (sum_le_sum_of_subset (subset_univ _))
  rw [sum_const,smul_eq_mul,← cross_count A B] at lb
  have row (b : Edge) (hb : b ∈ B) :
      (∑ a ∈ A, (b ∩ a).card) ≤ 2 + ∑ a ∈ A, extra b a := by
    have meet (a) (ha : a ∈ A) : (b ∩ a).card ≤ 1 + extra b a := by
      have ne : b ≠ a := fun e => (mem_sdiff.mp hb).2 (e.symm ▸ ha)
      rw [extra,ite_eq_right ne]
      omega
    have r := sum_le_sum meet
    rwa [sum_add_distrib,sum_const,smul_eq_mul,a2,mul_one] at r
  have total := sum_le_sum row
  rw [sum_add_distrib,sum_const,smul_eq_mul,b3] at total
  change 2 ≤ ∑ b ∈ B, ∑ a ∈ A, extra b a
  omega

/-- Four triple sites would force two extra cross meetings, too expensive
for the three quints away from a light double. -/
theorem few_triples47 (h : Core47 z) :
    (univ.filter (fun x => deg z.G x = 3)).card ≤ 3 := by
  by_contra! many
  obtain ⟨x,dx,low⟩ := z.light_double h many
  let A := star z.G x
  let B := z.G \ A
  have sub : A ⊆ z.G := filter_subset _ _
  have a2 : A.card = 2 := dx
  have b3 : B.card = 3 := by
    rw [show B = z.G \ A by rfl,card_sdiff_of_subset sub,h.five,a2]
  have split : (∑ b ∈ B, z.w b) + load z.G z.w x = z.H := sum_sdiff sub
  have heavy : z.C < ∑ b ∈ B, z.w b := by
    linarith only [h.mass,h.delta,h.cap,low,split]
  have required : 2 ≤ ∑ b ∈ B, ∑ a ∈ A, extra b a := z.at_least_two_extras h many A sub a2 heavy
  let q : ℝ := 63/16 - 15/4*z.delta
  have step (b) (hb : b ∈ B) :
      4*z.w b + ((∑ a ∈ A, extra b a : ℕ):ℝ)*q ≤ 153/4-z.delta := by
    have bg := (mem_sdiff.mp hb).1
    have cross : ((∑ a ∈ A, extra b a : ℕ):ℝ)*q ≤ ∑ a ∈ z.G, (extra b a:ℝ)*z.w a := by
      rw [Nat.cast_sum,sum_mul]
      refine (sum_le_sum (s := A) (fun a ha => mul_le_mul_of_nonneg_left
        (h.weight a (sub ha)) (Nat.cast_nonneg (α := ℝ) (extra b a)))).trans ?_
      exact sum_le_sum_of_subset_of_nonneg sub (fun a ha _ =>
        mul_nonneg (Nat.cast_nonneg _) (z.hw a (z.high_in ha)))
    obtain ⟨row,nn,_⟩ := z.tip47 h b bg
    linarith only [row,nn,cross]
  have charge := sum_le_sum step
  rw [sum_add_distrib,← mul_sum,← sum_mul,← Nat.cast_sum,sum_const,nsmul_eq_mul,b3] at charge
  norm_num only at charge
  have need : (2:ℝ) ≤ ((∑ b ∈ B, ∑ a ∈ A, extra b a : ℕ):ℝ) := by exact_mod_cast required
  have nn : 0 ≤ q := by unfold q; linarith only [h.delta]
  have payment := mul_le_mul_of_nonneg_right need nn
  unfold q at charge payment
  linarith only [charge,payment,split,low,h.mass,h.delta]

end Stars15.Wide
end

-- More47.lean
section
open Finset
namespace Stars15.Wide
variable (z : Wide)

theorem quint_total47 (h : Core47 z) :
    z.repeatCost z.G + (∑ q ∈ z.G, z.tipCost q) = 177/4 + 11*z.delta := by
  have s := sum_congr (s₁ := z.G) rfl (fun q hq => (z.tip47 h q hq).1)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,h.five] at s
  change 4 * z.H + z.repeatCost z.G + ∑ q ∈ z.G, z.tipCost q =
    ((5:ℕ):ℝ)*(153/4-z.delta) at s
  norm_num at s
  linarith [h.mass]

theorem repeat_pair47 (h : Core47 z) (p q : Edge) (hp : p ∈ z.G) (hq : q ∈ z.G)
    (pos : 1 ≤ extra p q) : z.w p + z.w q ≤ 153/10 := by
  have unit (u v : Edge) (hu : u ∈ z.G) (hv : v ∈ z.G)
      (ok : 1 ≤ extra u v) : 4*z.w u + z.w v ≤ 153/4 := by
    have le : z.w v ≤ ∑ r ∈ z.G, (extra u r:ℝ)*z.w r :=
      (le_mul_of_one_le_left (z.hw v (z.high_in hv)) (Nat.one_le_cast.mpr ok)).trans
        (single_le_sum (f := fun r => (extra u r:ℝ)*z.w r)
          (fun r hr => mul_nonneg (Nat.cast_nonneg _) (z.hw r (z.high_in hr))) hv)
    have row := z.tip47 h u hu
    linarith [row.1,row.2.1,z.delta_nonneg]
  have symm : extra q p = extra p q := by simp only [extra,inter_comm q p,eq_comm (a:=q)]
  linarith [unit p q hp hq pos,unit q p hq hp (symm.symm ▸ pos)]

theorem repeat_total47 (h : Core47 z) :
    2*z.repeatCost z.G ≤ (ordered z.G:ℝ)*(153/10) := by
  have symm (p q : Edge) : extra q p = extra p q := by
    by_cases e : p = q
    · rw [e]
    simp only [extra,ite_eq_right e,ite_eq_right (Ne.symm e),inter_comm q p]
  have rev : z.repeatCost z.G = ∑ p ∈ z.G, ∑ q ∈ z.G, (extra p q:ℝ)*z.w p := by
    rw [repeatCost,sum_comm]
    exact sum_congr rfl (fun p _ => sum_congr rfl (fun q _ => by rw [symm p q]))
  rw [two_mul]
  calc
    _ = ∑ p ∈ z.G, ∑ q ∈ z.G, (extra p q:ℝ)*(z.w p+z.w q) := by
      simp only [mul_add,sum_add_distrib]
      rw [← rev]
      rfl
    _ ≤ ∑ p ∈ z.G, ∑ q ∈ z.G, (extra p q:ℝ)*(153/10) := by
      apply sum_le_sum
      intro p hp
      apply sum_le_sum
      intro q hq
      by_cases a : extra p q = 0
      · simp [a]
      exact mul_le_mul_of_nonneg_left (z.repeat_pair47 h p q hp hq (by omega)) (by positivity)
    _ = _ := by simp only [ordered,Nat.cast_sum,sum_mul]

theorem many_triples47 (h : Core47 z) :
    3 ≤ (univ.filter (fun x => deg z.G x = 3)).card := by
  by_contra! lt
  have ct := (z.count_sites47 h).2
  have j : (ordered z.G:ℝ) ≤ 4 := by exact_mod_cast (show ordered z.G ≤ 4 by omega)
  linarith [z.repeat_total47 h,z.quint_total47 h,(z.extras47 h).2.2,z.delta_nonneg]

end Stars15.Wide
end

-- Scalar47.lean
section
open Finset
namespace Stars15.Wide

structure Scalar47 (δ w f : ℝ) (n : ℕ) : Prop where
  floor : 39/8 ≤ w
  once : n ≤ 1 → 59/10 ≤ w
  clean : n = 0 → 79/12 ≤ w
  nn : 0 ≤ f
  top : f ≤ (n:ℝ)*(5-(w+δ)/3)

namespace Scalar47
variable {δ w f : ℝ} {n : ℕ}
theorem zero (h : Scalar47 δ w f n) (a : n = 0) : f = 0 := by
  have u := h.top
  norm_num [a] at u
  linarith [h.nn]

end Scalar47

def Hits47 (a b c d e : ℝ) : Prop :=
  a+b+c = 93/4 ∨ a+b+d = 93/4 ∨ a+b+e = 93/4 ∨ a+c+d = 93/4 ∨
  a+c+e = 93/4 ∨ a+d+e = 93/4 ∨ b+c+d = 93/4 ∨ b+c+e = 93/4 ∨
  b+d+e = 93/4 ∨ c+d+e = 93/4

end Stars15.Wide
end

-- SinglePlus47.lean
section
open Finset
namespace Stars15.Wide

private theorem clean_lost (z : Wide) (q : Edge) (hq : q ∈ z.G) (x : Site)
    (hx : x ∈ q) (five : deg z.F x = 5) (one : z.tipCount q = 0) :
    5 ≤ lost z.F x := by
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


theorem scalar47 (z : Wide) (h : Core47 z) (q : Edge) (hq : q ∈ z.G)
    (single : ∃ x, star z.G x = {q}) :
    Scalar47 z.delta (z.w q) (z.tipCost q) (z.tipCount q) := by
  have w := z.single47 h q hq single
  have f := (z.tip47 h q hq).2
  refine ⟨w.1,w.2,?_,f.1,f.2⟩
  intro zero
  obtain ⟨x,s⟩ := single
  have hx : x ∈ q := (mem_filter.mp (show q ∈ star z.G x by rw [s]; simp)).2
  have high : load z.G z.w x = z.w q := by rw [load,s,sum_singleton]
  have eq := single_load z h x
  rw [high] at eq
  rcases (show deg z.F x ≤ 3 ∨ deg z.F x = 4 ∨ deg z.F x = 5 by
      have := h.degree x; omega) with f|f|f
  · have le : (deg z.F x:ℝ) ≤ 3 := by exact_mod_cast f
    linarith only [eq,le,z.petal_deficit x]
  · norm_num [f] at eq
    linarith only [eq,z.four_local x f]
  · norm_num [f] at eq
    have lost5 := clean_lost z q hq x hx f zero
    have small : z.D (star z.F x) ≤ 10 := by
      linarith only [z.local_le x,h.deficit,z.delta_nonneg]
    have pay := z.pay (star z.F x) (filter_subset _ _)
    have repeats := (z.local_repeat x z.deficit small).2
    have five : (5:ℝ) ≤ lost z.F x := by exact_mod_cast lost5
    linarith only [eq,pay,repeats,five,z.high_nonneg (star z.F x)]

end Stars15.Wide
end

-- Rank47.lean
section
namespace Stars15.Wide

/-- The three unordered units, in pair order ab ac ad ae bc bd be cd ce de. -/
def Seven47 (a b c d e : Edge) : Prop :=
  (extra a b = 3 ∧ extra a c = 0 ∧ extra a d = 0 ∧ extra a e = 0 ∧ extra b c = 0 ∧ extra b d = 0 ∧ extra b e = 0 ∧ extra c d = 0 ∧ extra c e = 0 ∧ extra d e = 0) ∨
  (extra a b = 2 ∧ extra a c = 1 ∧ extra a d = 0 ∧ extra a e = 0 ∧ extra b c = 0 ∧ extra b d = 0 ∧ extra b e = 0 ∧ extra c d = 0 ∧ extra c e = 0 ∧ extra d e = 0) ∨
  (extra a b = 2 ∧ extra a c = 0 ∧ extra a d = 0 ∧ extra a e = 0 ∧ extra b c = 0 ∧ extra b d = 0 ∧ extra b e = 0 ∧ extra c d = 1 ∧ extra c e = 0 ∧ extra d e = 0) ∨
  (extra a b = 1 ∧ extra a c = 1 ∧ extra a d = 1 ∧ extra a e = 0 ∧ extra b c = 0 ∧ extra b d = 0 ∧ extra b e = 0 ∧ extra c d = 0 ∧ extra c e = 0 ∧ extra d e = 0) ∨
  (extra a b = 1 ∧ extra a c = 1 ∧ extra a d = 0 ∧ extra a e = 0 ∧ extra b c = 1 ∧ extra b d = 0 ∧ extra b e = 0 ∧ extra c d = 0 ∧ extra c e = 0 ∧ extra d e = 0) ∨
  (extra a b = 1 ∧ extra a c = 1 ∧ extra a d = 0 ∧ extra a e = 0 ∧ extra b c = 0 ∧ extra b d = 1 ∧ extra b e = 0 ∧ extra c d = 0 ∧ extra c e = 0 ∧ extra d e = 0) ∨
  (extra a b = 1 ∧ extra a c = 1 ∧ extra a d = 0 ∧ extra a e = 0 ∧ extra b c = 0 ∧ extra b d = 0 ∧ extra b e = 0 ∧ extra c d = 0 ∧ extra c e = 0 ∧ extra d e = 1)

set_option maxHeartbeats 360000 in
/-- Six score comparisons suffice for the seven possible maxima. -/
theorem rank47 (ab ac ad ae bc bd be cd ce de : ℕ)
    (total : ab + ac + ad + ae + bc + bd + be + cd + ce + de = 3)
    (h1 : 16*ac + 8*ab + 4*ad + 3*bc + 2*cd + bd ≤ 16*ab + 8*ac + 4*ad + 3*bc + 2*bd + cd)
    (h2 : 16*ab + 8*ad + 4*ac + 3*bd + 2*bc + cd ≤ 16*ab + 8*ac + 4*ad + 3*bc + 2*bd + cd)
    (h3 : 16*ab + 8*bc + 4*bd + 3*ac + 2*ad + cd ≤ 16*ab + 8*ac + 4*ad + 3*bc + 2*bd + cd)
    (h4 : 16*ab + 8*ac + 4*ae + 3*bc + 2*be + ce ≤ 16*ab + 8*ac + 4*ad + 3*bc + 2*bd + cd)
    (h5 : 16*ab + 8*ad + 4*ae + 3*bd + 2*be + de ≤ 16*ab + 8*ac + 4*ad + 3*bc + 2*bd + cd)
    (h6 : 16*cd + 8*ac + 4*ce + 3*ad + 2*de + ae ≤ 16*ab + 8*ac + 4*ad + 3*bc + 2*bd + cd) :
  (ab = 3 ∧ ac = 0 ∧ ad = 0 ∧ ae = 0 ∧ bc = 0 ∧ bd = 0 ∧ be = 0 ∧ cd = 0 ∧ ce = 0 ∧ de = 0) ∨
  (ab = 2 ∧ ac = 1 ∧ ad = 0 ∧ ae = 0 ∧ bc = 0 ∧ bd = 0 ∧ be = 0 ∧ cd = 0 ∧ ce = 0 ∧ de = 0) ∨
  (ab = 2 ∧ ac = 0 ∧ ad = 0 ∧ ae = 0 ∧ bc = 0 ∧ bd = 0 ∧ be = 0 ∧ cd = 1 ∧ ce = 0 ∧ de = 0) ∨
  (ab = 1 ∧ ac = 1 ∧ ad = 1 ∧ ae = 0 ∧ bc = 0 ∧ bd = 0 ∧ be = 0 ∧ cd = 0 ∧ ce = 0 ∧ de = 0) ∨
  (ab = 1 ∧ ac = 1 ∧ ad = 0 ∧ ae = 0 ∧ bc = 1 ∧ bd = 0 ∧ be = 0 ∧ cd = 0 ∧ ce = 0 ∧ de = 0) ∨
  (ab = 1 ∧ ac = 1 ∧ ad = 0 ∧ ae = 0 ∧ bc = 0 ∧ bd = 1 ∧ be = 0 ∧ cd = 0 ∧ ce = 0 ∧ de = 0) ∨
  (ab = 1 ∧ ac = 1 ∧ ad = 0 ∧ ae = 0 ∧ bc = 0 ∧ bd = 0 ∧ be = 0 ∧ cd = 0 ∧ ce = 0 ∧ de = 1) := by
  have lead : ac ≤ ab := by clear h2 h3 h4 h5 h6; omega
  have nextEdge : ad ≤ ac := by clear h1 h3 h4 h5 h6; omega
  have sparse (h : ac = 0) : ad + ae + bc + bd + be + ce + de = 0 := by
    have z : ad + bc + bd = 0 := by clear h1 h2 h4 h5 h6; omega
    clear h1 h2 h3
    by_cases edge : ab ≤ 1
    · have low : cd ≤ 1 := by omega
      by_cases none : cd = 0
      · omega
      omega
    omega
  have lead : ac ≤ ab := by clear h2 h3 h4 h5 h6; omega
  have second : ad ≤ ac := by clear h1 h3 h4 h5 h6; omega
  have cases : (ab = 3) ∨ (ab = 2 ∧ ac = 1) ∨ (ab = 2 ∧ cd = 1) ∨
      (ab = 1 ∧ ac = 1 ∧ ad = 1) ∨ (ab = 1 ∧ ac = 1 ∧ bc = 1) ∨
      (ab = 1 ∧ ac = 1 ∧ bd = 1) ∨ (ab = 1 ∧ ac = 1 ∧ de = 1) := by
    by_cases zero : ac = 0
    · have z : ad + bc + bd = 0 := by clear h1 h2 h4 h5 h6; omega
      clear h1 h2 h3
      have few : cd ≤ 1 := by clear h4 h5; omega
      have none : ae + be + ce + de = 0 := by
        by_cases zz : cd = 0
        · clear h6; omega
        have low : ae + be = 0 := by clear h5 h6; omega
        by_cases enough : 2 ≤ ab
        · omega
        clear h4 h5; omega
      clear h4 h5 h6
      omega
    clear h2 h3 h5 h6
    have ac1 : ac = 1 := by omega
    have ac2 : ab = 1 ∨ ab = 2 := by omega
    rcases ac2 with e|e
    · have choice : ad + bc + bd + de = 1 := by omega
      clear h1 h4
      omega
    exact Or.inr (Or.inl ⟨e,ac1⟩)
  clear h1 h2 h3 h4 h5 h6 lead second
  rcases cases with q0 | ⟨q0,q1⟩ | ⟨q0,q1⟩ | ⟨q0,q1,q2⟩ | ⟨q0,q1,q2⟩ | ⟨q0,q1,q2⟩ | ⟨q0,q1,q2⟩
  · left
    have zz : ac + ad + ae + bc + bd + be + cd + ce + de = 0 := by omega
    simp only [Nat.add_eq_zero_iff] at zz
    simp_all only [and_self]
  · right; left
    have zz : ad + ae + bc + bd + be + cd + ce + de = 0 := by omega
    simp only [Nat.add_eq_zero_iff] at zz
    simp_all only [and_self]
  · right; right; left
    have zz : ac + ad + ae + bc + bd + be + ce + de = 0 := by omega
    simp only [Nat.add_eq_zero_iff] at zz
    simp_all only [and_self]
  · right; right; right; left
    have zz : ae + bc + bd + be + cd + ce + de = 0 := by omega
    simp only [Nat.add_eq_zero_iff] at zz
    simp_all only [and_self]
  · right; right; right; right; left
    have zz : ad + ae + bd + be + cd + ce + de = 0 := by omega
    simp only [Nat.add_eq_zero_iff] at zz
    simp_all only [and_self]
  · right; right; right; right; right; left
    have zz : ad + ae + bc + be + cd + ce + de = 0 := by omega
    simp only [Nat.add_eq_zero_iff] at zz
    simp_all only [and_self]
  · right; right; right; right; right; right
    have zz : ad + ae + bc + bd + be + cd + ce = 0 := by omega
    simp only [Nat.add_eq_zero_iff] at zz
    simp_all only [and_self]

end Stars15.Wide
end

-- Graph47.lean
section
open Finset
namespace Stars15.Wide

private def graphScore (a b c d : Edge) :=
  16*extra a b + 8*extra a c + 4*extra a d + 3*extra b c + 2*extra b d + extra c d

private theorem best47 (A : Family) (five : A.card = 5) :
    ∃ a b c d e : Edge, A = {a,b,c,d,e} ∧ [a,b,c,d,e].Nodup ∧
      ∀ i j k l m : Edge, A = {i,j,k,l,m} → graphScore i j k l ≤ graphScore a b c d := by
  let T := (A ×ˢ A ×ˢ A ×ˢ A ×ˢ A).filter
    (fun t => A = {t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2})
  have member (a b c d e : Edge) (h : A = {a,b,c,d,e}) : (a,b,c,d,e) ∈ T :=
    by simp [T,h]
  have live : T.Nonempty := by
    obtain ⟨a,B,_,h,f⟩ := card_eq_succ.mp five
    obtain ⟨b,C,_,i,g⟩ := card_eq_succ.mp f
    obtain ⟨c,D,_,j,k⟩ := card_eq_succ.mp g
    obtain ⟨d,E,_,l,m⟩ := card_eq_succ.mp k
    obtain ⟨e,v⟩ := card_eq_one.mp m
    exact ⟨_,member a b c d e (by rw [← h,← i,← j,← l,v])⟩
  obtain ⟨⟨a,b,c,d,e⟩,inT,maximal⟩ :=
    exists_max_image T (fun t => graphScore t.1 t.2.1 t.2.2.1 t.2.2.2.1) live
  have set : A = {a,b,c,d,e} := (mem_filter.mp inT).2
  refine ⟨a,b,c,d,e,set,?_,fun i j k l m h => maximal _ (member i j k l m h)⟩
  change (([a,b,c,d,e] : List Edge) : Multiset Edge).Nodup
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  change [a,b,c,d,e].toFinset.card = [a,b,c,d,e].length
  rw [set] at five
  simpa using five

private theorem graph_symm (i j : Edge) : extra i j = extra j i := by
  by_cases h : i = j
  · rw [h]
  simp [extra,h,Ne.symm h,inter_comm]

private theorem graph_total (a b c d e : Edge) (nd : [a,b,c,d,e].Nodup)
    (six : ordered {a,b,c,d,e} = 6) :
    extra a b + extra a c + extra a d + extra a e + extra b c + extra b d + extra b e + extra c d + extra c e + extra d e = 3 := by
  obtain ⟨h1,r1⟩ := List.nodup_cons.mp nd
  obtain ⟨h2,r2⟩ := List.nodup_cons.mp r1
  obtain ⟨h3,r3⟩ := List.nodup_cons.mp r2
  have na : a ∉ ({b,c,d,e} : Family) := by simpa using h1
  have nb : b ∉ ({c,d,e} : Family) := by simpa using h2
  have nc : c ∉ ({d,e} : Family) := by simpa using h3
  have ne : d ≠ e := by simpa using r3
  have loop (v : Edge) : extra v v = 0 := by simp [extra]
  simp only [ordered,sum_insert na,sum_insert nb,sum_insert nc,sum_pair ne,loop,graph_symm] at six
  omega

/-- Every five-vertex multigraph with three undirected units has a labelling
of one of the seven indicated forms. The individual weights count extra
intersections between two original sets. -/
theorem graph47 (A : Family) (five : A.card = 5) (three : ordered A = 6) :
    ∃ a b c d e : Edge, A = {a,b,c,d,e} ∧ [a,b,c,d,e].Nodup ∧ Seven47 a b c d e := by
  obtain ⟨a,b,c,d,e,set,nd,best⟩ := best47 A five
  rw [set] at three
  refine ⟨a,b,c,d,e,set,nd,?_⟩
  unfold Seven47
  refine rank47 (extra a b) (extra a c) (extra a d) (extra a e) (extra b c) (extra b d) (extra b e) (extra c d) (extra c e) (extra d e)
    (graph_total a b c d e nd three) ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [graphScore,graph_symm] using best a c b d e
      (by rw [set]; ext; simp [or_left_comm])
  · simpa only [graphScore,graph_symm] using best a b d c e
      (by rw [set]; ext; simp [or_left_comm])
  · simpa only [graphScore,graph_symm] using best b a c d e
      (by rw [set]; ext; simp [or_left_comm])
  · simpa only [graphScore,graph_symm] using best a b c e d
      (by rw [set]; ext; simp [or_comm])
  · simpa only [graphScore,graph_symm] using best a b d e c
      (by rw [set]; ext; simp [or_left_comm,or_comm])
  · simpa only [graphScore,graph_symm] using best c d a e b
      (by rw [set]; ext; simp [or_left_comm,or_comm])

end Stars15.Wide
end

-- Fan47.lean
section
open Finset
namespace Stars15.Wide

variable (z : Wide)

/-- With all three contacts at q, each other quint pays only q and the
four-sets. The coefficient counts all the meetings beyond the first. -/
private theorem fan_leaf (h : Core47 z) (q : Edge) (hq : q ∈ z.G)
    (clean : ordered (z.G.erase q) = 0) (p : Edge) (hp : p ∈ z.G.erase q) :
    4*z.w p + (extra p q:ℝ)*z.w q + z.tipCost p = 153/4-z.delta := by
  have none (r : Edge) (hr : r ∈ z.G.erase q) : extra p r = 0 := by
    have a : extra p r ≤ ∑ a ∈ z.G.erase q, extra p a :=
      single_le_sum (fun _ _ => Nat.zero_le _) hr
    have b : (∑ a ∈ z.G.erase q, extra p a) ≤ ordered (z.G.erase q) :=
      single_le_sum (f := fun a => ∑ b ∈ z.G.erase q, extra a b) (fun _ _ => Nat.zero_le _) hp
    omega
  have row := (z.tip47 h p (mem_of_mem_erase hp)).1
  have zero : (∑ r ∈ z.G.erase q, (extra p r:ℝ)*z.w r) = 0 :=
    sum_eq_zero fun r hr => by simp [none r hr]
  rwa [← sum_erase_add z.G (fun r => (extra p r:ℝ)*z.w r) hq, zero, zero_add] at row

/-- If two or three contacts at q go to p, subtract two copies of p
and charge the one remaining contact at the universal quint cap. -/
private theorem fan_pair (h : Core47 z) (q : Edge) (hq : q ∈ z.G)
    (center : ∑ r ∈ z.G, extra q r = 3) (p : Edge) (hp : p ∈ z.G)
    (two : 2 ≤ extra p q) :
    153/4-z.delta ≤ 4*z.w q + 2*z.w p + 153/16 + z.tipCost q := by
  have term (r : Edge) (hr : r ∈ z.G) :
      (extra q r:ℝ)*z.w r ≤ (extra q r:ℝ)*(153/16) +
        if p = r then 2*z.w p - 2*(153/16) else 0 := by
    have cap : z.w r ≤ 153/16 := by
      linarith only [z.five_cap47 h.cap r hr (h.quints r hr),z.delta_nonneg]
    by_cases e : p = r
    · subst r
      rw [ite_eq_left rfl]
      have a : (2:ℝ) ≤ extra q p := by
        have eq : extra q p = extra p q := by simp [extra,eq_comm,inter_comm]
        rw [eq]
        exact_mod_cast two
      linarith only [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr cap)]
    · rw [ite_eq_right e,add_zero]
      exact mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg _)
  have total := sum_le_sum term
  rw [sum_add_distrib,← sum_mul,← Nat.cast_sum,center,sum_ite_eq,ite_eq_left hp] at total
  norm_num at total
  linarith only [total,(z.tip47 h q hq).1]

/-- The four leaf equations fix their total cost against four-sets.
Every leaf would then weigh too much to supply that cost in three tips. -/
theorem no_fan47 (h : Core47 z) (six : ordered z.G = 6)
    (q : Edge) (hq : q ∈ z.G) (center : ∑ p ∈ z.G, extra q p = 3) : False := by
  have rev : (∑ p ∈ z.G, extra p q) = 3 := by
    refine Eq.trans (sum_congr rfl (g := fun p => extra q p) ?_) center
    intro p _
    simp [extra,eq_comm,inter_comm]
  have clean : ordered (z.G.erase q) = 0 := by
    have eq := ordered_erase47 z.G q hq
    omega
  have off : (∑ p ∈ z.G.erase q, extra p q) = 3 := by
    rw [← sum_erase_add z.G (fun p => extra p q) hq,show extra q q = 0 by simp [extra],
        add_zero] at rev
    exact rev
  let L := ∑ p ∈ z.G.erase q, z.tipCost p
  have sumL : L = 6 + 12*z.delta + z.w q := by
    have eq := sum_congr rfl (z.fan_leaf h q hq clean)
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_mul,← Nat.cast_sum,off,
        sum_const,nsmul_eq_mul,card_erase_of_mem hq,h.five] at eq
    norm_num at eq
    have mass : (∑ p ∈ z.G.erase q, z.w p) + z.w q = z.H := sum_erase_add _ _ hq
    unfold L
    linarith only [eq,mass,h.mass]
  obtain ⟨count,_,total⟩ := z.extras47 h
  have cap : z.w q + z.tipCost q ≤ 81/16 - 37/4*z.delta := by
    rw [← sum_erase_add z.G z.tipCost hq] at total
    change L + z.tipCost q ≤ _ at total
    linarith only [total,sumL]
  have large (p : Edge) (hp : p ∈ z.G.erase q) :
      37/4-z.w q-13*z.delta ≤ z.w p := by
    rcases (show extra p q ≤ 1 ∨ 2 ≤ extra p q by omega) with a|a
    · have low : (extra p q:ℝ) ≤ 1 := by exact_mod_cast a
      have pay : z.tipCost p ≤ L :=
        single_le_sum (f := z.tipCost) (fun r hr => (z.tip47 h r (mem_of_mem_erase hr)).2.1) hp
      linarith only [sumL,pay,h.weight q hq,z.delta_nonneg,z.fan_leaf h q hq clean p hp,
        mul_le_of_le_one_left (z.hw q (z.high_in hq)) low]
    · linarith only [z.fan_pair h q hq center p (mem_of_mem_erase hp) a,
        cap,(z.tip47 h q hq).2.1,z.delta_nonneg]
  have leaf (p : Edge) (hp : p ∈ z.G.erase q) :
      z.tipCost p ≤ (z.tipCount p:ℝ)*((L-1/4)/3) :=
    (z.tip47 h p (mem_of_mem_erase hp)).2.2.trans
      (mul_le_mul_of_nonneg_left (by linarith only [sumL,large p hp]) (Nat.cast_nonneg _))
  have demand := sum_le_sum leaf
  rw [← sum_mul,← Nat.cast_sum] at demand
  have allowed : ((∑ p ∈ z.G.erase q, z.tipCount p : ℕ):ℝ) ≤ 3 := by
    exact_mod_cast (sum_le_sum_of_subset (f := z.tipCount) (erase_subset q z.G)).trans count
  have pos : 0 ≤ (L-1/4)/3 := by linarith only [sumL,z.hw q (z.high_in hq),z.delta_nonneg]
  have fail := demand.trans (mul_le_mul_of_nonneg_right allowed pos)
  change L ≤ 3*((L-1/4)/3) at fail
  linarith only [fail]

end Stars15.Wide
end

-- Hit47.lean
section
open Finset
namespace Stars15.Wide

/-- Charge each incidence of a four with a site lying on three quints. -/
theorem triple_pay47 (z : Wide) (h : Core47 z) :
    (∑ x ∈ univ.filter (fun x => deg z.G x = 3), deg z.F x) ≤
      ∑ q ∈ z.G, z.tipCount q := by
  rw [← Inverse.incidences_one]
  unfold tipCount
  rw [sum_comm (s := z.G) (t := z.F)]
  apply sum_le_sum
  intro p hp
  have eq : (univ.filter (fun x => deg z.G x = 3)) ∩ p =
      p.filter (fun x => deg z.G x = 3) := by ext; simp [and_comm]
  rw [eq]
  refine (z.triple_row47 h p hp).trans ?_
  apply sum_le_sum
  intro q hq
  have ne : p ≠ q := by
    rintro rfl
    exact disjoint_left.mp z.disj_parts hp hq
  simp [extra,ne,ne.symm,inter_comm]

/-- Fewer than three extra contacts leave a triple clear of every four. -/
theorem clear_triple47 (z : Wide) (h : Core47 z) (low : (∑ q ∈ z.G, z.tipCount q) < 3) :
    ∃ x : Site, deg z.G x = 3 ∧ star z.F x = ∅ ∧ load z.G z.w x = 93/4 := by
  let T := univ.filter (fun x => deg z.G x = 3)
  have pick : ∃ x ∈ T, star z.F x = ∅ := by
    by_contra! none
    have one (x : Site) (hx : x ∈ T) : 1 ≤ deg z.F x := card_pos.mpr (none x hx)
    have total := (sum_le_sum one).trans (z.triple_pay47 h)
    rw [sum_const,smul_eq_mul,mul_one] at total
    have many : 3 ≤ T.card := z.many_triples47 h
    omega
  obtain ⟨x,hx,free⟩ := pick
  refine ⟨x,(mem_filter.mp hx).2,free,?_⟩
  have loads := z.parts x
  have zero : load z.F z.w x = 0 := by rw [load,free,sum_empty]
  rwa [zero,zero_add,h.tight x,h.cap] at loads

private theorem five_sum47 {R : Type} [AddCommMonoid R] (g : Edge → R)
    {A : Family} (size : A.card = 5) {a b c d e : Edge} (enum : A = {a,b,c,d,e}) :
    (∑ q ∈ A, g q) = g a + (g b + (g c + (g d + g e))) := by
  rw [enum] at size ⊢
  have nd : [a,b,c,d,e].Nodup := by
    change (([a,b,c,d,e] : List Edge) : Multiset Edge).Nodup
    apply Multiset.toFinset_card_eq_card_iff_nodup.mp
    change [a,b,c,d,e].toFinset.card = [a,b,c,d,e].length
    simpa using size
  obtain ⟨h1,r1⟩ := List.nodup_cons.mp nd
  obtain ⟨h2,r2⟩ := List.nodup_cons.mp r1
  obtain ⟨h3,r3⟩ := List.nodup_cons.mp r2
  have na : a ∉ ({b,c,d,e} : Family) := by simpa using h1
  have nb : b ∉ ({c,d,e} : Family) := by simpa using h2
  have nc : c ∉ ({d,e} : Family) := by simpa using h3
  have ne : d ≠ e := by simpa using r3
  rw [sum_insert na,sum_insert nb,sum_insert nc,sum_pair ne]

private theorem three_of_five47 (a b c d e : ℝ) (i j k l m : Bool)
    (count : (if i then 1 else 0) + ((if j then 1 else 0) + ((if k then 1 else 0) +
      ((if l then 1 else 0) + (if m then 1 else 0)))) = 3)
    (paid : (if i then a else 0) + ((if j then b else 0) + ((if k then c else 0) +
      ((if l then d else 0) + (if m then e else 0)))) = 93/4) :
    Hits47 a b c d e := by
  unfold Hits47
  cases i <;> cases j <;> cases k <;> cases l <;> cases m <;> norm_num at count
  all_goals simp only [Bool.false_eq_true,↓reduceIte,add_zero,zero_add,← add_assoc] at paid
  all_goals simp [paid]

theorem hit47 (z : Wide) (h : Core47 z) {a b c d e : Edge}
    (enum : z.G = {a,b,c,d,e}) (low : (∑ q ∈ z.G, z.tipCount q) < 3) :
    Hits47 (z.w a) (z.w b) (z.w c) (z.w d) (z.w e) := by
  obtain ⟨x,degree,_,loadx⟩ := z.clear_triple47 h low
  have cnt := five_sum47 (fun q => if x ∈ q then (1:ℕ) else 0) h.five enum
  have wt := five_sum47 (fun q => if x ∈ q then z.w q else 0) h.five enum
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one] at cnt
  rw [← sum_filter] at wt
  apply three_of_five47 _ _ _ _ _ (decide (x ∈ a)) (decide (x ∈ b)) (decide (x ∈ c))
    (decide (x ∈ d)) (decide (x ∈ e))
  · simpa only [decide_eq_true_eq] using cnt.symm.trans degree
  · simpa only [decide_eq_true_eq] using wt.symm.trans loadx

end Stars15.Wide
end

-- Five47.lean
section
open Finset
namespace Stars15.Wide

/-- Label the five quint rows in the order of the contact classification.
The first row cannot carry all three units. -/
structure Five47 (z : Wide) (a b c d e : Edge) : Prop where
  cases : Seven47 a b c d e
  limited : extra a b + extra a c + extra a d + extra a e ≠ 3
  sa : Scalar47 z.delta (z.w a) (z.tipCost a) (z.tipCount a)
  sb : Scalar47 z.delta (z.w b) (z.tipCost b) (z.tipCount b)
  sc : Scalar47 z.delta (z.w c) (z.tipCost c) (z.tipCount c)
  sd : Scalar47 z.delta (z.w d) (z.tipCost d) (z.tipCount d)
  se : Scalar47 z.delta (z.w e) (z.tipCost e) (z.tipCount e)
  mass : z.w a + z.w b + z.w c + z.w d + z.w e = 147/4-4*z.delta
  count : z.tipCount a + z.tipCount b + z.tipCount c + z.tipCount d + z.tipCount e ≤ 3
  price : (z.tipCount a:ℝ)*z.w a + (z.tipCount b:ℝ)*z.w b + (z.tipCount c:ℝ)*z.w c + (z.tipCount d:ℝ)*z.w d + (z.tipCount e:ℝ)*z.w e ≤ 15-20*z.delta
  ra : 4*z.w a + ((extra a b:ℝ)*z.w b + (extra a c:ℝ)*z.w c + (extra a d:ℝ)*z.w d + (extra a e:ℝ)*z.w e)
       + z.tipCost a = 153/4-z.delta
  rb : 4*z.w b + ((extra a b:ℝ)*z.w a + (extra b c:ℝ)*z.w c + (extra b d:ℝ)*z.w d + (extra b e:ℝ)*z.w e)
       + z.tipCost b = 153/4-z.delta
  rc : 4*z.w c + ((extra a c:ℝ)*z.w a + (extra b c:ℝ)*z.w b + (extra c d:ℝ)*z.w d + (extra c e:ℝ)*z.w e)
       + z.tipCost c = 153/4-z.delta
  rd : 4*z.w d + ((extra a d:ℝ)*z.w a + (extra b d:ℝ)*z.w b + (extra c d:ℝ)*z.w c + (extra d e:ℝ)*z.w e)
       + z.tipCost d = 153/4-z.delta
  re : 4*z.w e + ((extra a e:ℝ)*z.w a + (extra b e:ℝ)*z.w b + (extra c e:ℝ)*z.w c + (extra d e:ℝ)*z.w d)
       + z.tipCost e = 153/4-z.delta
  tight : z.tipCount a + z.tipCount b + z.tipCount c + z.tipCount d + z.tipCount e < 3 →
    Hits47 (z.w a) (z.w b) (z.w c) (z.w d) (z.w e)

variable (z : Wide)

private theorem five_sum {a b c d e : Edge} (eq : z.G = {a,b,c,d,e})
    (nd : [a,b,c,d,e].Nodup) {M : Type} [AddCommMonoid M] (f : Edge → M) :
    ∑ q ∈ z.G, f q = f a + f b + f c + f d + f e := by
  obtain ⟨h1,r1⟩ := List.nodup_cons.mp nd
  obtain ⟨h2,r2⟩ := List.nodup_cons.mp r1
  obtain ⟨h3,r3⟩ := List.nodup_cons.mp r2
  have na : a ∉ ({b,c,d,e} : Family) := by simpa using h1
  have nb : b ∉ ({c,d,e} : Family) := by simpa using h2
  have nc : c ∉ ({d,e} : Family) := by simpa using h3
  have ne : d ≠ e := by simpa using r3
  simp only [eq,sum_insert na,sum_insert nb,sum_insert nc,sum_pair ne,add_assoc]

theorem five47 (h : Core47 z) (singles : ∀ q ∈ z.G, ∃ x, star z.G x = {q}) :
    ∃ a b c d e : Edge, z.G = {a,b,c,d,e} ∧ Five47 z a b c d e := by
  have six : ordered z.G = 6 := by
    have lo := z.many_triples47 h
    have up := z.few_triples47 h
    have co := (z.count_sites47 h).2
    omega
  obtain ⟨a,b,c,d,e,eq,nd,pat⟩ := graph47 z.G h.five six
  have ha : a ∈ z.G := by simp [eq]
  have hb : b ∈ z.G := by simp [eq]
  have hc : c ∈ z.G := by simp [eq]
  have hd : d ∈ z.G := by simp [eq]
  have he : e ∈ z.G := by simp [eq]
  have flip (p q : Edge) : extra p q = extra q p := by simp [extra,eq_comm,inter_comm]
  have loop (q : Edge) : extra q q = 0 := by simp [extra]
  have limited : extra a b + extra a c + extra a d + extra a e ≠ 3 := by
    intro bad
    apply z.no_fan47 h six a ha
    simpa only [z.five_sum eq nd,loop,zero_add] using bad
  have good (q : Edge) (hq : q ∈ z.G) := z.scalar47 h q hq (singles q hq)
  refine ⟨a,b,c,d,e,eq,pat,limited,good a ha,good b hb,good c hc,good d hd,good e he,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [H,z.five_sum eq nd] using h.mass
  · simpa only [z.five_sum eq nd] using (z.extras47 h).1
  · simpa only [z.five_sum eq nd] using (z.extras47 h).2.1
  · simpa only [z.five_sum eq nd,loop,Nat.cast_zero,zero_mul,zero_add,add_zero] using
      (z.tip47 h a ha).1
  · simpa only [z.five_sum eq nd,loop,Nat.cast_zero,zero_mul,zero_add,add_zero,flip b a] using
      (z.tip47 h b hb).1
  · simpa only [z.five_sum eq nd,loop,Nat.cast_zero,zero_mul,zero_add,add_zero,flip c a,flip c b] using
      (z.tip47 h c hc).1
  · simpa only [z.five_sum eq nd,loop,Nat.cast_zero,zero_mul,zero_add,add_zero,flip d a,flip d b,flip d c] using
      (z.tip47 h d hd).1
  · simpa only [z.five_sum eq nd,loop,Nat.cast_zero,zero_mul,zero_add,add_zero,flip e a,flip e b,flip e c,flip e d] using
      (z.tip47 h e he).1
  · intro small
    apply z.hit47 h eq
    simpa only [z.five_sum eq nd] using small

end Stars15.Wide
end

-- Double47.lean
section
namespace Stars15.Wide

private theorem three_no_one {δ a b c d e X Y Z U V : ℝ} {i j k l m : ℕ}
    (dn : 0 ≤ δ)
    (A : Scalar47 δ a X i) (B : Scalar47 δ b Y j) (C : Scalar47 δ c Z k)
    (D : Scalar47 δ d U l) (E : Scalar47 δ e V m)
    (price : i*a+j*b+k*c+l*d+m*e ≤ 15-20*δ) (cnt : i+j+k+l+m = 3) :
    i ≠ 1 ∧ j ≠ 1 ∧ k ≠ 1 ∧ l ≠ 1 ∧ m ≠ 1 := by
  have r : (i:ℝ)+j+k+l+m = 3 := by exact_mod_cast cnt
  have base {w f : ℝ} {n : ℕ} (q : Scalar47 δ w f n) :
      (n:ℝ)*(39/8) ≤ n*w := mul_le_mul_of_nonneg_left q.floor (Nat.cast_nonneg _)
  have more {w f : ℝ} {n : ℕ} (q : Scalar47 δ w f n) (one : n = 1) :
      (n:ℝ)*(39/8)+1 ≤ n*w := by
    have u := q.once one.le
    rw [one]
    norm_num
    linarith only [u]
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_,fun h => ?_⟩
  · linarith only [price,dn,r,more A h,base B,base C,base D,base E]
  · linarith only [price,dn,r,base A,more B h,base C,base D,base E]
  · linarith only [price,dn,r,base A,base B,more C h,base D,base E]
  · linarith only [price,dn,r,base A,base B,base C,more D h,base E]
  · linarith only [price,dn,r,base A,base B,base C,base D,more E h]

/-- A single contact off the repeated pair cannot supply the missing cost. -/
private theorem remote_cost {δ c d e Z U V : ℝ} {k l m : ℕ} (dn : 0 ≤ δ)
    (C : Scalar47 δ c Z k) (D : Scalar47 δ d U l) (E : Scalar47 δ e V m)
    (re : 4*e+V = 153/4-δ) (one : k+l+m = 1) :
    (Z+U)/5+V/4 ≤ 91/150 := by
  have unit {w f : ℝ} {n : ℕ} (q : Scalar47 δ w f n) (h : n = 1) :
      f ≤ 5-(w+δ)/3 := by simpa only [h,Nat.cast_one,one_mul] using q.top
  rcases (show k = 1 ∨ l = 1 ∨ m = 1 by omega) with h | h | h
  · linarith only [unit C h,C.once h.le,D.zero (by omega),E.zero (by omega),dn]
  · linarith only [unit D h,D.once h.le,C.zero (by omega),E.zero (by omega),dn]
  · linarith only [unit E h,re,D.zero (by omega),C.zero (by omega),dn]

set_option maxHeartbeats 800000 in
/-- Repeat multigraph ab twice, cd once. No geometric assumption about the
    triple sites enters here. The count bound forces a tight triple separately. -/
theorem double47 {δ a b c d e X Y Z U V : ℝ} {i j k l m : ℕ}
    (dn : 0 ≤ δ) (du : δ < 3/8)
    (A : Scalar47 δ a X i) (B : Scalar47 δ b Y j) (C : Scalar47 δ c Z k)
    (D : Scalar47 δ d U l) (E : Scalar47 δ e V m)
    (mass : a+b+c+d+e = 147/4-4*δ)
    (count : i+j+k+l+m ≤ 3)
    (price : i*a+j*b+k*c+l*d+m*e ≤ 15-20*δ)
    (ra : 4*a+2*b+X = 153/4-δ) (rb : 4*b+2*a+Y = 153/4-δ)
    (rc : 4*c+d+Z = 153/4-δ) (rd : 4*d+c+U = 153/4-δ)
    (re : 4*e+V = 153/4-δ) :
    i+j+k+l+m < 3 ∧ ¬Hits47 a b c d e := by
  have noone := three_no_one dn A B C D E price
  have pos : 1 ≤ i+j := by
    by_contra! bad
    linarith only [A.clean (by omega),B.clean (by omega),A.nn,ra,dn]
  have away : k+l+m = 0 := by
    by_contra bad
    have two : i+j+k+l+m = 2 := by
      by_contra ne
      obtain ⟨x,y,z,u,v⟩ := noone (by omega)
      omega
    have left : i+j = 1 := by omega
    have pair : X+Y ≤ 57/40 := by
      rcases (show i = 0 ∨ j = 0 by omega) with x|y
      · linarith only [ra,rb,A.zero x,B.once (by omega),dn]
      · linarith only [ra,rb,B.zero y,A.once (by omega),dn]
    have rest := remote_cost dn C D E re (by omega)
    have cost : (X+Y)/6+(Z+U)/5+V/4 = 69/80+181*δ/60 := by
      linarith only [ra,rb,rc,rd,re,mass]
    linarith only [cost,pair,rest,dn]
  have cz := C.zero (by omega)
  have dz := D.zero (by omega)
  have ez := E.zero (by omega)
  have ab : a+b = 951/80-67*δ/20 := by linarith only [mass,rc,rd,re,cz,dz,ez]
  have ai : i ≠ 0 := by
    intro h
    linarith only [ab,ra,A.zero h,B.floor,dn]
  have bj : j ≠ 0 := by
    intro h
    linarith only [ab,rb,B.zero h,A.floor,dn]
  have few : i+j+k+l+m < 3 := by
    by_contra! large
    obtain ⟨x,y,_⟩ := noone (by omega)
    omega
  refine ⟨few,?_⟩
  have ha : a ≤ 479/80 := by linarith only [ab,B.once (by omega),dn]
  have hb : b ≤ 479/80 := by linarith only [ab,A.once (by omega),dn]
  have hc : c ≤ 153/20 := by linarith only [rc,rd,cz,dz,dn]
  have hd : d ≤ 153/20 := by linarith only [rc,rd,cz,dz,dn]
  have he : e ≤ 153/16 := by linarith only [re,ez,dn]
  have big : 93/4 < c+d+e := by linarith only [rc,rd,re,cz,dz,ez,du]
  unfold Hits47
  rintro (h|h|h|h|h|h|h|h|h|h) <;> linarith only [ha,hb,hc,hd,he,big,h]

end Stars15.Wide
end
