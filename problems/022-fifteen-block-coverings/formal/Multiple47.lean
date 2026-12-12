import Triple47
import Weights47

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
