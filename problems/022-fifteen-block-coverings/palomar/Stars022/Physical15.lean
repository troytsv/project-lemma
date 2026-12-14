module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

-- Core15.lean
section
open Finset

namespace Stars15

abbrev Site := Fin 15
abbrev Edge := Finset Site
abbrev Family := Finset Edge

def star (A : Family) (x : Site) : Family := A.filter (fun p => x ∈ p)
def deg (A : Family) (x : Site) := (star A x).card
def freq (A : Family) (x y : Site) := deg (star A x) y
def lost (A : Family) (x : Site) : ℕ :=
  ∑ y ∈ (univ.erase x), (freq A x y - 1)
def extra (p q : Edge) : ℕ := if p = q then 0 else (p ∩ q).card - 1
def ordered (A : Family) : ℕ := ∑ p ∈ A, ∑ q ∈ A, extra p q

noncomputable def load (A : Family) (w : Edge → ℝ) (x : Site) : ℝ :=
  ∑ p ∈ star A x, w p

structure Model where
  s : Family
  w : Edge → ℝ
  hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty
  hw : ∀ p ∈ s, 0 ≤ w p
  hm : 81 ≤ ∑ p ∈ s, w p
  hc : ∀ x, load s w x ≤ 24

namespace Model
variable (z : Model)
def F := z.s.filter (fun p => p.card = 4)
def G := z.s.filter (fun p => 4 < p.card)
noncomputable def D (A : Family) : ℝ := ∑ p ∈ A, (5-z.w p)
noncomputable def slack (x : Site) := 24 - load z.s z.w x
noncomputable def S : ℝ := ∑ x, z.slack x
noncomputable def highCost (A : Family) : ℝ :=
  ∑ p ∈ A, ∑ q ∈ z.G, (extra p q : ℝ) * z.w q
noncomputable def repeatCost (A : Family) : ℝ :=
  ∑ p ∈ A, ∑ q ∈ A, (extra p q : ℝ) * z.w q
end Model
end Stars15
end

-- Count15.lean
section
open Finset
namespace Stars15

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

theorem sum_deg (A : Family) (ha : ∀ p ∈ A, p.card = 4) :
    (∑ x, deg A x) = 4 * A.card := by
  calc
    _ = ∑ x : Site, ∑ p ∈ A, if x ∈ p then 1 else 0 := by
      simp [deg,star]
    _ = ∑ _p ∈ A, 4 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p hp
      rw [← sum_filter, show univ.filter (fun x => x ∈ p) = p by ext x; simp]
      simp [ha p hp]
    _ = _ := by simp [Nat.mul_comm]

theorem ordered_eq (A : Family) (ha : ∀ p ∈ A, p.card = 4)
    (hi : ∀ p ∈ A, ∀ q ∈ A, (p ∩ q).Nonempty) :
    (∑ x, deg A x * deg A x) = A.card * (A.card + 3) + ordered A := by
  have row (p : Edge) (hp : p ∈ A) :
      (∑ q ∈ A, (p ∩ q).card) = A.card + 3 + ∑ q ∈ A, extra p q := by
    calc
      _ = ∑ q ∈ A, (1 + (if p = q then 3 else 0) + extra p q) := by
        apply sum_congr rfl
        intro q hq
        by_cases h : p = q
        · subst q
          simp [extra,ha p hp]
        · have hpos := card_pos.mpr (hi p hp q hq)
          rw [extra,ite_eq_right h,ite_eq_right h]
          omega
      _ = _ := by simp [sum_add_distrib,hp]
  calc
    _ = ∑ p ∈ A, ∑ q ∈ A, (p ∩ q).card := by
      simpa [deg] using pair_stars A univ (fun _ _ => 1)
    _ = ∑ p ∈ A, (A.card + 3 + ∑ q ∈ A, extra p q) := sum_congr rfl row
    _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, ordered]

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
private theorem star_lost (A : Family) (x : Site) : 2 * lost A x ≤ ordered (star A x) := by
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

private theorem bound_lost (A : Family) (m : ℕ)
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

theorem small_lost (A : Family) (low : ordered A ≤ 2) :
    2 * (∑ x, lost A x) ≤ 2 * ordered A := by
  apply bound_lost
  intro p hp q hq ne
  have sub : ({p,q} : Family) ⊆ A := by simp [insert_subset_iff,hp,hq]
  let f (a : Edge) := ∑ b ∈ A, extra a b
  have tot : (∑ a ∈ ({p,q} : Family), f a) ≤ ordered A := sum_le_sum_of_subset sub
  rw [sum_pair ne] at tot
  have left : extra p q ≤ f p := single_le_sum (fun _ _ => Nat.zero_le _) hq
  have right : extra q p ≤ f q := single_le_sum (fun _ _ => Nat.zero_le _) hp
  simp only [extra,ite_eq_right ne,ite_eq_right (Ne.symm ne),inter_comm q p] at left right
  omega

theorem sum_lost (A : Family) (ha : ∀ p ∈ A, p.card = 4) :
    2 * (∑ x, lost A x) ≤ 3 * ordered A := by
  apply bound_lost
  intro p hp q hq he
  have h3 : (p ∩ q).card ≤ 3 := by
    by_contra! bad
    have h4 : 4 ≤ (p ∩ q).card := by omega
    have h1 : p ∩ q = p := eq_of_subset_of_card_le inter_subset_left (by rw [ha p hp]; exact h4)
    have h2 : p ∩ q = q := eq_of_subset_of_card_le inter_subset_right (by rw [ha q hq]; exact h4)
    exact he (h1.symm.trans h2)
  exact h3

end Stars15
end

-- Global15.lean
section
open Finset

namespace Stars15.Model

variable (z : Model)

/-- If every repeating pair spends the full deficit, the only possible
repetitions are the two orders of a single pair of distinct fours. -/
private theorem saturated_pairs
    (pos : ∀ p ∈ z.F, 0 < z.w p) (nn : ∀ p ∈ z.F, 0 ≤ 5-z.w p)
    (bd : z.D z.F ≤ 5)
    (sat : ∀ p ∈ z.F, ∀ q ∈ z.F, 0 < extra p q → z.w p + z.w q ≤ 5) :
    ordered z.F ≤ 4 := by
  by_cases hit : ∃ p ∈ z.F, ∃ q ∈ z.F, 0 < extra p q
  · obtain ⟨p,hp,q,hq,hpos⟩ := hit
    have hne : p ≠ q := by
      intro h
      simp [extra,h] at hpos
    let B : Family := {p,q}
    have hsub : B ⊆ z.F := by simp [B,insert_subset_iff,hp,hq]
    have full (r : Edge) (hr : r ∈ z.F) (hout : r ∉ B) : 5 ≤ z.w r := by
      have sub : insert r B ⊆ z.F := insert_subset hr hsub
      have bound : (∑ u ∈ insert r B, (5-z.w u)) ≤ z.D z.F :=
        sum_le_sum_of_subset_of_nonneg sub (fun u hu _ => nn u hu)
      rw [sum_insert hout, show B = {p,q} by rfl, sum_pair hne] at bound
      linarith only [sat p hp q hq hpos, bound, bd]
    have no_extra (i : Edge) (hi : i ∈ z.F) (j : Edge) (hj : j ∈ z.F)
        (hout : i ∉ B ∨ j ∉ B) : extra i j = 0 := by
      by_contra h
      have cost := sat i hi j hj (Nat.pos_of_ne_zero h)
      rcases hout with ho | ho
      · linarith only [full i hi ho, pos j hj, cost]
      · linarith only [full j hj ho, pos i hi, cost]
    have eq : ordered B = ordered z.F := by
      calc
        _ = ∑ i ∈ B, ∑ j ∈ z.F, extra i j := by
          apply sum_congr rfl
          intro i hi
          exact sum_subset hsub fun j hj ho => no_extra i (hsub hi) j hj (Or.inr ho)
        _ = _ := by
          apply sum_subset hsub
          intro i hi ho
          exact sum_eq_zero fun j hj => no_extra i hi j hj (Or.inl ho)
    have h3 : (p ∩ q).card ≤ 3 := by
      by_contra! h
      have hp4 : p.card = 4 := (mem_filter.mp hp).2
      have hq4 : q.card = 4 := (mem_filter.mp hq).2
      have h1 : p ∩ q = p := eq_of_subset_of_card_le inter_subset_left (by omega)
      have h2 : p ∩ q = q := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact hne (h1.symm.trans h2)
    rw [← eq]
    simp only [B,ordered,sum_pair hne,extra,ite_true,ite_eq_right hne,
      ite_eq_right hne.symm,inter_comm q p]
    omega
  · push Not at hit
    have hz : ordered z.F = 0 := sum_eq_zero fun p hp =>
      sum_eq_zero fun q hq => Nat.eq_zero_of_le_zero (hit p hp q hq)
    omega

theorem global_bound (pos : ∀ p ∈ z.F, 0 < z.w p) (nn : ∀ p ∈ z.F, 0 ≤ 5-z.w p)
    (bd : z.D z.F ≤ 5)
    (pay : z.repeatCost z.F + z.highCost z.F ≤ 3 * z.D z.F) :
    ordered z.F ≤ 5 ∧ (5:ℝ) * ordered z.F + 2 * z.highCost z.F ≤ 6 * z.D z.F := by
  let gap (p q : Edge) := (extra p q : ℝ) * z.w p +
    (extra p q : ℝ) * z.w q - 5 * (extra p q : ℝ)
  have nonneg (p : Edge) (hp : p ∈ z.F) (q : Edge) (hq : q ∈ z.F) : 0 ≤ gap p q := by
    by_cases he : p = q
    · simp [gap,extra,he]
    have sub : ({p,q} : Family) ⊆ z.F := by simp [insert_subset_iff,hp,hq]
    have bound : (∑ u ∈ ({p,q} : Family), (5-z.w u)) ≤ z.D z.F :=
      sum_le_sum_of_subset_of_nonneg sub (fun u hu _ => nn u hu)
    rw [sum_pair he] at bound
    have hcost : 0 ≤ z.w p + z.w q - 5 := by linarith only [bound,bd]
    dsimp only [gap]
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (extra p q)) hcost]
  have flip : (∑ p ∈ z.F, ∑ q ∈ z.F, (extra p q : ℝ) * z.w p) = z.repeatCost z.F := by
    rw [sum_comm, repeatCost]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro q _
    by_cases h : p = q
    · subst q; rfl
    · simp only [extra,ite_eq_right h,ite_eq_right (Ne.symm h),inter_comm q p]
  have total : (∑ p ∈ z.F, ∑ q ∈ z.F, gap p q) =
      2 * z.repeatCost z.F - 5 * (ordered z.F : ℝ) := by
    simp only [gap, sum_sub_distrib, sum_add_distrib, flip, ordered, Nat.cast_sum, mul_sum]
    rw [two_mul,repeatCost]
  have hr (p : Edge) (hp : p ∈ z.F) : 0 ≤ ∑ q ∈ z.F, gap p q :=
    sum_nonneg (nonneg p hp)
  have high : 0 ≤ z.highCost z.F := sum_nonneg fun _ _ => sum_nonneg fun q hq =>
    mul_nonneg (Nat.cast_nonneg _) (z.hw q (mem_filter.mp hq).1)
  constructor
  · by_contra! h
    have h6 : (6 : ℝ) ≤ ordered z.F := by exact_mod_cast h
    have sat (p : Edge) (hp : p ∈ z.F) (q : Edge) (hq : q ∈ z.F)
        (he : 0 < extra p q) : z.w p + z.w q ≤ 5 := by
      have hs : gap p q ≤ ∑ i ∈ z.F, ∑ j ∈ z.F, gap i j :=
        (single_le_sum (nonneg p hp) hq).trans (single_le_sum hr hp)
      have hz : gap p q ≤ 0 := by linarith only [hs,total,high,h6,pay,bd]
      by_contra! bad
      have hpos : (0 : ℝ) < extra p q := by exact_mod_cast he
      dsimp only [gap] at hz
      linarith only [hz,mul_pos hpos (sub_pos.mpr bad)]
    have h4 := z.saturated_pairs pos nn bd sat
    omega
  · linarith only [total,sum_nonneg hr,pay]

end Stars15.Model
end

-- Weight15.lean
section
open Finset
namespace Stars15.Model

variable (z : Model)

private theorem sum_loads (p : Edge) :
    (∑ x ∈ p, load z.s z.w x) = ∑ q ∈ z.s, ((p ∩ q).card : ℝ) * z.w q := by
  simp only [load,star,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul]

private theorem load_bound (p : Edge) :
    (∑ q ∈ z.s, ((p ∩ q).card : ℝ) * z.w q) ≤ (p.card : ℝ) * 24 := by
  rw [← z.sum_loads, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun x _ => z.hc x

private theorem rank_min (p : Edge) (hp : p ∈ z.s) : 4 ≤ p.card := by
  have lower : (∑ q ∈ z.s, z.w q) ≤ (p.card : ℝ) * 24 := by
    refine le_trans ?_ (z.load_bound p)
    apply sum_le_sum
    intro q hq
    have one : (1 : ℝ) ≤ (p ∩ q).card := by exact_mod_cast card_pos.mpr (z.hi p hp q hq)
    exact le_mul_of_one_le_left (z.hw q hq) one
  by_contra! small
  have three : (p.card : ℝ) ≤ 3 := by exact_mod_cast (show p.card ≤ 3 by omega)
  linarith [z.hm]

private theorem separate : Disjoint z.F z.G := by
  apply disjoint_left.mpr
  intro p hf hg
  have eq : p.card = 4 := (mem_filter.mp hf).2
  have gt : 4 < p.card := (mem_filter.mp hg).2
  omega

private theorem split_sum (f : Edge → ℝ) :
    (∑ p ∈ z.F, f p) + (∑ p ∈ z.G, f p) = ∑ p ∈ z.s, f p := by
  have eq : z.F ∪ z.G = z.s := by
    ext p
    simp only [F,G,mem_union,mem_filter]
    constructor
    · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
    · intro h
      have := z.rank_min p h
      by_cases eq : p.card = 4
      · exact Or.inl ⟨h,eq⟩
      · exact Or.inr ⟨h,by omega⟩
  rw [← sum_union z.separate,eq]

theorem parts (x : Site) : load z.F z.w x + load z.G z.w x = load z.s z.w x := by
  simp only [load,star,sum_filter]
  exact z.split_sum _

/-- Split the load on a four into one compulsory intersection per edge,
three additional copies of its own weight, and the off-diagonal charges. -/
private theorem charge (p : Edge) (hp : p ∈ z.F) :
    (∑ q ∈ z.s, (extra p q : ℝ) * z.w q) ≤ 3 * (5 - z.w p) := by
  obtain ⟨ps,rank⟩ := mem_filter.mp hp
  have term (q : Edge) (hq : q ∈ z.s) :
      ((p ∩ q).card : ℝ) * z.w q =
        (extra p q : ℝ) * z.w q + z.w q + (if p = q then 3 * z.w p else 0) := by
    by_cases same : p = q
    · subst q
      norm_num [extra,rank]
      ring
    · have pos : 1 ≤ (p ∩ q).card := card_pos.mpr (z.hi p ps q hq)
      rw [extra,ite_eq_right same,ite_eq_right same,Nat.cast_sub pos,Nat.cast_one]
      ring
  have bound := z.load_bound p
  rw [sum_congr rfl term,sum_add_distrib,sum_add_distrib,rank] at bound
  norm_num [ps] at bound
  linarith [z.hm]

theorem deficit (p : Edge) (hp : p ∈ z.F) : 0 ≤ 5 - z.w p := by
  have nonneg : 0 ≤ ∑ q ∈ z.s, (extra p q : ℝ) * z.w q :=
    sum_nonneg fun q hq => mul_nonneg (Nat.cast_nonneg _) (z.hw q hq)
  linarith [z.charge p hp]

theorem pay (A : Family) (sub : A ⊆ z.F) :
    z.repeatCost A + z.highCost A ≤ 3 * z.D A := by
  have sep : Disjoint A z.G := z.separate.mono_left sub
  have inc : A ∪ z.G ⊆ z.s :=
    union_subset (sub.trans (filter_subset _ _)) (filter_subset _ _)
  unfold repeatCost highCost D
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro p hp
  rw [← sum_union sep]
  exact le_trans (sum_le_sum_of_subset_of_nonneg inc
    (fun q hq _ => mul_nonneg (Nat.cast_nonneg _) (z.hw q hq))) (z.charge p (sub hp))

/-- Every higher edge costs at least five units of load per unit of mass. -/
theorem budget (ten : z.F.card = 10) : z.D z.F + z.S ≤ 5 := by
  have lower : (∑ p ∈ z.s, (p.card : ℝ) * z.w p) ≥
      4 * (∑ p ∈ z.F, z.w p) + 5 * (∑ p ∈ z.G, z.w p) := by
    rw [← z.split_sum, mul_sum, mul_sum]
    apply add_le_add
    · apply sum_le_sum
      intro p hp
      have hr : p.card = 4 := (mem_filter.mp hp).2
      norm_num [hr]
    · apply sum_le_sum
      intro p hp
      have hr : 4 < p.card := (mem_filter.mp hp).2
      have r : (5 : ℝ) ≤ p.card := by exact_mod_cast (show 5 ≤ p.card by omega)
      exact mul_le_mul_of_nonneg_right r (z.hw p (mem_filter.mp hp).1)
  have total := z.sum_loads univ
  simp only [univ_inter] at total
  have mass := z.split_sum z.w
  norm_num [D,S,slack,sum_sub_distrib,ten]
  linarith [z.hm]


end Stars15.Model
end

-- Petals15.lean
section
open Finset
namespace Stars15
namespace Model
variable (z : Model)

theorem petals_mem {x : Site} {p : Edge} :
    p ∈ star z.F x ↔ p ∈ z.F ∧ x ∈ p := mem_filter

private theorem petals_size (x : Site) (p : Edge) (hp : p ∈ star z.F x) :
    ((univ.erase x) ∩ p).card = 3 := by
  obtain ⟨h,hx⟩ := z.petals_mem.mp hp
  have size := (mem_filter.mp h).2
  have eq : univ.erase x ∩ p = p.erase x := by ext; simp
  rw [eq, card_erase_of_mem hx, size]

private theorem petals_sum (x : Site) (g : Edge → ℝ) :
    (∑ y ∈ univ.erase x, load (star z.F x) g y) =
      3 * ∑ p ∈ star z.F x, g p := by
  have l (y : Site) : load (star z.F x) g y = ∑ p ∈ star z.F x, if y ∈ p then g p else 0 :=
    sum_filter _ _
  simp only [l]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [sum_ite_mem, sum_const, nsmul_eq_mul, z.petals_size x p hp]
  norm_num

theorem slots (x : Site) :
    (∑ y ∈ univ.erase x, freq z.F x y) = 3 * deg z.F x := by
  have h := z.petals_sum x (fun _ => 1)
  simp only [load,sum_const,nsmul_eq_mul,mul_one] at h
  unfold freq deg
  exact_mod_cast h

theorem min_lost (x : Site) : 3 * deg z.F x ≤ lost z.F x + 14 := by
  rw [← z.slots x]
  have h := sum_le_sum (s := univ.erase x) (f := freq z.F x)
    (g := fun y => (freq z.F x y - 1) + 1) (fun i _ => by omega)
  rw [sum_add_distrib] at h
  simpa [lost,Site] using h

private theorem petals_inter (x : Site) (p q : Edge) (hp : p ∈ star z.F x)
    (hq : x ∈ q) :
    (∑ y ∈ univ.erase x, if y ∈ p ∧ y ∈ q then (1 : ℕ) else 0) =
       extra p q + if p = q then 3 else 0 := by
  have hx := (z.petals_mem.mp hp).2
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
  have eq : (univ.erase x).filter (fun y => y ∈ p ∧ y ∈ q) = (p ∩ q).erase x := by
    ext; simp
  rw [eq,card_erase_of_mem (mem_inter.mpr ⟨hx,hq⟩)]
  by_cases h : p = q
  · subst q
    simp [extra, (mem_filter.mp (z.petals_mem.mp hp).1).2]
  · simp [extra,h]

theorem high_slots (x : Site) (q : Edge) (hq : q ∈ z.G) (hx : x ∈ q) :
    3 * deg z.F x ≤ 10 + lost z.F x + ∑ p ∈ star z.F x, extra p q := by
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
          have := (mem_filter.mp hq).2
          have := (mem_filter.mp (z.petals_mem.mp hp).1).2
          omega
        rw [z.petals_inter x p q hp hx,ite_eq_right ne,add_zero]
  have count : (∑ y ∈ univ.erase x, if y ∈ q then 0 else (1 : ℕ)) ≤ 10 := by
    have eqn (y : Site) : (if y ∈ q then 0 else (1 : ℕ)) = if y ∉ q then 1 else 0 := by simp
    simp only [eqn]
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    have eq : (univ.erase x).filter (fun y => y ∉ q) = univ \ q := by
      ext i
      simp only [mem_filter,mem_erase,mem_univ,mem_sdiff]
      by_cases hi : i = x <;> simp [hi,hx]
    rw [eq,card_sdiff_of_subset (subset_univ q),card_univ,Fintype.card_fin]
    have := (mem_filter.mp hq).2
    omega
  have h := sum_le_sum (s := univ.erase x) (f := freq z.F x)
    (g := fun y => (if y ∈ q then 0 else 1) + (freq z.F x y - 1) +
        (if y ∈ q then freq z.F x y else 0)) (fun y _ => by split <;> omega)
  rw [sum_add_distrib,sum_add_distrib,e,z.slots] at h
  unfold lost
  omega

private theorem weighted_slots (x : Site) :
    (∑ y ∈ univ.erase x, (freq z.F x y : ℝ) * load (star z.F x) z.w y) =
      z.repeatCost (star z.F x) + 3 * ∑ p ∈ star z.F x, z.w p := by
  let A := star z.F x
  have point (y : Site) : (freq z.F x y : ℝ) * load A z.w y =
      ∑ p ∈ A, ∑ q ∈ A, if y ∈ p ∧ y ∈ q then z.w q else 0 := by
    have e (p : Edge) : (∑ q ∈ A, if y ∈ p ∧ y ∈ q then z.w q else 0) =
        if y ∈ p then load A z.w y else 0 := by
      by_cases h : y ∈ p <;> simp [h,load,star,sum_filter]
    simp only [e,← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  change (∑ y ∈ univ.erase x, (freq z.F x y : ℝ) * load A z.w y) = z.repeatCost A + 3 * ∑ p ∈ A, z.w p
  simp only [point]
  rw [sum_comm]
  unfold repeatCost
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro p hp
  rw [sum_comm]
  have diag : (∑ q ∈ A, if p = q then 3 * z.w q else 0) = 3 * z.w p := by simp [hp]
  rw [← diag,← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  have freqeq := z.petals_inter x p q hp (z.petals_mem.mp hq).2
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one] at freqeq
  rw [← sum_filter,sum_const,nsmul_eq_mul, freqeq]
  by_cases h : p = q <;> simp [h,add_mul]

theorem local_repeat (x : Site) (nn : ∀ p ∈ z.F, 0 ≤ 5 - z.w p)
    (small : z.D (star z.F x) ≤ 10) :
    (10 - z.D (star z.F x)) * lost z.F x ≤ z.repeatCost (star z.F x) ∧
    10 * (lost z.F x : ℝ) ≤ z.repeatCost (star z.F x) + 3 * z.D (star z.F x) := by
  let A := star z.F x
  let b (y : Site) := load A (fun p => 5-z.w p) y
  let L (y : Site) := load A z.w y
  have point (y : Site) :
      (10 - z.D A) * ((freq z.F x y - 1 : ℕ) : ℝ) ≤ (freq z.F x y : ℝ) * L y - L y ∧
      10 * ((freq z.F x y - 1 : ℕ) : ℝ) ≤ (freq z.F x y : ℝ) * L y - L y + b y := by
    let m := freq z.F x y
    have non : 0 ≤ b y := sum_nonneg fun p hp =>
      nn p (z.petals_mem.mp (mem_filter.mp hp).1).1
    have le : b y ≤ z.D A := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun p hp _ => nn p (z.petals_mem.mp hp).1)
    have eq : b y = 5 * (m : ℝ) - L y := by
      unfold b L load
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm]
      rfl
    change (10-z.D A) * ((m-1 : ℕ) : ℝ) ≤ (m : ℝ) * L y - L y ∧
      10 * ((m-1 : ℕ) : ℝ) ≤ (m : ℝ) * L y - L y + b y
    change z.D A ≤ 10 at small
    by_cases h : m ≤ 2
    · obtain h | h | h : m = 0 ∨ m = 1 ∨ m = 2 := by omega
      all_goals constructor <;> norm_num [h] at eq ⊢ <;> linarith
    have hn : (3 : ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    constructor
    · have good : 10 - z.D A ≤ L y := by linarith
      nlinarith only [mul_le_mul_of_nonneg_right good (by linarith : 0 ≤ (m : ℝ)-1)]
    · have good : 0 ≤ 5*((m : ℝ)-1) - b y := by linarith
      nlinarith only [eq,congrArg (fun a => (m : ℝ)*a) eq,
        mul_nonneg (by linarith : 0 ≤ (m : ℝ)-2) good]
  have first := sum_le_sum (s := univ.erase x) (fun y _ => (point y).1)
  have second := sum_le_sum (s := univ.erase x) (fun y _ => (point y).2)
  unfold lost
  simp only [L,b,A,← mul_sum, sum_add_distrib, sum_sub_distrib, z.petals_sum,
    z.weighted_slots, ← Nat.cast_sum] at first second
  unfold D at *
  simp only [sum_sub_distrib] at first ⊢
  constructor <;> linarith
end Model
end Stars15
end

-- Star15.lean
section
open Finset
namespace Stars15.Model
variable (z : Model)

theorem high_nonneg (A : Family) : 0 ≤ z.highCost A :=
  sum_nonneg fun _ _ => sum_nonneg fun q hq =>
    mul_nonneg (Nat.cast_nonneg _) (z.hw q (mem_filter.mp hq).1)

theorem high_total (x : Site) : z.highCost (star z.F x) ≤ z.highCost z.F :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
    sum_nonneg fun q hq => mul_nonneg (Nat.cast_nonneg _) (z.hw q (mem_filter.mp hq).1)

theorem high_lower (x : Site) (c : ℕ) (hc : c + 10 + lost z.F x ≤ 3 * deg z.F x) :
    (c : ℝ) * load z.G z.w x ≤ z.highCost (star z.F x) := by
  unfold highCost
  rw [sum_comm]
  change (c : ℝ) * (∑ q ∈ z.G.filter (fun q => x ∈ q), z.w q) ≤ _
  rw [sum_filter,mul_sum]
  apply sum_le_sum
  intro q hq
  rw [← sum_mul,← Nat.cast_sum]
  have hq0 := z.hw q (mem_filter.mp hq).1
  split
  next hx =>
    apply mul_le_mul_of_nonneg_right _ hq0
    exact_mod_cast (show c ≤ ∑ p ∈ star z.F x, extra p q by
      have := z.high_slots x q hq hx
      omega)
  next => simpa using mul_nonneg (Nat.cast_nonneg (α := ℝ) (∑ p ∈ star z.F x, extra p q)) hq0

theorem high_load (x : Site) : load z.G z.w x =
    24 - 5 * (deg z.F x : ℝ) + z.D (star z.F x) - z.slack x := by
  have h := z.parts x
  unfold slack D deg
  rw [sum_sub_distrib, sum_const,nsmul_eq_mul]
  unfold load at *
  linarith

theorem at_six (x : Site) (six : deg z.F x = 6) :
    20 ≤ 3 * z.D (star z.F x) := by
  by_cases small : z.D (star z.F x) ≤ 10
  · have l : (4:ℝ) ≤ lost z.F x := by
      exact_mod_cast (show 4 ≤ lost z.F x by have := z.min_lost x; omega)
    linarith [(z.local_repeat x z.deficit small).2,
      z.pay (star z.F x) (filter_subset _ _),z.high_nonneg (star z.F x)]
  · linarith

theorem slack_nonneg (x : Site) : 0 ≤ z.slack x := sub_nonneg.mpr (z.hc x)
theorem slack_le (x : Site) : z.slack x ≤ z.S :=
  single_le_sum (f := z.slack) (fun i _ => z.slack_nonneg i) (mem_univ x)
theorem S_nonneg : 0 ≤ z.S := sum_nonneg fun x _ => z.slack_nonneg x
theorem local_le (x : Site) : z.D (star z.F x) ≤ z.D z.F :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p hp _ => z.deficit p hp)

theorem ten_local (ten : z.F.card = 10) (x : Site) :
    deg z.F x ≤ 5 ∧
    (deg z.F x = 5 → 1 ≤ lost z.F x ∧ 3 ≤ 2 * z.slack x ∧ 2 * z.S ≤ 5) ∧
    (deg z.F x = 4 →
      (lost z.F x = 0 → 3 ≤ z.slack x) ∧
      (1 ≤ lost z.F x → z.S ≤ 1) ∧
      (lost z.F x = 1 → 8 ≤ z.highCost z.F)) := by
  let A := star z.F x
  let d := z.D A
  have b := z.budget ten
  have l : d ≤ z.D z.F := z.local_le x
  have s := z.slack_le x
  have d5 : d ≤ 5 := by linarith [z.S_nonneg]
  have paid : z.repeatCost A + z.highCost A ≤ 3*d := z.pay _ (filter_subset _ _)
  have nn := z.high_nonneg A
  have nnG : 0 ≤ load z.G z.w x :=
    sum_nonneg fun q hq => z.hw q (mem_filter.mp (mem_filter.mp hq).1).1
  have gl : load z.G z.w x = 24 - 5 * (deg z.F x : ℝ) + d - z.slack x := z.high_load x
  have rep (a : ℕ) (ha : a ≤ lost z.F x) : (10-d) * a + z.highCost A ≤ 3*d := by
    have h : (10-d) * (lost z.F x : ℝ) ≤ z.repeatCost A :=
      (z.local_repeat x z.deficit (show d ≤ 10 by linarith)).1
    have hh := mul_le_mul_of_nonneg_left (show (a:ℝ) ≤ lost z.F x by exact_mod_cast ha)
      (show 0 ≤ 10-d by linarith)
    linarith
  have gh (a : ℕ) (ha : a + 10 + lost z.F x ≤ 3 * deg z.F x) :
      (a:ℝ) * load z.G z.w x ≤ z.highCost A := z.high_lower x a ha
  constructor
  · by_contra! fail
    have big : (6:ℝ) ≤ deg z.F x := by exact_mod_cast (show 6 ≤ deg z.F x by omega)
    linarith [z.slack_nonneg x]
  constructor
  · intro five
    have hmin := z.min_lost x
    have pos : 1 ≤ lost z.F x := by omega
    rw [five] at gl
    norm_num at gl
    have h1 := rep 1 pos
    norm_num at h1
    refine ⟨pos,?_,by linarith⟩
    by_cases case1 : lost z.F x = 1
    · have h := gh 4 (by omega)
      norm_num at h
      linarith
    by_cases case2 : lost z.F x = 2
    · have h := gh 3 (by omega)
      have hh := rep 2 (by omega)
      norm_num at h hh
      linarith [z.slack_nonneg x]
    by_cases case3 : lost z.F x = 3
    · have h := gh 2 (by omega)
      have hh := rep 3 (by omega)
      norm_num at h hh
      linarith
    have hh := rep 4 (by omega)
    norm_num at hh
    linarith
  · intro four
    rw [four] at gl
    norm_num at gl
    refine ⟨?_,?_,?_⟩
    · intro free
      have h := gh 2 (by omega)
      have hh := rep 0 (by omega)
      norm_num at h hh
      linarith
    · intro pos
      by_cases case1 : lost z.F x = 1
      · have h := gh 1 (by omega)
        have hh := rep 1 pos
        norm_num at h hh
        linarith
      have hh := rep 2 (by omega)
      norm_num at hh
      linarith
    · intro one
      have h := gh 1 (by omega)
      have hh := rep 1 (by omega)
      have tot : z.highCost A ≤ z.highCost z.F := z.high_total x
      norm_num at h hh
      linarith
end Stars15.Model
end

-- Physical15.lean
section
open Finset
namespace Stars15
namespace Model

variable (z : Model)

private def sites (j : ℕ) : Finset Site := univ.filter fun x => deg z.F x = j

private theorem ten_moments (ten : z.F.card = 10) :
    10 + ordered z.F ≤ 4 * (z.sites 4).card + 10 * (z.sites 5).card := by
  have ha : ∀ p ∈ z.F, p.card = 4 := fun _ hp => (mem_filter.mp hp).2
  have hi : ∀ p ∈ z.F, ∀ q ∈ z.F, (p ∩ q).Nonempty :=
    fun p hp q hq => z.hi p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
  have b (x : Site) : deg z.F x * deg z.F x ≤ 3*deg z.F x +
      (if deg z.F x = 4 then 4 else 0) + (if deg z.F x = 5 then 10 else 0) := by
    have h := (z.ten_local ten x).1
    generalize deg z.F x = n at *
    interval_cases n <;> decide
  have tot := sum_le_sum (s := univ) (fun x _ => b x)
  rw [ordered_eq _ ha hi, sum_add_distrib,sum_add_distrib,← mul_sum,sum_deg _ ha,
    ← sum_filter,← sum_filter,sum_const,sum_const,ten] at tot
  simp only [smul_eq_mul] at tot
  unfold sites
  omega

private theorem sum_slack (A : Finset Site) :
    ∑ x ∈ A, z.slack x ≤ z.S :=
  sum_le_sum_of_subset_of_nonneg (subset_univ A) fun i _ _ => z.slack_nonneg i

private theorem sum_missing (A : Finset Site) :
    2 * ∑ x ∈ A, lost z.F x ≤ 3 * ordered z.F := by
  apply le_trans _ (sum_lost _ (fun _ hp => (mem_filter.mp hp).2))
  exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ A))

/-- The ten-four obstruction includes the equality endpoint. Only the fours need be positive. -/
theorem no_ten (pos : ∀ p ∈ z.F, 0 < z.w p) : z.F.card ≠ 10 := by
  intro ten
  have bud := z.budget ten
  have dn : 0 ≤ z.D z.F := sum_nonneg z.deficit
  have five := z.global_bound pos z.deficit (by linarith [z.S_nonneg]) (z.pay z.F Subset.rfl)
  have moments := z.ten_moments ten
  have hi4 (x) (hx : x ∈ z.sites 4) := (z.ten_local ten x).2.2 (mem_filter.mp hx).2
  have hi5 (x) (hx : x ∈ z.sites 5) := (z.ten_local ten x).2.1 (mem_filter.mp hx).2
  have no5 : (z.sites 5).card = 0 := by
    by_contra! h
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨_,slow,stop⟩ := hi5 x hx
    have big : 3 ≤ 2 * z.S := by linarith [z.slack_le x]
    have no4 : (z.sites 4).card = 0 := by
      by_contra! bad
      obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero bad)
      obtain ⟨zero,one,_⟩ := hi4 y hy
      by_cases e : lost z.F y = 0
      · linarith [zero e,z.slack_le y]
      · linarith [one (by omega)]
    have lower := sum_le_sum (s := z.sites 5) (fun y hy => (hi5 y hy).2.1)
    rw [sum_const,nsmul_eq_mul,← mul_sum] at lower
    have bound : ((z.sites 5).card : ℝ) < 2 := by linarith [z.sum_slack (z.sites 5)]
    have c : (z.sites 5).card < 2 := by exact_mod_cast bound
    have miss := z.sum_missing (z.sites 5)
    have nonzero : 1 ≤ ∑ y ∈ z.sites 5, lost z.F y :=
      (hi5 x hx).1.trans (single_le_sum (fun _ _ => Nat.zero_le _) hx)
    omega
  have supply := z.sum_missing (z.sites 4)
  by_cases large : 3 ≤ z.S
  · have h (x) (hx : x ∈ z.sites 4) : 3 ≤ z.slack x := by
      obtain ⟨a,b,_⟩ := hi4 x hx
      by_cases e : lost z.F x = 0
      · exact a e
      · linarith [b (by omega)]
    have tot := sum_le_sum h
    rw [sum_const,nsmul_eq_mul] at tot
    have small : ((z.sites 4).card : ℝ) < 2 := by linarith [z.sum_slack (z.sites 4)]
    have sc : (z.sites 4).card < 2 := by exact_mod_cast small
    omega
  have one (x) (hx : x ∈ z.sites 4) : 1 ≤ lost z.F x := by
    by_contra! h
    linarith [(hi4 x hx).1 (by omega),z.slack_le x]
  by_cases smallJ : ordered z.F ≤ 2
  · have tot := sum_le_sum one
    rw [sum_const,smul_eq_mul,mul_one] at tot
    have stronger : 2 * ∑ x ∈ z.sites 4, lost z.F x ≤ 2 * ordered z.F :=
      le_trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _))) (small_lost z.F smallJ)
    omega
  have two (x) (hx : x ∈ z.sites 4) : 2 ≤ lost z.F x := by
    have j : (3 : ℝ) ≤ ordered z.F := by exact_mod_cast (show 3 ≤ ordered z.F by omega)
    by_contra! h
    have eq : lost z.F x = 1 := by have := one x hx; omega
    linarith [(hi4 x hx).2.2 eq, five.2, z.S_nonneg]
  have tot := sum_le_sum two
  rw [sum_const,smul_eq_mul] at tot
  obtain ⟨lim,_⟩ := five
  omega
end Model

theorem six_real (s : Finset (Finset (Fin 15))) (w : Finset (Fin 15) → ℝ)
    (hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty)
    (hw : ∀ p ∈ s, 0 ≤ w p)
    (hm : 81 ≤ ∑ p ∈ s, w p)
    (hc : ∀ x, (∑ p ∈ s with x ∈ p, w p) ≤ 24)
    (x : Fin 15)
    (six : (s.filter (fun p => p.card = 4 ∧ x ∈ p)).card = 6) :
    20 ≤ 3 * ∑ p ∈ s with p.card = 4 ∧ x ∈ p, (5 - w p) := by
  let z : Model := ⟨s,w,hi,hw,hm,hc⟩
  have he : star z.F x = s.filter (fun p => p.card = 4 ∧ x ∈ p) := by
    ext p
    simp [star,Model.F,z,and_assoc]
  have h : deg z.F x = 6 := by rw [deg,he,six]
  have bound := z.at_six x h
  rw [Model.D,he] at bound
  exact bound

theorem ten_real (s : Finset (Finset (Fin 15))) (w : Finset (Fin 15) → ℝ)
    (hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty)
    (hw : ∀ p ∈ s, 0 ≤ w p)
    (hm : 81 ≤ ∑ p ∈ s, w p)
    (hc : ∀ x, (∑ p ∈ s with x ∈ p, w p) ≤ 24)
    (pos : ∀ p ∈ s, p.card = 4 → 0 < w p) :
    (s.filter (fun p => p.card = 4)).card ≠ 10 := by
  let z : Model := ⟨s,w,hi,hw,hm,hc⟩
  exact z.no_ten (fun p hp => pos p (mem_filter.mp hp).1 (mem_filter.mp hp).2)

end Stars15
end
