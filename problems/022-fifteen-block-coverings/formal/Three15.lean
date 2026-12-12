import Physical15

open Finset
namespace Stars15.Model

variable (z : Model)

/-- Each repeated contact has two orders. Here parity also follows from
the degree-square formula, since the sum of the degrees is even. -/
private theorem three_parity (t : z.F.card = 11) (bd : ordered z.F ≤ 3) :
    ordered z.F ≤ 2 := by
  have four : ∀ p ∈ z.F, p.card = 4 := fun _ hp => (mem_filter.mp hp).2
  have inter : ∀ p ∈ z.F, ∀ q ∈ z.F, (p ∩ q).Nonempty :=
    fun p hp q hq => z.hi p (mem_filter.mp hp).1 q (mem_filter.mp hq).1
  have eq : (∑ x, deg z.F x * deg z.F x) = (∑ x, deg z.F x) +
      2 * ∑ x, deg z.F x * (deg z.F x - 1) / 2 := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    have le : deg z.F x ≤ 11 := (card_le_card (show star z.F x ⊆ z.F from
      filter_subset _ _)).trans t.le
    generalize deg z.F x = n at le ⊢
    interval_cases n <;> decide
  rw [ordered_eq _ four inter,sum_deg _ four,t] at eq
  omega

/-- A repeated pair weighs at least 13/2 in the small-deficit case.
The global budget therefore allows just one unordered unit. -/
private theorem three_ordered (t : z.F.card = 11) (d : z.D z.F ≤ 7/2) :
    ordered z.F ≤ 2 := by
  have pair (p : Edge) (hp : p ∈ z.F) (q : Edge) (hq : q ∈ z.F) :
      13 * (extra p q : ℝ) ≤ 2 * ((extra p q : ℝ) * z.w p) +
        2 * ((extra p q : ℝ) * z.w q) := by
    by_cases he : p = q
    · simp [extra,he]
    have sub : ({p,q} : Family) ⊆ z.F := by simp [insert_subset_iff,hp,hq]
    have cost : (∑ u ∈ ({p,q} : Family), (5-z.w u)) ≤ z.D z.F :=
      sum_le_sum_of_subset_of_nonneg sub (fun u hu _ => z.deficit u hu)
    rw [sum_pair he] at cost
    have gap : 0 ≤ 2*z.w p + 2*z.w q - 13 := by linarith only [d,cost]
    linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (extra p q)) gap]
  have flip : (∑ p ∈ z.F, ∑ q ∈ z.F, (extra p q : ℝ) * z.w p) = z.repeatCost z.F := by
    rw [sum_comm,repeatCost]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro q _
    by_cases h : p = q
    · subst q; rfl
    · simp only [extra,ite_eq_right h,ite_eq_right (Ne.symm h),inter_comm q p]
  have total := sum_le_sum fun p hp => sum_le_sum (pair p hp)
  simp only [sum_add_distrib,← mul_sum,flip,← Nat.cast_sum] at total
  change 13 * (ordered z.F : ℝ) ≤ 2 * z.repeatCost z.F + 2 * z.repeatCost z.F at total
  apply z.three_parity t
  by_contra! bad
  have four : (4 : ℝ) ≤ ordered z.F := by exact_mod_cast (show 4 ≤ ordered z.F by omega)
  linarith only [d,four,total,z.pay z.F Subset.rfl,z.high_nonneg z.F]

/-- Even one omitted site uses at least 5/2 four-deficit and 3/2 slack. -/
private theorem three_omitted (cap : z.D z.F + z.S ≤ 10) (d : z.D z.F ≤ 7/2)
    (x : Site) (empty : star z.G x = ∅) (five : 5 ≤ deg z.F x) :
    1 ≤ lost z.F x ∧ 4 ≤ z.D z.F + z.S := by
  have one : 1 ≤ lost z.F x := by have := z.min_lost x; omega
  have le := z.local_le x
  have small : z.D (star z.F x) ≤ 10 := by linarith only [le,cap,z.S_nonneg]
  have rep := (z.local_repeat x z.deficit small).1
  have unit : (1 : ℝ) ≤ lost z.F x := by exact_mod_cast one
  have dx : 5 ≤ 2 * z.D (star z.F x) := by
    linarith only [rep,mul_le_mul_of_nonneg_left unit (sub_nonneg.mpr small),
      z.pay (star z.F x) (filter_subset _ _),z.high_nonneg (star z.F x)]
  have e := z.high_load x
  rw [load,empty,sum_empty] at e
  have f : deg z.F x = 5 := by
    by_contra bad
    have six : (6 : ℝ) ≤ deg z.F x := by exact_mod_cast (show 6 ≤ deg z.F x by omega)
    linarith only [e,le,d,six,z.slack_nonneg x]
  rw [f] at e
  norm_num at e
  exact ⟨one,by linarith only [e,le,dx,z.slack_le x]⟩

/-- Pairwise intersection with no common triple saves at least three
incidences in the union. Its complement consists of omitted sites. -/
private theorem three_union (h : z.G.card = 3) (big : 24 < ∑ q ∈ z.G, z.w q) :
    ∃ u : Edge, 18 ≤ u.card + (∑ q ∈ z.G, q.card) ∧
      ∀ x ∈ u, star z.G x = ∅ := by
  obtain ⟨a,b,c,hab,hac,hbc,hg⟩ := card_eq_three.mp h
  have ha : a ∈ z.s := (mem_filter.mp (show a ∈ z.G by simp [hg])).1
  have hb : b ∈ z.s := (mem_filter.mp (show b ∈ z.G by simp [hg])).1
  have hc : c ∈ z.s := (mem_filter.mp (show c ∈ z.G by simp [hg])).1
  obtain ⟨x,hx⟩ := z.hi a ha c hc
  obtain ⟨y,hy⟩ := z.hi b hb c hc
  obtain ⟨hxa,hxc⟩ := mem_inter.mp hx
  obtain ⟨hyb,hyc⟩ := mem_inter.mp hy
  have ne : x ≠ y := by
    rintro rfl
    have all : star z.G x = z.G := by
      apply filter_true_of_mem
      intro p hp
      simp only [hg,mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl|rfl <;> assumption
    have gl := z.parts x
    have non : 0 ≤ load z.F z.w x :=
      sum_nonneg fun p hp => z.hw p (mem_filter.mp (mem_filter.mp hp).1).1
    rw [show load z.G z.w x = ∑ q ∈ z.G, z.w q by rw [load,all]] at gl
    linarith only [gl,non,big,z.hc x]
  have sub : ({x,y} : Edge) ⊆ (a ∪ b) ∩ c := by
    simp [insert_subset_iff,hxa,hyb,hxc,hyc]
  have two : 2 ≤ ((a ∪ b) ∩ c).card := by simpa [ne] using card_le_card sub
  refine ⟨univ \ ((a ∪ b) ∪ c),?_,?_⟩
  · have one := card_pos.mpr (z.hi a ha b hb)
    have := card_union_add_card_inter a b
    have := card_union_add_card_inter (a ∪ b) c
    have eq : (∑ q ∈ z.G, q.card) = a.card + b.card + c.card := by
      simp [hg,hab,hac,hbc,add_assoc]
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,eq]
    omega
  intro i hi
  have hout := (mem_sdiff.mp hi).2
  apply filter_false_of_mem
  intro p hp
  simp only [hg,mem_insert,mem_singleton] at hp
  simp only [mem_union,not_or] at hout
  rcases hp with rfl|rfl|rfl <;> tauto

/-- Three high edges leave at least two omitted sites. If the rank sum
is fifteen they leave three, exceeding the total possible repeated contacts.
Otherwise even one omitted site exceeds the combined slack and deficit. -/
theorem three_outside (t : z.F.card = 11) (h : z.G.card = 3)
    (big : 24 < ∑ q ∈ z.G, z.w q) (cap : z.D z.F + z.S ≤ 10)
    (low : (∑ q ∈ z.G, q.card) ≤ 16) (d : z.D z.F ≤ 7/2)
    (alt : (∑ q ∈ z.G, q.card) ≤ 15 ∨ z.D z.F + z.S ≤ 7/2)
    (out : ∀ x, star z.G x = ∅ → 5 ≤ deg z.F x) : False := by
  obtain ⟨u,hu,hmiss⟩ := z.three_union h big
  have localBound (x : Site) (hx : x ∈ u) :=
    z.three_omitted cap d x (hmiss x hx) (out x (hmiss x hx))
  rcases alt with few | small
  · have one := sum_le_sum (s := u) fun x hx => (localBound x hx).1
    rw [sum_const,smul_eq_mul,mul_one] at one
    have upper : (∑ x ∈ u, lost z.F x) ≤ ∑ x, lost z.F x := sum_le_sum_of_subset (subset_univ u)
    have j := z.three_ordered t d
    have := small_lost z.F j
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < u.card by omega)
  linarith only [small,(localBound x hx).2]

end Stars15.Model
