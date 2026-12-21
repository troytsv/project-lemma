import Shape78

open Finset
namespace Stars15.Small

open Envelope Envelope.Original

/-- Double count all incidences and the surplus on each four-set. -/
private theorem budget (s : Family) (w : Edge → ℝ) (k : ℝ)
    (cp : 0 < k) (nn : ∀ p ∈ s, 0 ≤ w p)
    (hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty) (cap : ∀ i, load s w i ≤ k)
    (high : 3*k < ∑ p ∈ s, w p) :
    5*(∑ p ∈ s, w p) ≤ 15*k + ∑ p ∈ fours s, w p ∧
    ∀ p ∈ fours s, 3*w p ≤ 4*k - ∑ p ∈ s, w p := by
  have lower (p : Edge) (ps : p ∈ s) :
      5*w p ≤ (p.card:ℝ)*w p + (if p.card = 4 then w p else 0) := by
    have m := extra_cap hi nn cap ps (empty_subset _) 0 (by simp)
    have rank : 4 ≤ p.card := by
      by_contra! small
      have size : (p.card:ℝ) ≤ 3 := by exact_mod_cast (show p.card ≤ 3 by omega)
      simp only [sum_empty, mul_zero, add_zero] at m
      linarith [mul_le_mul_of_nonneg_right size cp.le]
    split
    · next e => rw [e]; norm_num; linarith
    · next ne =>
        rw [add_zero]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (show 5 ≤ p.card by omega)) (nn p ps)
  have l := sum_le_sum lower
  rw [← mul_sum,sum_add_distrib,← sum_filter] at l
  have top := total_cap cap univ
  simp only [univ_inter,card_univ,Fintype.card_fin] at top
  norm_num at top
  have one (p : Edge) (hp : p ∈ fours s) : (∑ q ∈ s, w q) + 3*w p ≤ 4*k := by
    obtain ⟨ps,pc⟩ := mem_filter.mp hp
    have t := extra_cap hi nn cap ps (singleton_subset_iff.mpr ps) 3 (by
      intro q hq
      rw [mem_singleton.mp hq,inter_self,pc])
    rw [sum_singleton,pc] at t
    norm_num at t
    exact t
  refine ⟨?_,fun p hp => ?_⟩
  · unfold fours
    linarith
  linarith [one p hp]

/-- Eight or fewer four-sets. No classification is used for this bound. -/
theorem cap_eight (s : Family) (w : Edge → ℝ) (k : ℝ)
    (cp : 0 < k) (nn : ∀ p ∈ s, 0 ≤ w p)
    (hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty)
    (cap : ∀ i, load s w i ≤ k) (few : (fours s).card ≤ 8) :
    23*(∑ p ∈ s, w p) ≤ 77*k := by
  by_contra! high
  obtain ⟨l,one⟩ := budget s w k cp nn hi cap (by linarith)
  have some : (fours s).Nonempty := by
    by_contra no
    have empty := not_nonempty_iff_eq_empty.mp no
    rw [empty,sum_empty] at l
    linarith
  obtain ⟨p,hp⟩ := some
  have g := sum_le_sum one
  have enough : 0 ≤ 4*k - ∑ r ∈ s, w r := by
    linarith [one p hp,nn _ (mem_filter.mp hp).1]
  rw [← mul_sum,sum_const,nsmul_eq_mul] at g
  have bound := g.trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast few : ((fours s).card:ℝ) ≤ 8) enough)
  linarith

theorem at_eight (s : Family) (w : Edge → ℝ) (k : ℝ)
    (cp : 0 < k) (pos : ∀ p ∈ s, 0 < w p)
    (hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty) (cap : ∀ i, load s w i ≤ k)
    (big : 77*k ≤ 23 * ∑ p ∈ s, w p) (few : (fours s).card = 8) :
    23*(∑ p ∈ s, w p) = 77*k ∧
    ∀ p ∈ fours s, 23*w p = 5*k ∧ ∀ q ∈ s, q ≠ p → (p ∩ q).card = 1 := by
  have nn := fun p hp => (pos p hp).le
  have eq := le_antisymm (cap_eight s w k cp nn hi cap few.le) big
  obtain ⟨l,one⟩ := budget s w k cp nn hi cap (by linarith)
  have tight := (sum_eq_sum_iff_of_le one).mp (by
    apply le_antisymm (sum_le_sum one)
    rw [←mul_sum,sum_const,nsmul_eq_mul,few]
    norm_num
    linarith)
  refine ⟨eq,?_⟩
  intro p hp
  have press := tight p hp
  refine ⟨by linarith,?_⟩
  obtain ⟨ps,pc⟩ := mem_filter.mp hp
  have lo (q : Edge) (hq : q ∈ s) :
      w q + (if p = q then 3*w p else 0) ≤ ((p ∩ q).card:ℝ) * w q := by
    by_cases e : p = q
    · subst q
      rw [inter_self,pc,ite_eq_left rfl]
      norm_num
      linarith
    rw [ite_eq_right e,add_zero]
    exact le_mul_of_one_le_left (nn q hq)
      (by exact_mod_cast (show 1 ≤ (p ∩ q).card from card_pos.mpr (hi p ps q hq)))
  have all := (sum_eq_sum_iff_of_le lo).mp (by
    apply le_antisymm (sum_le_sum lo)
    have b := total_cap cap p
    rw [pc] at b
    norm_num at b
    rw [sum_add_distrib,sum_ite_eq,ite_eq_left ps]
    linarith)
  intro q qs ne
  have a := all q qs
  rw [ite_eq_right ne.symm,add_zero] at a
  have h : ((p ∩ q).card:ℝ) = 1 := mul_right_cancel₀ (pos q qs).ne' (by rw [one_mul];exact a.symm)
  exact_mod_cast h

/-- Above 77/23 all nine rows must have positive weight. -/
theorem nine_forced (s : Family) (w : Edge → ℝ) (k : ℝ)
    (cp : 0 < k) (pos : ∀ p ∈ s, 0 < w p)
    (hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty)
    (cap : ∀ i, load s w i ≤ k) (large : 77*k < 23 * ∑ p ∈ s, w p) :
    (fours s).card = 9 ∧
      (∀ p ∈ fours s, ∀ q ∈ fours s, p ≠ q → (p ∩ q).card = 1) ∧
      (active (fours s)).card = 12 ∧ (∀ i ∈ active (fours s), deg (fours s) i = 3) ∧
      ∀ p : Edge, p.card = 4 → (∀ q ∈ s, (p ∩ q).Nonempty) → p ∈ fours s := by
  have nn := fun p hp => (pos p hp).le
  have many : 9 ≤ (fours s).card := by
    by_contra! few
    exact large.not_ge (cap_eight s w k cp nn hi cap (by omega))
  obtain ⟨_,G,_,_,_,_,gc,_,lin,act,deg3,cl⟩ :=
    shape s w k cp nn (fun p hp _ q hq _ => hi p hp q hq) cap (by linarith)
  have sub : fours s ⊆ G := by
    intro p hp
    obtain ⟨ps,c⟩ := mem_filter.mp hp
    exact cl p c (fun q hq _ => hi p ps q hq)
  have eq := eq_of_subset_of_card_le sub (gc.le.trans many)
  rw [eq]
  exact ⟨gc,lin,act,deg3,fun p pc hit => cl p pc (fun q hq _ => hit q hq)⟩

end Stars15.Small
