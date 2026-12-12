import Core47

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
