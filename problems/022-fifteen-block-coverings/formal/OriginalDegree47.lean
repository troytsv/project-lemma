import OriginalMass47

open Finset
namespace Stars15.Envelope

/-- All members of triples s F contain the same three active sites. -/
theorem Rows.shared {s F : Family} (h : Rows F) (sub : F ⊆ s)
    (hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty) {x : Site} (dx : deg F x = 4)
    {p q : Edge} (hp : p ∈ triples s F) (hq : q ∈ triples s F) :
    active F ∩ p = active F ∩ q := by
  obtain ⟨ps,pc⟩ := mem_filter.mp hp
  obtain ⟨qs,qc⟩ := mem_filter.mp hq
  exact h.unique_triple dx pc (trim_hits (fun r hr => hi p ps r (sub hr)))
    qc (trim_hits (fun r hr => hi q qs r (sub hr)))

/-- At this density a degree-four label would force all patterns having
three active sites to be one and the same overweight five-set. -/
theorem Rows.no_four {s F : Family} (h : Rows F) {w : Edge → ℝ} {C : ℝ}
    (sub : F ⊆ s) (hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty)
    (pos : ∀ q ∈ s, 0 < w q) (cap : ∀ i, load s w i ≤ C)
    (cp : 0 < C) (high : 57 * C < 17 * ∑ q ∈ s, w q)
    {x : Site} (dx : deg F x = 4) : False := by
  have dim := h.thirteen dx
  have many := h.triple_mass sub hi pos cap
  rw [dim] at many
  norm_num at many
  have subset : triples s F ⊆ s := filter_subset _ _
  have size (p : Edge) (hp : p ∈ triples s F) : 5 ≤ p.card := by
    have contact (q : Edge) (hq : q ∈ triples s F) : 2 + 1 ≤ (p ∩ q).card := by
      have subsetPQ : active F ∩ p ⊆ p ∩ q := by
        intro i hip
        exact mem_inter.mpr ⟨(mem_inter.mp hip).2,
          (mem_inter.mp (show i ∈ active F ∩ q by rw [←h.shared sub hi dx hp hq]; exact hip)).2⟩
      have lower := card_le_card subsetPQ
      rw [(mem_filter.mp hp).2] at lower
      exact lower
    have upper := extra_cap hi pos cap (subset hp) subset 2 contact
    norm_num at upper
    by_contra! small
    have lim := mul_le_mul_of_nonneg_right
      (show (p.card : ℝ) ≤ 4 by exact_mod_cast (show p.card ≤ 4 by omega)) cp.le
    linarith
  have exist : (triples s F).Nonempty := by
    by_contra empty
    rw [not_nonempty_iff_eq_empty.mp empty, sum_empty] at many
    linarith
  obtain ⟨p,hp⟩ := exist
  let carrier := (active F ∩ p) ∪ (univ \ active F)
  have small : carrier.card ≤ 5 := by
    have lim := card_union_le (active F ∩ p) (univ \ active F)
    rw [(mem_filter.mp hp).2,card_sdiff_of_subset (subset_univ _),dim,card_univ,
        Fintype.card_fin] at lim
    exact lim
  have same (q : Edge) (hq : q ∈ triples s F) : q = carrier := by
    refine eq_of_subset_of_card_le ?_ (small.trans (size q hq))
    intro i hq'
    by_cases a : i ∈ active F
    · apply mem_union_left
      rw [h.shared sub hi dx hp hq]
      exact mem_inter.mpr ⟨a,hq'⟩
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,a⟩)
  have pc : p.card = 5 := le_antisymm (by rw [same p hp]; exact small) (size p hp)
  have final := extra_cap hi pos cap (subset hp) subset 4 (by
    intro q hq
    rw [(same q hq).trans (same p hp).symm, inter_self,pc])
  rw [pc] at final
  norm_num at final
  linarith

/-- Physical form of the degree bound. Only the chosen rows have specified
cardinalities. No cardinality bound or tightness is assumed on s. -/
theorem original_degree_cap (s : Family) (w : Edge → ℝ)
    (hi : ∀ p ∈ s, ∀ q ∈ s, (p ∩ q).Nonempty) (pos : ∀ p ∈ s, 0 < w p)
    (cap : ∀ x : Site, load s w x ≤ 93/4) (mass : 78 ≤ ∑ p ∈ s, w p)
    (F : Family) (sub : F ⊆ s) (nine : F.card = 9)
    (four : ∀ p ∈ F, p.card = 4)
    (linear : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → (p ∩ q).card = 1)
    (x : Site) : deg F x ≤ 3 := by
  have h : Rows F := ⟨nine,four,linear⟩
  have bound := h.degree_cap x
  by_contra! large
  exact h.no_four sub hi pos cap (by norm_num) (by linarith)
    (show deg F x = 4 by omega)

end Stars15.Envelope
