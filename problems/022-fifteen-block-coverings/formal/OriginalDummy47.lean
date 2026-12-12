import OriginalCharge47

open Finset
namespace Stars15.Envelope.Original

variable {s F : Family} {w : Edge → ℝ}

theorem short_site {p : Edge} (hp : p ∈ short s F) :
    ∃ d ∈ p, d ∉ active F := by
  obtain ⟨ht,pc⟩ := mem_filter.mp hp
  have b := (mem_filter.mp ht).2
  by_contra! sub
  have a : p ⊆ active F := fun d hd => sub d hd
  rw [inter_eq_right.mpr a,pc] at b
  contradiction

theorem short_form {p : Edge} {d : Site} (hp : p ∈ short s F)
    (dp : d ∈ p) (out : d ∉ active F) : p = insert d (active F ∩ p) := by
  obtain ⟨ht,pc⟩ := mem_filter.mp hp
  have b := (mem_filter.mp ht).2
  symm
  exact eq_of_subset_of_card_le (insert_subset dp inter_subset_right)
    (by rw [card_insert_of_notMem (fun h => out (mem_inter.mp h).1),b,pc])

variable (h : Original s F w)
include h

/-- Each inactive label is missed by some pattern with three active sites.
The inequality in fact holds for an arbitrary label. -/
theorem miss (d : Site) : ∃ q ∈ triples s F, d ∉ q := by
  by_contra! all
  have sub : triples s F ⊆ star s d := by
    intro q hq
    exact mem_filter.mpr ⟨(mem_filter.mp hq).1, all q hq⟩
  have le : (∑ q ∈ triples s F, w q) ≤ load s w d :=
    sum_le_sum_of_subset_of_nonneg sub (fun q hq _ => (h.pos q (mem_filter.mp hq).1).le)
  linarith [h.many,h.cap d]

theorem equal_or_site {p q : Edge} {d : Site} (hp : p ∈ short s F)
    (dp : d ∈ p) (out : d ∉ active F) (hq : q ∈ triples s F) :
    active F ∩ p = active F ∩ q ∨ d ∈ q := by
  have pt := (mem_filter.mp hp).1
  rcases h.parts pt hq with eq | dis
  · exact Or.inl eq
  right
  obtain ⟨x,hx⟩ := h.hi p (mem_filter.mp pt).1 q (mem_filter.mp hq).1
  obtain ⟨xp,xq⟩ := mem_inter.mp hx
  have xp' : x ∈ insert d (active F ∩ p) := by rw [← short_form hp dp out]; exact xp
  rcases mem_insert.mp xp' with eq | mem
  · exact eq ▸ xq
  · exact (disjoint_left.mp dis mem (mem_inter.mpr ⟨(mem_inter.mp mem).1,xq⟩)).elim

/-- If two fours have different active triples then both must use the same
remaining label d. A pattern missing d would have to realize both triples. -/
theorem same_short {p q : Edge} (hp : p ∈ short s F) (hq : q ∈ short s F) :
    active F ∩ p = active F ∩ q := by
  obtain ⟨d,dp,out⟩ := short_site hp
  obtain ⟨r,hr,dr⟩ := h.miss d
  rcases h.equal_or_site hp dp out (mem_filter.mp hq).1 with eq | dq
  · exact eq
  have pr := (h.equal_or_site hp dp out hr).resolve_right dr
  have qr := (h.equal_or_site hq dq out hr).resolve_right dr
  exact pr.trans qr.symm

theorem at_most_three {p : Edge} (hp : p ∈ short s F) : (short s F).card ≤ 3 := by
  let U := univ \ active F
  have lim : U.card = 3 := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,h.rows.twelve h.deg_le]
  have sub : short s F ⊆ U.image (fun d => insert d (active F ∩ p)) := by
    intro q hq
    obtain ⟨d,dq,out⟩ := short_site hq
    refine mem_image.mpr ⟨d,mem_sdiff.mpr ⟨mem_univ _,out⟩,?_⟩
    exact (congrArg (insert d) (h.same_short hp hq)).trans (short_form hq dq out).symm
  exact (card_le_card sub).trans (card_image_le.trans lim.le)

/-- Charge all patterns outside the class to d, and charge p a second time.
These are distinct physical patterns since p belongs to the class. -/
theorem outside_mass {p : Edge} (hp : p ∈ short s F) :
    (∑ q ∈ triples s F, w q) + w p ≤ (∑ q ∈ classOf s F p, w q) + 93/4 := by
  obtain ⟨d,dp,out⟩ := short_site hp
  let G := classOf s F p
  have pg : p ∈ G := mem_filter.mpr ⟨(mem_filter.mp hp).1,rfl⟩
  have diff : p ∉ triples s F \ G := fun hd => (mem_sdiff.mp hd).2 pg
  have sub : insert p (triples s F \ G) ⊆ star s d := by
    intro q hq
    rcases mem_insert.mp hq with eq | mem
    · subst q
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).1,dp⟩
    obtain ⟨qt,qg⟩ := mem_sdiff.mp mem
    refine mem_filter.mpr ⟨(mem_filter.mp qt).1,?_⟩
    exact (h.equal_or_site hp dp out qt).resolve_left
      (fun eq => qg (mem_filter.mpr ⟨qt,eq.symm⟩))
  have bound : (∑ q ∈ insert p (triples s F \ G), w q) ≤ load s w d :=
    sum_le_sum_of_subset_of_nonneg sub (fun q hq _ => (h.pos q (mem_filter.mp hq).1).le)
  rw [sum_insert diff] at bound
  have eq : (∑ q ∈ triples s F \ G, w q) + (∑ q ∈ G, w q) =
      (∑ q ∈ triples s F, w q) := sum_sdiff (filter_subset _ _)
  change _ ≤ (∑ q ∈ G, w q) + _
  linarith [h.cap d]

theorem no_short : short s F = ∅ := by
  by_contra ne
  obtain ⟨p,hp,maximal⟩ := exists_max_image (short s F) w (nonempty_iff_ne_empty.mpr ne)
  have upper := sum_le_sum maximal
  rw [sum_const,nsmul_eq_mul] at upper
  have size : ((short s F).card : ℝ) ≤ 3 := by exact_mod_cast h.at_most_three hp
  have pos := h.pos p (mem_filter.mp (mem_filter.mp hp).1).1
  have lim := mul_le_mul_of_nonneg_right size pos.le
  linarith [h.outside_mass hp,h.charge (mem_filter.mp hp).1,h.many,h.four_mass]

end Stars15.Envelope.Original
