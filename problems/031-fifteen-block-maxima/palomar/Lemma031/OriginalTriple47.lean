module

public import Lemma031.OriginalStar47

@[expose] public section

open Finset
namespace Stars15.Envelope

private theorem third {B : Edge} (size : B.card = 3) {x y : Site}
    (hx : x ∈ B) (hy : y ∈ B) (xy : x ≠ y) :
    ∃ z ∈ B, x ≠ z ∧ y ≠ z ∧ B = {x,y,z} := by
  have hye : y ∈ B.erase x := mem_erase.mpr ⟨xy.symm,hy⟩
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((B.erase x).erase y).card by
    rw [card_erase_of_mem hye,card_erase_of_mem hx,size]; decide)
  obtain ⟨zy,ze⟩ := mem_erase.mp hz
  obtain ⟨zx,zb⟩ := mem_erase.mp ze
  refine ⟨z,zb,zx.symm,zy.symm,?_⟩
  symm
  apply eq_of_subset_of_card_le
  · intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  · simp [size,xy,zx.symm,zy.symm]

namespace Rows
variable {F : Family} (h : Rows F)
include h

theorem forced {x : Site} (dx : deg F x = 4) {B : Edge} (size : B.card = 3)
    (hit : ∀ p ∈ F, (B ∩ p).Nonempty) : x ∈ B := by
  by_contra out
  have := (h.outside hit out).1
  omega

/-- If z in a hitting triple with x has degree at most three, then the third
label y has degree four. The triple uses exactly six incidences on x's four
rows and five more on the remaining rows, forcing a row through x,y,z. -/
theorem rigid {x y z : Site} (dx : deg F x = 4)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (small : deg F z ≤ 3)
    (hit : ∀ p ∈ F, (({x,y,z} : Edge) ∩ p).Nonempty) :
    deg F y = 4 ∧ deg F z = 3 ∧ ∃ p ∈ F, x ∈ p ∧ y ∈ p ∧ z ∈ p := by
  let B : Edge := {x,y,z}
  let m (p : Edge) := (B ∩ p).card
  have low (p : Edge) (hp : p ∈ F) : 1 ≤ m p := card_pos.mpr (hit p hp)
  have full : ∑ p ∈ F, m p = 4 + (deg F y + deg F z) := by
    unfold m B
    rw [Inverse.incidences_one]
    simp [xy,xz,yz,dx]
  have count := sum_le_sum low
  rw [sum_const, smul_eq_mul, h.nine, full] at count
  have bound := h.degree_cap y
  have activeY : y ∈ active F := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have activeZ : z ∈ active F := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have onX : ∑ p ∈ star F x, m p = 6 := by
    unfold m B
    rw [star_incidence]
    simp [xy,xz,yz,freq_self_row,dx,h.star_full dx activeY xy.symm,h.star_full dx activeZ xz.symm]
  have sub : star F x ⊆ F := filter_subset _ _
  have split : (∑ p ∈ F \ star F x, m p) + 6 = 4 + (deg F y + deg F z) := by
    rw [←onX, sum_sdiff sub, full]
  have one (p : Edge) (hp : p ∈ F \ star F x) : 1 ≤ m p :=
    low p (mem_sdiff.mp hp).1
  have lower := sum_le_sum one
  have nrest : ∑ _ ∈ F \ star F x, (1 : ℕ) = 5 := by
    rw [sum_const, smul_eq_mul, card_sdiff_of_subset sub, h.nine, show (star F x).card = 4 from dx]
  rw [nrest] at lower
  have dy : deg F y = 4 := by omega
  have dz : deg F z = 3 := by omega
  have exactOne : ∀ p ∈ F \ star F x, 1 = m p :=
    (sum_eq_sum_iff_of_le one).mp (by rw [nrest]; omega)
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < freq F y z by
    rw [h.star_full dy activeZ yz.symm]; decide)
  obtain ⟨yp,zp⟩ := mem_filter.mp hp
  obtain ⟨pf,py⟩ := mem_filter.mp yp
  refine ⟨dy,dz,p,pf,?_,py,zp⟩
  by_contra out
  have outside : p ∈ F \ star F x :=
    mem_sdiff.mpr ⟨pf, fun hx => out (mem_filter.mp hx).2⟩
  have le : (B ∩ p).card ≤ 1 := (exactOne p outside).ge
  exact yz (card_le_one.mp le y (mem_inter.mpr ⟨by simp [B],py⟩)
    z (mem_inter.mpr ⟨by simp [B],zp⟩))

/-- Two different hitting triples would force a row with degree sum 14. -/
theorem unique_triple {x : Site} (dx : deg F x = 4) {B C : Edge}
    (b : B.card = 3) (hb : ∀ p ∈ F, (B ∩ p).Nonempty)
    (c : C.card = 3) (hc : ∀ p ∈ F, (C ∩ p).Nonempty) : B = C := by
  have xb := h.forced dx b hb
  have xc := h.forced dx c hc
  by_contra ne
  have bad : ¬ B ⊆ C := fun sub => ne (eq_of_subset_of_card_le sub (by omega))
  obtain ⟨z,diff⟩ := sdiff_nonempty.mpr bad
  obtain ⟨zb,zc⟩ := mem_sdiff.mp diff
  have xz : x ≠ z := fun e => zc (e ▸ xc)
  obtain ⟨y,_,xy,zy,eb⟩ := third b xb zb xz
  have order : ({x,z,y} : Edge) = {x,y,z} := by ext; simp [or_comm]
  rw [order] at eb
  obtain ⟨dy,dz,p,pf,xp,yp,zp⟩ := h.rigid dx xy xz zy.symm
    ((h.outside hc zc).1.trans c.le) (eb ▸ hb)
  have yc := h.forced dy c hc
  obtain ⟨w,wc,xw,yw,ec⟩ := third c xc yc xy
  have zw : z ≠ w := fun e => zc (e.symm ▸ wc)
  have wb : w ∉ B := by simp [eb,xw.symm,yw.symm,zw.symm]
  obtain ⟨_,dw,q,qf,xq,yq,wq⟩ := h.rigid dx xy xw yw
    ((h.outside hb wb).1.trans b.le) (ec ▸ hc)
  have same : p = q := card_le_one.mp (h.pair_le xy.symm)
    p (mem_filter.mpr ⟨mem_filter.mpr ⟨pf,xp⟩,yp⟩)
    q (mem_filter.mpr ⟨mem_filter.mpr ⟨qf,xq⟩,yq⟩)
  subst q
  have sub : ({x,y,z,w} : Edge) ⊆ p := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  have gap := sum_le_sum_of_subset (f := deg F) sub
  rw [h.row_sum p pf] at gap
  simp [xy,xz,xw,zy.symm,yw,zw,dx,dy,dz,dw] at gap

end Rows

/-- Degree-four geometry for a literal family of nine physical four-sets.
A transversal need not be assumed active or supplied in advance. -/
theorem original_star (F : Family) (nine : F.card = 9) (four : ∀ p ∈ F, p.card = 4)
    (linear : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → (p ∩ q).card = 1)
    (x : Site) (dx : deg F x = 4) :
    (active F).card = 13 ∧
    ∀ B C : Edge, B.card = 3 → (∀ p ∈ F, (B ∩ p).Nonempty) →
      C.card = 3 → (∀ p ∈ F, (C ∩ p).Nonempty) → B = C := by
  have h : Rows F := ⟨nine,four,linear⟩
  exact ⟨h.thirteen dx, fun _ _ b hb c hc => h.unique_triple dx b hb c hc⟩

end Stars15.Envelope
