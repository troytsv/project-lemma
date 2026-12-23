module

public import Lemma031.Incidence78

@[expose] public section

open Finset
namespace Stars15.Envelope

/-- Rows are the nine chosen sets. These hypotheses say nothing about the
weights, the other sets, or tightness. -/
structure Rows (F : Family) : Prop where
  nine : F.card = 9
  four : ∀ p ∈ F, p.card = 4
  linear : ∀ p ∈ F, ∀ q ∈ F, p ≠ q → (p ∩ q).card = 1

def active (F : Family) : Edge := univ.filter fun x => 0 < deg F x

/-- Count pairs of a row containing x and a member of B on that row. -/
theorem star_incidence (F : Family) (x : Site) (B : Edge) :
    (∑ p ∈ star F x, (B ∩ p).card) = ∑ y ∈ B, freq F x y :=
  Inverse.incidences_one _ _

theorem freq_self_row (F : Family) (x : Site) : freq F x x = deg F x := by
  have same : star (star F x) x = star F x := by ext; simp [star]
  unfold freq deg
  rw [same]

namespace Rows
variable {F : Family} (h : Rows F)
include h

theorem pair_le {x y : Site} (hne : y ≠ x) : freq F x y ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨px,py⟩ := mem_filter.mp hp
  obtain ⟨qx,qy⟩ := mem_filter.mp hq
  obtain ⟨pf,xp⟩ := mem_filter.mp px
  obtain ⟨qf,xq⟩ := mem_filter.mp qx
  by_contra ne
  exact hne (card_le_one.mp (h.linear p pf q qf ne).le
    y (mem_inter.mpr ⟨py,qy⟩) x (mem_inter.mpr ⟨xp,xq⟩))

theorem row_sum (p : Edge) (hp : p ∈ F) : ∑ x ∈ p, deg F x = 12 := by
  rw [← Inverse.incidences_one, ← add_sum_erase F _ hp, inter_self, h.four p hp]
  have one (q : Edge) (hq : q ∈ F.erase p) : (p ∩ q).card = 1 :=
    h.linear p hp q (mem_erase.mp hq).2 (mem_erase.mp hq).1.symm
  rw [sum_congr rfl one, sum_const, smul_eq_mul, card_erase_of_mem hp, h.nine]

theorem degree_cap (x : Site) : deg F x ≤ 4 := by
  have a := star_incidence F x univ
  have size (p : Edge) (hp : p ∈ star F x) : (univ ∩ p).card = 4 := by
    rw [univ_inter, h.four p (mem_filter.mp hp).1]
  rw [sum_congr rfl size, sum_const, smul_eq_mul, ← add_sum_erase univ _ (mem_univ x),
      freq_self_row] at a
  have b := sum_le_sum (s := univ.erase x) (fun y hy => h.pair_le (mem_erase.mp hy).1)
  rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin] at b
  change deg F x * 4 = _ at a
  omega

/-- A set hitting all nine rows pays for every row through an outside
label. Equality pairs that label with each member exactly once. -/
theorem outside {x : Site} {B : Edge} (hit : ∀ p ∈ F, (B ∩ p).Nonempty)
    (out : x ∉ B) :
    deg F x ≤ B.card ∧ (deg F x = B.card → ∀ y ∈ B, freq F x y = 1) := by
  have lo (p : Edge) (hp : p ∈ star F x) : 1 ≤ (B ∩ p).card :=
    card_pos.mpr (hit p (mem_filter.mp hp).1)
  have hi (y : Site) (hy : y ∈ B) : freq F x y ≤ 1 :=
    h.pair_le (fun eq => out (eq ▸ hy))
  have l := sum_le_sum lo
  rw [sum_const, smul_eq_mul, mul_one, star_incidence] at l
  change deg F x ≤ _ at l
  have u := sum_le_sum hi
  rw [sum_const, smul_eq_mul, mul_one] at u
  refine ⟨l.trans u, fun eq => (sum_eq_sum_iff_of_le hi).mp ?_⟩
  rw [sum_const, smul_eq_mul, mul_one]
  omega

theorem star_full {x : Site} (dx : deg F x = 4) {y : Site}
    (hy : y ∈ active F) (hne : y ≠ x) : freq F x y = 1 := by
  obtain ⟨p,hp⟩ := card_pos.mp (mem_filter.mp hy).2
  obtain ⟨pf,yp⟩ := mem_filter.mp hp
  by_cases xp : x ∈ p
  · exact le_antisymm (h.pair_le hne)
      (card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨pf,xp⟩,yp⟩⟩)
  have hit (q : Edge) (hq : q ∈ F) : (p ∩ q).Nonempty := by
    apply card_pos.mp
    by_cases ne : p = q
    · subst q; rw [inter_self,h.four p pf]; decide
    · rw [h.linear p pf q hq ne]; decide
  exact (h.outside hit xp).2 (dx.trans (h.four p pf).symm) y yp

theorem thirteen {x : Site} (dx : deg F x = 4) : (active F).card = 13 := by
  have hx : x ∈ active F := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have a := star_incidence F x (active F)
  have size (p : Edge) (hp : p ∈ star F x) : (active F ∩ p).card = 4 := by
    have sub : p ⊆ active F := fun y hy => mem_filter.mpr ⟨mem_univ _,
      card_pos.mpr ⟨p,mem_filter.mpr ⟨(mem_filter.mp hp).1,hy⟩⟩⟩
    rw [inter_eq_right.mpr sub, h.four p (mem_filter.mp hp).1]
  have eq (y : Site) (hy : y ∈ (active F).erase x) : freq F x y = 1 :=
    h.star_full dx (mem_erase.mp hy).2 (mem_erase.mp hy).1
  rw [sum_congr rfl size, sum_const, smul_eq_mul, ← add_sum_erase _ _ hx,
      freq_self_row, sum_congr rfl eq, sum_const, smul_eq_mul, card_erase_of_mem hx] at a
  change deg F x * 4 = _ at a
  omega

end Rows
end Stars15.Envelope
