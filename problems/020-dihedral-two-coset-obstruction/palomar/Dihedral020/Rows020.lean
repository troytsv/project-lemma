module

public import Dihedral020.Core020

@[expose] public section

namespace Two020
open Finset
variable {p : ℕ} [Fact p.Prime] {A B : Finset (G p)}

theorem product_bound (hm : Mix A B) : p*p ≤ A.card*B.card := by
  classical
  let f (z : ↥A × ↥B) := z.1.val + z.2.val
  have onto : Function.Surjective f := by
    intro d
    obtain ⟨a,ha,b,hb,hab⟩ := hm d
    exact ⟨(⟨a,ha⟩, ⟨b,hb⟩),hab⟩
  simpa only [ZMod.card,Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_surjective f onto

theorem two_card (support : ∀ x ∈ A, q p x = 0 ∨ q p x = 1) :
    (fiber A 0).card + (fiber A 1).card = A.card := by
  classical
  have union : fiber A 0 ∪ fiber A 1 = A := by
    ext x
    simp only [mem_union,mem_fiber]
    grind
  have disj : Disjoint (fiber A 0) (fiber A 1) := by
    rw [disjoint_left]
    intro x hx hy
    exact zero_ne_one ((mem_fiber.mp hx).2.symm.trans (mem_fiber.mp hy).2)
  rw [← card_union_of_disjoint disj, union]

theorem row_capacity (support : ∀ x ∈ A, q p x = 0 ∨ q p x = 1) (hm : Mix A B) (j : ZMod p) :
    p ≤ (fiber A 0).card*(fiber B j).card + (fiber A 1).card*(fiber B (j-1)).card := by
  classical
  let pairs₀ := fiber A 0 ×ˢ fiber B j
  let pairs₁ := fiber A 1 ×ˢ fiber B (j-1)
  let plus (z : G p × G p) := z.1 + z.2
  have cover : fiber (univ : Finset (G p)) j ⊆ (pairs₀ ∪ pairs₁).image plus := by
    intro z hz
    have hrow := (mem_fiber.mp hz).2
    obtain ⟨a,ha,b,hb,rfl⟩ := hm z
    rw [map_add] at hrow
    refine mem_image.mpr ⟨(a,b),?_,rfl⟩
    rcases support a ha with h | h
    · apply mem_union_left
      exact mem_product.mpr ⟨mem_fiber.mpr ⟨ha,h⟩, mem_fiber.mpr ⟨hb,by simpa only [h,zero_add] using hrow⟩⟩
    · apply mem_union_right
      apply mem_product.mpr
      exact ⟨mem_fiber.mpr ⟨ha,h⟩, mem_fiber.mpr ⟨hb,by rw [h] at hrow; linear_combination hrow⟩⟩
  calc
    p = (fiber (univ : Finset (G p)) j).card := (row_card j).symm
    _ ≤ ((pairs₀ ∪ pairs₁).image plus).card := card_le_card cover
    _ ≤ pairs₀.card + pairs₁.card := card_image_le.trans (card_union_le _ _)
    _ = _ := by simp [pairs₀,pairs₁]

theorem second_row (hp : 7 ≤ p) (support : ∀ x ∈ A, q p x = 0 ∨ q p x = 1)
    (hr : Rot A B) {z : G p} (hz : q p z = 2) : ∃ x∈B, ∃ y∈B, x-y=z := by
  rcases hr z with ⟨x,hx,y,hy,rfl⟩ | h
  · rw [map_sub] at hz
    have nz (k : ℕ) (hk : 0 < k) (hl : k < p) : (k : ZMod p) ≠ 0 := by
      intro h
      exact (Nat.not_dvd_of_pos_of_lt hk hl) ((ZMod.natCast_eq_zero_iff k p).mp h)
    rcases support x hx with ex|ex <;> rcases support y hy with ey|ey <;> rw [ex,ey] at hz
    · exact False.elim (nz 2 (by decide) (by omega) (by linear_combination -hz))
    · exact False.elim (nz 3 (by decide) (by omega) (by linear_combination -hz))
    · exact False.elim (nz 1 (by decide) (by omega) (by linear_combination -hz))
    · exact False.elim (nz 2 (by decide) (by omega) (by linear_combination -hz))
  · exact h

end Two020
