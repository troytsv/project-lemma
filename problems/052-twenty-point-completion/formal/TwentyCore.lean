import TwentyBase

namespace Twenty

open Finset

private theorem only_partner {C : Family} {x y z : Fin 20} {B : Row}
    (sx : Star C x) (xy : y ∈ highs C x) (hb : B ∈ through C x)
    (yb : y ∈ B) (zb : z ∈ B) (zg : z ∈ groupAt C x) : z = x ∨ z = y := by
  rw [groupAt, mem_insert] at zg
  rcases zg with eq | high
  · exact Or.inl eq
  · have small : (highs C x ∩ B).card ≤ 1 := (sx.one B hb).le
    exact Or.inr (card_le_one.mp small z (mem_inter.mpr ⟨high, zb⟩)
      y (mem_inter.mpr ⟨xy, yb⟩))

/-- The four shared rows use sixteen distinct labels outside the union of the groups. -/
theorem common_group {C : Family} (h : Packing C) {x y : Fin 20}
    (sx : Star C x) (sy : Star C y) (xy : y ∈ highs C x) :
    groupAt C y = groupAt C x := by
  let S := through (through C x) y
  let A := groupAt C x ∪ groupAt C y
  let T : Row := univ \ A
  have yx : x ∈ highs C y := high_symm.mp xy
  have ne : y ≠ x := (high_mem.mp xy).1
  have size : S.card = 4 := (high_mem.mp xy).2
  have points : ∀ B ∈ S, B ∈ C ∧ x ∈ B ∧ y ∈ B := by
    intro B hb
    obtain ⟨t, yb⟩ := mem_through.mp hb
    obtain ⟨bc, xb⟩ := mem_through.mp t
    exact ⟨bc, xb, yb⟩
  have four : ∀ B ∈ S, 4 ≤ (T ∩ B).card := by
    intro B hb
    obtain ⟨bc, xb, yb⟩ := points B hb
    have sub : (B.erase x).erase y ⊆ T ∩ B := by
      intro z hz
      obtain ⟨zy, t⟩ := mem_erase.mp hz
      obtain ⟨zx, zb⟩ := mem_erase.mp t
      refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ z, ?_⟩, zb⟩
      intro za
      rcases mem_union.mp za with gx | gy
      · exact (only_partner sx xy (mem_through.mpr ⟨bc, xb⟩) yb zb gx).elim zx zy
      · exact (only_partner sy yx (mem_through.mpr ⟨bc, yb⟩) xb zb gy).elim zy zx
    have bound := card_le_card sub
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne, yb⟩), card_erase_of_mem xb,
      h.1 B bc] at bound
    exact bound
  have atMostOne : ∀ z ∈ T, (through S z).card ≤ 1 := by
    intro z hz
    have out : z ∉ A := (mem_sdiff.mp hz).2
    have zx : z ≠ x := by
      intro e
      subst z
      exact out (mem_union_left (groupAt C y) (mem_insert_self x (highs C x)))
    have zy : z ≠ y := by
      intro e
      subst z
      exact out (mem_union_right (groupAt C x) (mem_insert_self y (highs C y)))
    refine card_le_one.mpr ?_
    intro B hb D hd
    obtain ⟨bs, zb⟩ := mem_through.mp hb
    obtain ⟨ds, zd⟩ := mem_through.mp hd
    obtain ⟨bc, xb, yb⟩ := points B bs
    obtain ⟨dc, xd, yd⟩ := points D ds
    by_contra diff
    have small := h.2 B bc D dc diff
    have big : 1 < ((B ∩ D).erase x).card := one_lt_card.mpr
      ⟨z, mem_erase.mpr ⟨zx, mem_inter.mpr ⟨zb, zd⟩⟩,
       y, mem_erase.mpr ⟨ne, mem_inter.mpr ⟨yb, yd⟩⟩, zy⟩
    rw [card_erase_of_mem (mem_inter.mpr ⟨xb, xd⟩)] at big
    omega
  have cap : A.card ≤ 4 := by
    have rows := sum_le_sum four
    have cols := sum_le_sum atMostOne
    rw [sum_const, Nat.nsmul_eq_mul, size] at rows
    rw [incidences, sum_const, Nat.nsmul_eq_mul, Nat.mul_one] at cols
    have lower : 16 ≤ T.card := rows.trans cols
    have whole := card_sdiff_add_card_eq_card (subset_univ A)
    rw [card_univ, Fintype.card_fin] at whole
    change T.card + A.card = 20 at whole
    omega
  have left : groupAt C x = A :=
    eq_of_subset_of_card_le subset_union_left (cap.trans (group_size sx).ge)
  have right : groupAt C y = A :=
    eq_of_subset_of_card_le subset_union_right (cap.trans (group_size sy).ge)
  exact right.trans left.symm

end Twenty
