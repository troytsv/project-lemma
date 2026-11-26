import LowBlock

namespace CoverForty.Incidence
open Finset

/-- For a rank-five point among ten points sharing two blocks, the nine
other group members use nine excess units. An equal row uses three more. -/
theorem two_block_group_copy_bound {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {a b : Block} (ab : a ≠ b)
    {G : Finset Point} (size : G.card = 10) (ga : G ⊆ B a) (gb : G ⊆ B b)
    {x : Point} (hx : x ∈ G) (rx : rank B x = 5) {H : Finset Point}
    (copiesInside : ∀ y ∈ H.erase x, row B y = row B x → y ∈ G) :
    ((H.erase x).filter (fun y => row B y = row B x)).card ≤ 2 := by
  let C := (H.erase x).filter (fun y => row B y = row B x)
  let S := G.erase x
  have cs : C ⊆ S := by
    intro y hy
    obtain ⟨he,eq⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨(mem_erase.mp he).1,copiesInside y he eq⟩
  have each (y : Point) (hy : y ∈ S) :
      1 + (if y ∈ C then 3 else 0) ≤ excess B x y := by
    by_cases hc : y ∈ C
    · have eq := (mem_filter.mp hc).2
      have h : hits B x y = 5 := by simpa [hits,eq,rank] using rx
      simp [hc,excess,h]
    · have both : ({a,b} : Finset Block) ⊆ row B x ∩ row B y := by
        have yg := mem_of_mem_erase hy
        intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · simp [row,ga hx,ga yg]
        · obtain rfl := mem_singleton.mp hi
          simp [row,gb hx,gb yg]
      have two : 2 ≤ hits B x y := by simpa [ab,hits] using card_le_card both
      simp only [hc,ite_false,add_zero,excess]
      omega
  have sumLower := sum_le_sum each
  have sc : S.card = 9 := by simp [S,card_erase_of_mem hx,size]
  have filtered : S.filter (fun y => y ∈ C) = C :=
    by ext y; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨cs h,h⟩⟩
  have upper := sum_le_sum_of_subset (f := excess B x)
    (erase_subset_erase x (subset_univ G))
  have budget := row_budget cap cov x
  rw [rx] at budget
  rw [sum_add_distrib, ← sum_filter, filtered, sum_const, sum_const, sc] at sumLower
  simp only [nsmul_eq_mul,Nat.cast_id,mul_one] at sumLower
  change (∑ y ∈ S, excess B x y) ≤ _ at upper
  change C.card ≤ 2
  omega

/-- A low triple partner of two equal low rows forces a ten-point group.
Every member has rank at least five, and each rank-five member has at
most two other equal rows in any set of rank-five points. -/
theorem packed_group_of_twins {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) {z p q : Point}
    (rz : rank B z = 4) (rp : rank B p = 4) (pq : p ≠ q)
    (eq : row B p = row B q) (hit : hits B z p = 3) :
    ∃ G : Finset Point, G.card = 10 ∧ (∀ x ∈ G, 5 ≤ rank B x) ∧
      ∀ H ⊆ five B, ∀ x ∈ G ∩ H,
        ((H.erase x).filter (fun y => row B y = row B x)).card ≤ 2 := by
  have cap (i : Block) := (full i).le
  have rq : rank B q = 4 := by simpa only [rank,← eq] using rp
  have hq : hits B z q = 3 := by simpa only [hits,← eq] using hit
  have flip : hits B p z = 3 := by simpa [hits,inter_comm] using hit
  obtain ⟨a,ha⟩ := triple_unique_difference rz flip
  obtain ⟨az,ap⟩ := mem_sdiff.mp (ha ▸ mem_singleton_self a : a ∈ row B z \ row B p)
  have aq : a ∉ row B q := eq ▸ ap
  obtain ⟨size,b,hb,_,packed⟩ := same_missing_packed full cov rz rp rq hit hq pq az ap aq
  let G := anchorGroup B z a
  change G.card = 10 at size
  have ga : G ⊆ B a := filter_subset _ _
  have gb : G ⊆ B b := triple_group_forced cov ap hb
  have bz := (mem_sdiff.mp (hb ▸ mem_singleton_self b : b ∈ row B p \ row B z)).2
  have ab : a ≠ b := fun e => bz (e ▸ az)
  refine ⟨G,size,fun x hx => large_forced_group_rank_five cap full cov ab ga gb (by omega) hx,?_⟩
  intro H hH x hx
  obtain ⟨xG,xH⟩ := mem_inter.mp hx
  have rx := (mem_filter.mp (hH xH)).2
  apply two_block_group_copy_bound cap cov ab size ga gb xG rx
  intro y hy same
  have yr : rank B y = 5 := (mem_filter.mp (hH (mem_of_mem_erase hy))).2
  have yb : y ∈ B b := by
    have xb : b ∈ row B x := by simpa [row] using gb xG
    simpa [row, same] using (show b ∈ row B y from same.symm ▸ xb)
  rw [packed] at yb
  rcases mem_insert.mp yb with rfl | hy'
  · omega
  rcases mem_insert.mp hy' with rfl | yg
  · omega
  exact yg

#print axioms packed_group_of_twins

end CoverForty.Incidence
