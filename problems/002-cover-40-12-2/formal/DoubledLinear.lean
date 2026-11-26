import BipartiteExact
import Incidence

open Finset
namespace CoverForty

/-- Transport a cross-pair cover on finite subsets to numbered points and blocks. -/
private theorem no_nine_residual_cross_cover
    (B : Fin 15 → Finset (Fin 40)) (cap : ∀ i, (B i).card ≤ 12)
    (X Y : Finset (Fin 40)) (I : Finset (Fin 15))
    (hx : X.card = 16) (hy : Y.card = 20) (hi : I.card = 9) (disj : Disjoint X Y)
    (cross : ∀ x ∈ X, ∀ y ∈ Y, ∃ i ∈ I, x ∈ B i ∧ y ∈ B i) : False := by
  classical
  let ex : Fin 16 ≃ X := Fintype.equivOfCardEq (by simpa using hx.symm)
  let ey : Fin 20 ≃ Y := Fintype.equivOfCardEq (by simpa using hy.symm)
  let ei : Fin 9 ≃ I := Fintype.equivOfCardEq (by simpa using hi.symm)
  let fx : Fin 16 ↪ Fin 40 := ex.toEmbedding.trans (Function.Embedding.subtype _)
  let fy : Fin 20 ↪ Fin 40 := ey.toEmbedding.trans (Function.Embedding.subtype _)
  let left (i : Fin 9) := univ.filter fun x => fx x ∈ B (ei i).val
  let right (i : Fin 9) := univ.filter fun y => fy y ∈ B (ei i).val
  have hc : BipartiteCover 16 20 12 9 := by
    refine ⟨left, right, ?_, ?_⟩
    · intro i
      let xl := (left i).map fx
      let yr := (right i).map fy
      have hd : Disjoint xl yr := by
        refine Finset.disjoint_left.mpr ?_
        intro z hz hz'
        obtain ⟨x, _, rfl⟩ := mem_map.mp hz
        obtain ⟨y, _, hxy⟩ := mem_map.mp hz'
        exact Finset.disjoint_left.mp disj (ex x).property
          (hxy ▸ (ey y).property : fx x ∈ Y)
      have sub (z) (hz : z ∈ xl ∪ yr) : z ∈ B (ei i).val := by
        rcases mem_union.mp hz with hxl | hyr
        · obtain ⟨x, h, rfl⟩ := mem_map.mp hxl
          exact (mem_filter.mp h).2
        · obtain ⟨y, h, rfl⟩ := mem_map.mp hyr
          exact (mem_filter.mp h).2
      have hcard := (card_le_card sub).trans (cap (ei i).val)
      rw [card_union_of_disjoint hd, card_map, card_map] at hcard
      exact hcard
    · intro x y
      obtain ⟨i, hi, hxi, hyi⟩ := cross (fx x) (ex x).property (fy y) (ey y).property
      refine ⟨ei.symm ⟨i, hi⟩, ?_⟩
      simpa only [left, right, ei.apply_symm_apply, mem_filter, mem_univ, true_and] using
        And.intro hxi hyi
  obtain ⟨X', Y', cap', cover'⟩ := hc
  have hd := (scaled_bipartite_nine_rigidity 1 (by decide) X' Y' cap' cover').1
  omega


namespace Incidence

private theorem residual_once {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cover : L14.CoversPairs B) (x x' y y' : Point)
    (hx : rank B x = 4) (hx' : row B x' = row B x) (hy' : row B y' = row B y)
    (hxx' : x ≠ x') (hyy' : y ≠ y') (hxy : row B x ≠ row B y) :
    hits B x y ≤ 2 ∧ (hits B x y = 2 → ∀ z, z ≠ x → z ≠ x' → z ≠ y → z ≠ y' →
      hits B x z = 1) := by
  classical
  have hcross (a b : Point) (ha : row B a = row B x) (hb : row B b = row B y) :
      a ≠ b := by
    intro eq
    exact hxy (ha.symm.trans ((congrArg (row B) eq).trans hb))
  have hxy0 := hcross x y rfl rfl
  have hxy1 := hcross x y' rfl hy'
  have hxy2 := hcross x' y hx' rfl
  have hxy3 := hcross x' y' hx' hy'
  let F : Finset Point := {x, x', y, y'}
  let U := univ \ F
  have hf : F.card = 4 := by simp [F, hxx', hyy', hxy0, hxy1, hxy2, hxy3]
  have hu : U.card = 36 := by simp [U, card_sdiff_of_subset (subset_univ F), hf]
  have sumF : ∑ z ∈ F, hits B x z = 8 + 2 * hits B x y := by
    have h0 : hits B x x = 4 := by simpa [hits, rank] using hx
    have h1 : hits B x x' = 4 := by simpa only [hits, hx', inter_self, rank] using hx
    have h2 : hits B x y' = hits B x y := by simp only [hits, hy']
    simp [F, hxx', hyy', hxy0, hxy1, hxy2, hxy3, h0, h1, h2]
    omega
  have whole := sum_hits B x
  have bound := sum_le_sum (s := row B x) fun i _ => cap i
  simp only [sum_const, nsmul_eq_mul] at bound
  change _ ≤ rank B x * 12 at bound
  rw [hx] at bound
  have split := sum_sdiff (f := hits B x) (subset_univ F)
  change (∑ z ∈ U, hits B x z) + (∑ z ∈ F, hits B x z) = _ at split
  rw [whole, sumF] at split
  have hlower (s : Finset Point) : s.card ≤ ∑ z ∈ s, hits B x z := by
    calc
      s.card = ∑ _z ∈ s, (1 : ℕ) := by simp
      _ ≤ ∑ z ∈ s, hits B x z := sum_le_sum (fun z _ => positive_hits cover x z)
  have hmin := hlower U
  refine ⟨by omega, ?_⟩
  intro eq z hzx hzx' hzy hzy'
  have mem : z ∈ U := by simp [U, F, hzx, hzx', hzy, hzy']
  have hr := hlower (U.erase z)
  have hm := sum_erase_add (s := U) (f := hits B x) mem
  rw [card_erase_of_mem mem, hu] at hr
  have positive := positive_hits cover x z
  omega

private theorem residual_partition
    {B : Blocks} (cap : ∀ i, (B i).card ≤ 12) (cover : L14.CoversPairs B)
    (T E : Finset Block) (F L : Finset Point)
    (ht : T.card = 4) (he : E.card = 4) (hs : (T ∩ E).card = 2)
    (hf : F.card = 4) (hl : L.card = 2) (hlf : L ⊆ F)
    (filledShared : ∀ i ∈ T ∩ E, F ⊆ B i)
    (filledLeft : ∀ i ∈ T, L ⊆ B i)
    (singleT : ∀ z ∉ F, (row B z ∩ T).card = 1)
    (singleE : ∀ z ∉ F, (row B z ∩ E).card = 1) : False := by
  classical
  let U := univ \ F
  let S := T ∩ E
  let X := U.filter fun x => (row B x ∩ S).Nonempty
  let Y := U \ X
  let I := univ \ (T ∪ E)
  have hu : U.card = 36 := by simp [U, card_sdiff_of_subset (subset_univ F), hf]
  have htdiff : (T \ E).card = 2 := by
    have := card_sdiff_add_card_inter T E
    omega
  have hidx : I.card = 9 := by
    have := card_union_add_card_inter T E
    have hcard : (T ∪ E).card = 6 := by omega
    simp [I, card_sdiff_of_subset (subset_univ (T ∪ E)), hcard]
  have disj : Disjoint X Y := disjoint_sdiff
  have huSplit : X.card + Y.card = 36 := by
    have hsub : X ⊆ U := filter_subset _ _
    have := card_sdiff_of_subset hsub
    change Y.card = U.card - X.card at this
    have := card_le_card hsub
    omega
  have hX : X.card ≤ 16 := by
    have sub : X ⊆ S.biUnion (fun i => B i \ F) := by
      intro x hx
      obtain ⟨i, hi⟩ := (mem_filter.mp hx).2
      obtain ⟨hir, his⟩ := mem_inter.mp hi
      have hin : x ∈ B i := (mem_filter.mp hir).2
      exact mem_biUnion.mpr ⟨i, his, mem_sdiff.mpr
        ⟨hin, (mem_sdiff.mp (mem_filter.mp hx).1).2⟩⟩
    have huBound := (card_le_card sub).trans card_biUnion_le
    have each (i : Block) (hi : i ∈ S) : (B i \ F).card ≤ 8 := by
      rw [card_sdiff_of_subset (filledShared i hi), hf]
      have := cap i
      omega
    have hsum := sum_le_sum (s := S) fun i hi => each i hi
    simpa [S, hs] using huBound.trans hsum
  have hY : Y.card ≤ 20 := by
    have sub : Y ⊆ (T \ E).biUnion (fun i => B i \ L) := by
      intro y hy
      obtain ⟨hyu, hyx⟩ := mem_sdiff.mp hy
      have hnot := (mem_sdiff.mp hyu).2
      obtain ⟨i, hi⟩ := card_pos.mp (by rw [singleT y hnot]; decide)
      obtain ⟨hir, hit⟩ := mem_inter.mp hi
      have hie : i ∉ E := by
        intro hie
        exact hyx (mem_filter.mpr ⟨hyu, ⟨i, mem_inter.mpr ⟨hir, mem_inter.mpr ⟨hit, hie⟩⟩⟩⟩)
      exact mem_biUnion.mpr ⟨i, mem_sdiff.mpr ⟨hit, hie⟩,
        mem_sdiff.mpr ⟨(mem_filter.mp hir).2, fun h => hnot (hlf h)⟩⟩
    have huBound := (card_le_card sub).trans card_biUnion_le
    have each (i : Block) (hi : i ∈ T \ E) : (B i \ L).card ≤ 10 := by
      rw [card_sdiff_of_subset (filledLeft i (mem_sdiff.mp hi).1), hl]
      have := cap i
      omega
    have hsum := sum_le_sum (s := T \ E) fun i hi => each i hi
    simpa [htdiff] using huBound.trans hsum
  apply no_nine_residual_cross_cover B cap X Y I (by omega) (by omega) hidx disj
  intro x hx y hy
  have ne : x ≠ y := fun eq => Finset.disjoint_left.mp disj hx (eq ▸ hy : x ∈ Y)
  obtain ⟨i, hxi, hyi⟩ := cover x y ne
  refine ⟨i, mem_sdiff.mpr ⟨mem_univ _, ?_⟩, hxi, hyi⟩
  intro hitE
  obtain ⟨j, hj⟩ := (mem_filter.mp hx).2
  obtain ⟨hjr, hjs⟩ := mem_inter.mp hj
  obtain ⟨hjt, hje⟩ := mem_inter.mp hjs
  have hr : i ∈ row B x := by simp [row, hxi]
  have hnot := (mem_sdiff.mp (mem_filter.mp hx).1).2
  have eq : i = j := by
    rcases mem_union.mp hitE with hit | hie
    · exact card_le_one.mp (le_of_eq (singleT x hnot)) i (mem_inter.mpr ⟨hr, hit⟩)
        j (mem_inter.mpr ⟨hjr, hjt⟩)
    · exact card_le_one.mp (le_of_eq (singleE x hnot)) i (mem_inter.mpr ⟨hr, hie⟩)
        j (mem_inter.mpr ⟨hjr, hje⟩)
  have hyrow : i ∈ row B y := by simp [row, hyi]
  exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,
    ⟨i, mem_inter.mpr ⟨hyrow, eq.symm ▸ hjs⟩⟩⟩)

/-- Distinct doubled rank-four types meet in precisely one block. -/
theorem doubled_rank_four_linear {B : Blocks}
    (cap : ∀ i, (B i).card ≤ 12) (cover : L14.CoversPairs B)
    (x x' y y' : Point) (hx : rank B x = 4) (hy : rank B y = 4)
    (hxx' : x ≠ x') (hyy' : y ≠ y')
    (hx' : row B x' = row B x) (hy' : row B y' = row B y)
    (hxy : row B x ≠ row B y) : hits B x y = 1 := by
  classical
  have a := residual_once cap cover x x' y y' hx hx' hy' hxx' hyy' hxy
  have b := residual_once cap cover y y' x x' hy hy' hx' hyy' hxx' hxy.symm
  have hpos := positive_hits cover x y
  by_contra notOnce
  have two : hits B x y = 2 := by omega
  have two' : hits B y x = 2 := by simpa [hits, inter_comm] using two
  have hcross (a b : Point) (ha : row B a = row B x) (hb : row B b = row B y) :
      a ≠ b := by
    intro eq
    exact hxy (ha.symm.trans ((congrArg (row B) eq).trans hb))
  have hxy0 := hcross x y rfl rfl
  have hxy1 := hcross x y' rfl hy'
  have hxy2 := hcross x' y hx' rfl
  have hxy3 := hcross x' y' hx' hy'
  let F : Finset Point := {x, x', y, y'}
  let L : Finset Point := {x, x'}
  refine residual_partition cap cover (row B x) (row B y) F L hx hy two
    (by simp [F, hxx', hyy', hxy0, hxy1, hxy2, hxy3]) (by simp [L, hxx'])
    (by intro z hz; simp [L, F] at hz ⊢; tauto) ?_ ?_ ?_ ?_
  · intro i hi z hz
    have hit : i ∈ row B x := (mem_inter.mp hi).1
    have hie : i ∈ row B y := (mem_inter.mp hi).2
    simp only [F, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact (mem_filter.mp hit).2
    · rw [← hx'] at hit
      exact (mem_filter.mp hit).2
    · exact (mem_filter.mp hie).2
    · rw [← hy'] at hie
      exact (mem_filter.mp hie).2
  · intro i hi z hz
    simp only [L, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (mem_filter.mp hi).2
    · rw [← hx'] at hi
      exact (mem_filter.mp hi).2
  · intro z hz
    simp only [F, mem_insert, mem_singleton, not_or] at hz
    simpa [hits, inter_comm] using a.2 two z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  · intro z hz
    simp only [F, mem_insert, mem_singleton, not_or] at hz
    simpa [hits, inter_comm] using b.2 two' z hz.2.2.1 hz.2.2.2 hz.1 hz.2.1

#print axioms doubled_rank_four_linear
end Incidence
end CoverForty
