import PencilEightCenters

namespace CoverForty.PencilRows
open Finset Incidence

private def spareSet : Finset Block := {13,14}
private def rowSpares (B : Blocks) (x : Point) : Finset Block := row B x ∩ spareSet

private theorem row_split (B : Blocks) (x : Point) :
    row B x = ((row B x ∩ petalBlocks) ∪ rowSpares B x) ∪ (row B x ∩ {0}) := by
  have partition : ∀ i : Block, i ∈ petalBlocks ∨ i ∈ spareSet ∨ i = 0 := by decide +kernel
  ext i
  simp only [mem_union,mem_inter,mem_singleton,rowSpares]
  constructor
  · intro h
    rcases partition i with hp | hs | h0
    · exact Or.inl (Or.inl ⟨h,hp⟩)
    · exact Or.inl (Or.inr ⟨h,hs⟩)
    · exact Or.inr ⟨h,h0⟩
  · tauto

private theorem rank_split (B : Blocks) (x : Point) :
    rank B x = petalDegree B x + (rowSpares B x).card + (row B x ∩ {0}).card := by
  have p : Disjoint petalBlocks spareSet := by decide +kernel
  have q : Disjoint (petalBlocks ∪ spareSet) ({0} : Finset Block) := by decide +kernel
  unfold rank petalDegree
  conv_lhs => rw [row_split B x]
  have d : Disjoint (row B x ∩ petalBlocks) (rowSpares B x) :=
    p.mono inter_subset_right inter_subset_right
  have e : Disjoint (row B x ∩ petalBlocks ∪ rowSpares B x) (row B x ∩ {0}) :=
    q.mono (union_subset (inter_subset_right.trans subset_union_left)
      (inter_subset_right.trans subset_union_right)) inter_subset_right
  rw [card_union_of_disjoint e,card_union_of_disjoint d]

private theorem exterior_has_four_petals {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (anch : Fin 4 → Point) (ar : ∀ i, row B (anch i) = ray i)
    (allLow : ∀ x ∈ B 0, rank B x = 4) {y : Point} (outside : y ∉ B 0) :
    petalDegree B y = 4 := by
  obtain ⟨w, hw⟩ := outside_contains_word cov anch ar y outside
  have cover : row B y ∩ petalBlocks ⊆ wordRow w := by
    intro k hk
    obtain ⟨⟨i,a⟩,_,rfl⟩ := mem_image.mp (mem_inter.mp hk).2
    have anchor : anch i ∈ B 0 :=
      (mem_filter.mp (ar i ▸ mem_insert_self 0 _ : 0 ∈ row B (anch i))).2
    have exactHit := full_low_block_exact_outside (fun i => (full i).le) cov (full 0)
      allLow anchor outside
    have u : petal i (w i) ∈ row B (anch i) ∩ row B y := by
      refine mem_inter.mpr ⟨?_,(mem_inter.mp (hw (mem_image_of_mem _ (mem_univ i)))).1⟩
      rw [ar,ray]
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ (w i)))
    have v : petal i a ∈ row B (anch i) ∩ row B y := by
      refine mem_inter.mpr ⟨?_,(mem_inter.mp hk).1⟩
      rw [ar,ray]
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ a))
    have one : (row B (anch i) ∩ row B y).card ≤ 1 := exactHit.le
    have eq := card_le_one.mp one _ v _ u
    change petal i a ∈ wordRow w
    rw [eq]
    exact mem_image_of_mem _ (mem_univ i)
  have same := Subset.antisymm cover hw
  have inj : Function.Injective (fun i => petal i (w i)) :=
    fun i j e => congrArg Prod.fst (@petal_inj (i,w i) (j,w j) e)
  unfold petalDegree
  rw [same,wordRow,card_image_of_injective _ inj]
  decide

private theorem exists_outer_single_spare {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (anch : Fin 4 → Point) (ar : ∀ i, row B (anch i) = ray i)
    (allLow : ∀ x ∈ B 0, rank B x = 4) (lowCard : (low B).card = 20) :
    ∃ y : Point, y ∉ B 0 ∧ ∃ s ∈ spareSet, rowSpares B y = {s} := by
  have enough := (population (fun i => (full i).le) cov).2
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (five B).card by omega)
  have fiveRank : rank B y = 5 := (mem_filter.mp hy).2
  have outside : y ∉ B 0 := fun h => by have := allLow y h; omega
  have noZero : row B y ∩ {0} = ∅ := by
    ext i
    simp only [mem_inter,mem_singleton,notMem_empty,iff_false]
    exact fun ⟨h,e⟩ => outside (mem_filter.mp (e ▸ h : 0 ∈ row B y)).2
  have petalCount := exterior_has_four_petals full cov anch ar allLow outside
  have mass := rank_split B y
  rw [fiveRank,petalCount,noZero,card_empty] at mass
  obtain ⟨s,eq⟩ := card_eq_one.mp (show (rowSpares B y).card = 1 by omega)
  have hs : s ∈ rowSpares B y := eq ▸ mem_singleton_self s
  exact ⟨y,outside,s,(mem_inter.mp hs).2,eq⟩

private theorem regular_spare {B : Blocks} {x : Point} (inside : x ∈ B 0)
    (lowRank : rank B x = 4) (reg : petalDegree B x = 2) :
    ∃ s ∈ spareSet, rowSpares B x = {s} := by
  have yesZero : row B x ∩ {0} = {0} := by
    ext i
    simp only [mem_inter,mem_singleton,and_iff_right_iff_imp]
    intro e
    subst i
    exact mem_filter.mpr ⟨mem_univ _,inside⟩
  have mass := rank_split B x
  rw [lowRank,reg,yesZero,card_singleton] at mass
  obtain ⟨s,eq⟩ := card_eq_one.mp (show (rowSpares B x).card = 1 by omega)
  have hs : s ∈ rowSpares B x := eq ▸ mem_singleton_self s
  exact ⟨s,(mem_inter.mp hs).2,eq⟩

private theorem center_pairs_inj {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (anch : Fin 4 → Point) (ar : ∀ i, row B (anch i) = ray i)
    (allLow : ∀ x ∈ B 0, rank B x = 4) (lowCard : (low B).card = 20)
    (spareUnique : Set.InjOn (row B) {x | x ∈ B 0 ∧ (x ∈ B 13 ∨ x ∈ B 14)})
    {x z : Point} (hx : x ∈ B 0) (hz : z ∈ B 0)
    (regX : petalDegree B x = 2) (regZ : petalDegree B z = 2)
    (same : centerPetalPairs B x = centerPetalPairs B z) : x = z := by
  obtain ⟨s,hs,es⟩ := regular_spare hx (allLow x hx) regX
  obtain ⟨t,ht,et⟩ := regular_spare hz (allLow z hz) regZ
  have petalSame : row B x ∩ petalBlocks = row B z ∩ petalBlocks := by
    ext i
    by_cases h : i ∈ petalBlocks
    · obtain ⟨⟨j,a⟩,_,rfl⟩ := mem_image.mp h
      have eq : (j,a) ∈ centerPetalPairs B x ↔ (j,a) ∈ centerPetalPairs B z := by rw [same]
      simpa [centerPetalPairs,h] using eq
    · simp [h]
  have side (a : Point) (h : a ∈ B 0) : row B a ∩ {0} = {0} := by
    ext i
    simp only [mem_inter,mem_singleton,and_iff_right_iff_imp]
    intro e
    subst i
    exact mem_filter.mpr ⟨mem_univ _,h⟩
  have nCollect (a : Point) (u : Block) (hu : u ∈ spareSet) (eq : rowSpares B a = {u}) :
      a ∈ B 13 ∨ a ∈ B 14 := by
    have mem : u ∈ rowSpares B a := eq ▸ mem_singleton_self u
    have inside := (mem_filter.mp (mem_inter.mp mem).1).2
    simp only [spareSet,mem_insert,mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact Or.inl inside
    · exact Or.inr inside
  by_cases sameSpare : s = t
  · apply spareUnique ⟨hx,nCollect x s hs es⟩ ⟨hz,nCollect z t ht et⟩
    rw [row_split B x,row_split B z,petalSame,es,et,sameSpare,side x hx,side z hz]
  obtain ⟨y,hy,u,hu,eu⟩ := exists_outer_single_spare full cov anch ar allLow lowCard
  have both : ∀ (a b : Point) (v w : Block), a ∈ B 0 → b ∈ B 0 →
      row B a ∩ petalBlocks = row B b ∩ petalBlocks →
      v ∈ spareSet → w ∈ spareSet → v ≠ w →
      rowSpares B a = {v} → rowSpares B b = {w} → rowSpares B y = {v} → False := by
    intro a b v w ha hb petals hv hw ne ea eb ey
    have hitA := full_low_block_exact_outside (fun i => (full i).le) cov (full 0) allLow ha hy
    have vCommon : v ∈ row B a ∩ row B y := by
      have h1 : v ∈ rowSpares B a := ea ▸ mem_singleton_self v
      have h2 : v ∈ rowSpares B y := ey ▸ mem_singleton_self v
      exact mem_inter.mpr ⟨(mem_inter.mp h1).1,(mem_inter.mp h2).1⟩
    obtain ⟨k,hk⟩ := card_pos.mp (positive_hits cov b y)
    have kPetal : k ∈ row B b ∩ petalBlocks := by
      have bk := (mem_inter.mp hk).1
      rw [row_split B b,eb,side b hb] at bk
      simp only [mem_union,mem_singleton] at bk
      rcases bk with (h | rfl) | rfl
      · exact h
      · have m : k ∈ rowSpares B y := mem_inter.mpr ⟨(mem_inter.mp hk).2,hw⟩
        rw [ey,mem_singleton] at m
        exact (ne m.symm).elim
      · exact (hy (mem_filter.mp (mem_inter.mp hk).2).2).elim
    have kCommon : k ∈ row B a ∩ row B y :=
      mem_inter.mpr ⟨(mem_inter.mp (petals.symm ▸ kPetal)).1,(mem_inter.mp hk).2⟩
    have small : (row B a ∩ row B y).card ≤ 1 := hitA.le
    have eq := card_le_one.mp small _ kCommon _ vCommon
    have dis : Disjoint petalBlocks spareSet := by decide +kernel
    exact disjoint_left.mp dis (mem_inter.mp kPetal).2 (eq.symm ▸ hv)
  have option : u = s ∨ u = t := by
    have finite : ∀ u s t, u ∈ spareSet → s ∈ spareSet → t ∈ spareSet → s ≠ t → u = s ∨ u = t := by
      decide +kernel
    exact finite u s t hu hs ht sameSpare
  rcases option with sameU | sameU
  · exact (both x z s t hx hz petalSame hs ht sameSpare es et (sameU ▸ eu)).elim
  · exact (both z x t s hz hx petalSame.symm ht hs (Ne.symm sameSpare) et es (sameU ▸ eu)).elim

private theorem center_pair_hits_once {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (allLow : ∀ x ∈ B 0, rank B x = 4)
    {x : Point} (hx : x ∈ B 0) {w : Word} (hw : w ∈ lowWords B) :
    ((centerPetalPairs B x).filter fun p => w p.1 = p.2).card = 1 := by
  let P := (centerPetalPairs B x).filter fun p => w p.1 = p.2
  obtain ⟨p,hp,hit⟩ := centerPetalPairs_hits cov x hw
  have nonempty : 0 < P.card := card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,hit⟩⟩
  obtain ⟨y,hy,ry⟩ := word_mem.mp hw
  have exactHit := full_low_block_exact_outside (fun i => (full i).le) cov (full 0)
    allLow hx (mem_sdiff.mp hy).2
  have sub : P.image (fun p : Fin 4 × Fin 3 => petal p.1 p.2) ⊆ row B x ∩ row B y := by
    intro k hk
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    refine mem_inter.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).2,?_⟩
    rw [ry]
    exact (word_petal w p.1 p.2).mpr (mem_filter.mp hp).2
  have upper := card_le_card sub
  rw [card_image_of_injective _ petal_inj] at upper
  change P.card ≤ hits B x y at upper
  change P.card = 1
  omega

/-- If the center is full of lows and repeated center rows avoid the spares,
there are four distinct pairs meeting each exterior low word exactly once. -/
theorem four_exact_center_pairs {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (anch : Fin 4 → Point) (ar : ∀ i, row B (anch i) = ray i)
    (allLow : ∀ x ∈ B 0, rank B x = 4) (lowCard : (low B).card = 20)
    (spareUnique : Set.InjOn (row B) {x | x ∈ B 0 ∧ (x ∈ B 13 ∨ x ∈ B 14)}) :
    4 ≤ (((univ : Finset (Fin 4 × Fin 3)).powersetCard 2).filter fun P =>
      ∀ w ∈ lowWords B, (P.filter fun p => w p.1 = p.2).card = 1).card := by
  classical
  let K := univ.image anch
  have copies (x : Point) (hx : x ∈ K) : ∃ j, row B x = ray j := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact ⟨j,ar j⟩
  have inside : K ⊆ B 0 := by
    intro x hx
    obtain ⟨j,eq⟩ := copies x hx
    exact (mem_filter.mp (eq ▸ mem_insert_self 0 _ : 0 ∈ row B x)).2
  have kc : K.card = 4 := by simp [K,card_image_of_injective _ (anchor_injective ar)]
  let R := (B 0 \ K).filter (fun x => petalDegree B x = 2)
  have enough : 4 ≤ R.card := regular_count full cov anch ar inside kc copies
  have split (x : Point) (hx : x ∈ R) : x ∈ B 0 ∧ petalDegree B x = 2 :=
    ⟨(mem_sdiff.mp (mem_filter.mp hx).1).1,(mem_filter.mp hx).2⟩
  have inj : Set.InjOn (centerPetalPairs B) (R : Set Point) := by
    intro x hx z hz eq
    exact center_pairs_inj full cov anch ar allLow lowCard spareUnique
      (split x hx).1 (split z hz).1 (split x hx).2 (split z hz).2 eq
  have sub : R.image (centerPetalPairs B) ⊆
      ((univ : Finset (Fin 4 × Fin 3)).powersetCard 2).filter (fun P =>
        ∀ w ∈ lowWords B, (P.filter fun p => w p.1 = p.2).card = 1) := by
    intro P hP
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hP
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩
    · exact (centerPetalPairs_degree B x).trans (split x hx).2
    · exact fun _ hw => center_pair_hits_once full cov allLow (split x hx).1 hw
  have cap := card_le_card sub
  rw [card_image_of_injOn inj] at cap
  exact enough.trans cap

#print axioms four_exact_center_pairs

end CoverForty.PencilRows
