import PencilEightBound
import PencilTwoMissing
import LowBlock

namespace CoverForty.PencilRows
open Finset Incidence

/-- A full low block exhausts each of its points' repeat allowances internally. -/
theorem full_low_block_exact_outside {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {a : Block} (size : (B a).card = 12)
    (allLow : ∀ x ∈ B a, rank B x = 4) {x y : Point} (hx : x ∈ B a) (hy : y ∉ B a) :
    hits B x y = 1 := by
  have inside := (full_low_block cap cov size allLow).1 x hx
  have yx : y ≠ x := fun e => hy (e ▸ hx)
  have sub : insert y ((B a).erase x) ⊆ univ.erase x := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · simp [yx]
    · exact mem_erase.mpr ⟨(mem_erase.mp hz).1, mem_univ _⟩
  have b := sum_le_sum_of_subset (f := excess B x) sub
  rw [sum_insert (by simp [hy]), inside] at b
  have r := row_budget cap cov x
  rw [allLow x hx] at r
  have pos := positive_hits cov x y
  change hits B x y - 1 + 5 ≤ ∑ q ∈ univ.erase x, excess B x q at b
  omega

theorem injective_exterior_words_card {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (anch : Fin 4 → Point) (ar : ∀ j, row B (anch j) = ray j)
    (inj : Set.InjOn (row B) (outsideLow B : Set Point)) :
    (lowWords B).card = (outsideLow B).card := by
  classical
  obtain ⟨_,words,rows,_⟩ := physical_words cap cov anch ar
  have all : lowWords B = univ.image words := by
    ext w
    constructor
    · intro hw
      obtain ⟨x,hx,eq⟩ := word_mem.mp hw
      exact mem_image.mpr ⟨⟨x,hx⟩,mem_univ _,wordRow_inj ((rows ⟨x,hx⟩).symm.trans eq)⟩
    · intro hw
      obtain ⟨x,_,rfl⟩ := mem_image.mp hw
      exact word_mem.mpr ⟨x,x.property,rows x⟩
  have injective : Function.Injective words := by
    intro x y eq
    exact Subtype.ext (inj x.property y.property ((rows x).trans ((congrArg wordRow eq).trans (rows y).symm)))
  rw [all,card_image_of_injective _ injective]
  simp [outsideLow]

theorem injective_exterior_words_full_low {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (anch : Fin 4 → Point) (ar : ∀ j, row B (anch j) = ray j)
    (inj : Set.InjOn (row B) (outsideLow B : Set Point)) (bound : (lowWords B).card ≤ 8) :
    (lowWords B).card = 8 ∧ ∀ x ∈ B 0, rank B x = 4 := by
  have cap (i : Block) := (full i).le
  have eq := injective_exterior_words_card cap cov anch ar inj
  have population_low := (population cap cov).1
  have split := card_sdiff_add_card_inter (low B) (B 0)
  change (outsideLow B).card + _ = _ at split
  have sub : low B ∩ B 0 ⊆ B 0 := inter_subset_right
  have card_le := card_le_card sub
  rw [full] at card_le
  have all : low B ∩ B 0 = B 0 := by
    apply eq_of_subset_of_card_le sub
    rw [full]
    omega
  refine ⟨by omega, fun x hx => ?_⟩
  have membership : x ∈ low B ∩ B 0 := all.symm ▸ hx
  exact (mem_filter.mp (mem_inter.mp membership).1).2

private theorem regular_misses_at_eight {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (allLow : ∀ x ∈ B 0, rank B x = 4)
    (noCross : ∀ i j : Fin 4, i ≠ j → ∀ a b : Fin 3,
      (∀ w ∈ lowWords B, w i = a ∨ w j = b) →
      (∀ w ∈ lowWords B, w i = a → w j ≠ b) → False)
    {x : Point} (inside : x ∈ B 0) (reg : petalDegree B x = 2) :
    ∃ k, (row B x ∩ petalSet k).card = 2 ∧ ∃ c, wordMarginal (lowWords B) k c = 0 := by
  have card := (centerPetalPairs_degree B x).trans reg
  obtain ⟨⟨i,a⟩,⟨j,b⟩,_,eq⟩ := card_eq_two.mp card
  have hit (w : Word) (hw : w ∈ lowWords B) : w i = a ∨ w j = b := by
    obtain ⟨p,hp,h⟩ := centerPetalPairs_hits cov x hw
    rw [eq] at hp
    rcases mem_insert.mp hp with rfl | rest
    · exact Or.inl h
    · obtain rfl := mem_singleton.mp rest
      exact Or.inr h
  by_cases same : i = j
  · subst j
    have whole : ((centerPetalPairs B x).filter (fun p => p.1 = i)) = centerPetalPairs B x := by
      apply filter_true_of_mem
      intro p hp
      rw [eq] at hp
      rcases mem_insert.mp hp with rfl | rest
      · rfl
      · exact congrArg Prod.fst (mem_singleton.mp rest)
    refine ⟨i,(centerPetalPairs_ray_card B x i).symm.trans ((congrArg Finset.card whole).trans card),?_⟩
    have short : ({a,b} : Finset (Fin 3)).card < (univ : Finset (Fin 3)).card := by
      have two := card_insert_le a ({b} : Finset (Fin 3))
      simp at two ⊢
      omega
    obtain ⟨c,_,out⟩ := exists_mem_notMem_of_card_lt_card short
    refine ⟨c,card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)⟩
    intro w h
    obtain ⟨hw,cw⟩ := mem_filter.mp h
    rcases hit w hw with ha | hb
    · exact out (mem_insert.mpr (Or.inl (cw.symm.trans ha)))
    · exact out (mem_insert.mpr (Or.inr (mem_singleton.mpr (cw.symm.trans hb))))
  · apply False.elim
    refine noCross i j same a b hit ?_
    intro w hw wa wb
    obtain ⟨y,hy,ry⟩ := word_mem.mp hw
    have exactOverlap := full_low_block_exact_outside (fun k => (full k).le) cov (full 0)
      allLow inside (mem_sdiff.mp hy).2
    have memX (p : Fin 4 × Fin 3) (hp : p ∈ ({(i,a),(j,b)} : Finset (Fin 4 × Fin 3))) :
        petal p.1 p.2 ∈ row B x := (mem_filter.mp (eq.symm ▸ hp : p ∈ centerPetalPairs B x)).2
    have memY (k : Fin 4) (c : Fin 3) (h : w k = c) : petal k c ∈ row B y := by
      rw [ry]
      exact (word_petal _ _ _).mpr h
    have sub : ({petal i a, petal j b} : Finset Block) ⊆ row B x ∩ row B y := by
      refine insert_subset ?_ (singleton_subset_iff.mpr ?_)
      · exact mem_inter.mpr ⟨memX (i,a) (mem_insert_self ..),memY i a wa⟩
      · exact mem_inter.mpr ⟨memX (j,b) (mem_insert_of_mem (mem_singleton_self _)),memY j b wb⟩
    have h := card_le_card sub
    have different : petal i a ≠ petal j b := fun e =>
      same (congrArg Prod.fst (@petal_inj (i,a) (j,b) e))
    rw [card_pair different] at h
    change 2 ≤ hits B x y at h
    omega

/-- Four pencil rays force a repeated rank-four type outside their common block. -/
theorem no_injective_pencil {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (anch : Fin 4 → Point) (ar : ∀ j, row B (anch j) = ray j)
    (inj : Set.InjOn (row B) (outsideLow B : Set Point)) : False := by
  have cap (i : Block) := (full i).le
  have dist : TwoDistances (lowWords B) :=
    fun _ hw _ hv ne => pencil_word_agreements cap cov anch ar hw hv ne
  have bound := pencil_words_le_eight full cov anch ar
  obtain ⟨size,allLow⟩ := injective_exterior_words_full_low full cov anch ar inj bound
  obtain ⟨i,j,a,b,ne,ma,mb⟩ := pencil_centers_force_two_missing full cov anch ar
    (fun _ hx h => regular_misses_at_eight full cov allLow
      (fun _ _ ne a b => eight_no_cross_partition (lowWords B) dist size ne a b) hx h)
  have omitted (k : Fin 4) (c : Fin 3) (count : wordMarginal (lowWords B) k c = 0) :
      ∀ w ∈ lowWords B, w k ≠ c := by
    intro w hw he
    have present : w ∈ (lowWords B).filter (fun w => w k = c) := mem_filter.mpr ⟨hw,he⟩
    have positive := card_pos.mpr ⟨w,present⟩
    change 0 < wordMarginal (lowWords B) k c at positive
    omega
  have h := pencil_two_missing_bound cap cov anch ar ne a b (omitted i a ma) (omitted j b mb)
  omega

#print axioms no_injective_pencil

end CoverForty.PencilRows
