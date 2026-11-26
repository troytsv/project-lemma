import PencilAllHigh
import PencilNineMarginals

/-! Four actual pencil rays exclude nine exterior low words at marginal equality. -/
namespace CoverForty.PencilRows
open Finset Incidence

theorem anchor_injective {B : Blocks} {anch : Fin 4 → Point}
    (ar : ∀ j, row B (anch j) = ray j) : Function.Injective anch := by
  have inj : Function.Injective ray := by decide +kernel
  intro i j h
  exact inj ((ar i).symm.trans ((congrArg (row B) h).trans (ar j)))

theorem regular_count {B : Blocks} (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B)
    (anch : Fin 4 → Point) (ar : ∀ j, row B (anch j) = ray j) {K : Finset Point}
    (inside : K ⊆ B 0) (kc : K.card = 4) (copies : ∀ x ∈ K, ∃ j, row B x = ray j) :
    4 ≤ ((B 0 \ K).filter (fun x => petalDegree B x = 2)).card := by
  let U := B 0 \ K
  let R := U.filter (fun x => petalDegree B x = 2)
  have total := pencil_slack full cov anch ar K copies
  let E := U \ R
  have pos (x : Point) (hx : x ∈ E) : 1 ≤ petalDegree B x - localFloor B K x := by
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hx
    have ne : petalDegree B x ≠ 2 := fun h => hn (mem_filter.mpr ⟨hu,h⟩)
    have lower := every_point_two_petals (fun i => (full i).le) cov anch ar x
    have eq : localFloor B K x = 2 := by
      simp [localFloor,(mem_sdiff.mp hu).2,(mem_sdiff.mp hu).1]
    omega
  have bound : E.card ≤ ∑ x, (petalDegree B x - localFloor B K x) := by
    calc _ = ∑ _ ∈ E, 1 := by simp
         _ ≤ ∑ x ∈ E, _ := sum_le_sum pos
         _ ≤ _ := sum_le_sum_of_subset (subset_univ E)
  have cut : E.card + R.card = U.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have uc : U.card = 8 := by
    change (B 0 \ K).card = 8
    rw [card_sdiff_of_subset inside,full,kc]
  change 4 ≤ R.card
  omega

theorem five_petal_slots {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (anch : Fin 4 → Point) (ar : ∀ j, row B (anch j) = ray j)
    {K : Finset Point} (inside : K ⊆ B 0) (kin : ∀ j, anch j ∈ K) (j : Fin 4) :
    ∑ x ∈ B 0 \ K, (row B x ∩ petalSet j).card ≤ 5 := by
  let n (x : Point) := (row B x ∩ petalSet j).card
  have cs : (petalSet j).card = 3 := (by decide +kernel : ∀ i, (petalSet i).card = 3) j
  have total : ∑ x, n x = 36 := by
    have cell (x : Point) : n x = ∑ i ∈ petalSet j, if x ∈ B i then 1 else 0 := by
      rw [← sum_filter]
      have eq : (petalSet j).filter (fun i => x ∈ B i) = row B x ∩ petalSet j := by
        ext i; simp [row,and_comm]
      simp [n,eq]
    simp_rw [cell]
    rw [sum_comm]
    simp [full,cs]
  have fixed : 3 ≤ ∑ x ∈ K, n x := by
    have h := single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (kin j)
    have eq : n (anch j) = 3 :=
      (by decide +kernel : ∀ k : Fin 4, (ray k ∩ petalSet k).card = 3) j |>.symm ▸
        (show n (anch j) = (ray j ∩ petalSet j).card by simp [n,ar])
    exact eq ▸ h
  have positive (x : Point) (hx : x ∈ exterior B) : 1 ≤ n x := by
    obtain ⟨w,hw⟩ := outside_contains_word cov anch ar x (mem_sdiff.mp hx).2
    have h := hw (mem_image_of_mem (fun i => petal i (w i)) (mem_univ j))
    exact card_pos.mpr ⟨_,mem_inter.mpr ⟨(mem_inter.mp h).1,mem_image_of_mem _ (mem_univ (w j))⟩⟩
  have extSize : (exterior B).card = 28 := by simp [exterior,card_sdiff_of_subset (subset_univ _),full]
  have ex : 28 ≤ ∑ x ∈ exterior B, n x := by
    calc 28 = ∑ _ ∈ exterior B, 1 := by simp [extSize]
         _ ≤ _ := sum_le_sum positive
  have cut := sum_sdiff (f := n) inside
  have outside := sum_sdiff (f := n) (subset_univ (B 0))
  change (∑ x ∈ exterior B, n x) + _ = _ at outside
  change (∑ x ∈ B 0 \ K, n x) ≤ _
  omega

private theorem regular_misses {B : Blocks} (cov : L14.CoversPairs B)
    (size : (lowWords B).card = 9) (equal : NineMarginalEquality (lowWords B))
    (light : ∀ i a, wordMarginal (lowWords B) i a ≤ 7)
    {x : Point} (reg : petalDegree B x = 2) :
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
    obtain ⟨hw,same⟩ := mem_filter.mp h
    rcases hit w hw with ha | hb
    · exact out (mem_insert.mpr (Or.inl (same.symm.trans ha)))
    · exact out (mem_insert.mpr (Or.inr (mem_singleton.mpr (same.symm.trans hb))))
  · exact (nine_no_cross_cover size equal light same a b hit).elim

theorem pencil_centers_force_two_missing {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (anch : Fin 4 → Point) (ar : ∀ j, row B (anch j) = ray j)
    (misses : ∀ x ∈ B 0, petalDegree B x = 2 → ∃ k, (row B x ∩ petalSet k).card = 2 ∧
      ∃ a, wordMarginal (lowWords B) k a = 0) :
    ∃ (i j : Fin 4) (a b : Fin 3), i ≠ j ∧
      wordMarginal (lowWords B) i a = 0 ∧ wordMarginal (lowWords B) j b = 0 := by
  let K := univ.image anch
  have kin (j : Fin 4) : anch j ∈ K := mem_image_of_mem _ (mem_univ j)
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
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < R.card by omega)
  obtain ⟨j,_,a,ha⟩ := misses x (mem_sdiff.mp (mem_filter.mp hx).1).1 (mem_filter.mp hx).2
  by_contra no
  have all (y : Point) (hy : y ∈ R) : (row B y ∩ petalSet j).card = 2 := by
    obtain ⟨k,hk,b,hb⟩ := misses y (mem_sdiff.mp (mem_filter.mp hy).1).1 (mem_filter.mp hy).2
    by_cases same : j = k
    · exact same ▸ hk
    · exact (no ⟨j,k,a,b,same,ha,hb⟩).elim
  have lower : 2 * R.card ≤ ∑ y ∈ B 0 \ K, (row B y ∩ petalSet j).card := by
    calc _ = ∑ _ ∈ R, 2 := by simp [Nat.mul_comm]
         _ = ∑ y ∈ R, (row B y ∩ petalSet j).card := sum_congr rfl (fun y hy => (all y hy).symm)
         _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have upper := five_petal_slots full cov anch ar inside kin j
  omega

theorem pencil_nine_centers_impossible {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (anch : Fin 4 → Point) (ar : ∀ j, row B (anch j) = ray j)
    (size : (lowWords B).card = 9) (equal : NineMarginalEquality (lowWords B)) : False := by
  have light : ∀ i a, wordMarginal (lowWords B) i a ≤ 7 :=
    low_words_load_of_rays (fun i => (full i).le) cov anch ar
  obtain ⟨i,j,a,b,ne,ha,hb⟩ := pencil_centers_force_two_missing full cov anch ar
    (fun _ _ reg => regular_misses cov size equal light reg)
  exact nine_no_two_missing equal ne ha hb

#print axioms pencil_centers_force_two_missing
#print axioms pencil_nine_centers_impossible
end CoverForty.PencilRows
