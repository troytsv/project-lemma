import NineAffineGeometry

namespace CoverForty.NineAffine
open Finset Incidence

private def load (B : Blocks) (P : Finset Point) (i : Block) : ℕ :=
  (P.filter (fun x => i ∈ row B x)).card

set_option maxHeartbeats 1200000 in
/-- The affine nine-pencil representative cannot be realized by doubled rows. -/
theorem exclude {B : Blocks} (cap : ∀ i, (B i).card ≤ 12) (cov : L14.CoversPairs B)
    (slots : Fin 9 × Bool ↪ Point)
    (realizes : ∀ j c, row B (slots (j,c)) = core j) : False := by
  classical
  let fixed : Finset Point := univ.map slots
  let residual : Finset Point := univ \ fixed
  let proj (x : Point) := row B x ∩ ordinary
  let pure : Finset Point := residual.filter (fun x => (proj x).card = 3)
  let fiber (d : Fin 4) : Finset Point := pure.filter (fun x => proj x = direction d)
  have fixed18 : fixed.card = 18 := by simp [fixed]
  have res22 : residual.card = 22 := by
    simp [residual,card_sdiff_of_subset (subset_univ _),fixed18]
  have fixedMem (j : Fin 9) (c : Bool) : slots (j,c) ∈ fixed :=
    mem_map.mpr ⟨_,mem_univ _,rfl⟩
  have load_le (i : Block) : load B residual i ≤ 12 := by
    have h : residual.filter (fun x => i ∈ row B x) ⊆ B i := by
      intro x hx
      simpa only [row,mem_filter,mem_univ,true_and] using (mem_filter.mp hx).2
    exact (card_le_card h).trans (cap i)
  have load_six (i : Block) (hi : i ∈ ordinary) : load B residual i ≤ 6 := by
    have count := ordinary_core_count i hi
    have fixed6 : load B fixed i = 6 := by
      simp only [load,fixed,card_filter,sum_map,Fintype.sum_prod_type,realizes,
        Fintype.sum_bool,← two_mul,← mul_sum]
      rw [← card_filter,count]
      rfl
    have total : load B (residual ∪ fixed) i = (B i).card := by
      rw [show residual ∪ fixed = univ from sdiff_union_of_subset (subset_univ _)]
      unfold load
      congr 1
      ext x
      simp [row]
    have separated : Disjoint residual fixed := disjoint_left.mpr (by simp [residual])
    have split : load B (residual ∪ fixed) i = load B residual i + load B fixed i := by
      simp only [load,filter_union,card_union_of_disjoint (separated.mono (filter_subset _ _) (filter_subset _ _))]
    rw [total,fixed6] at split
    have := cap i
    omega
  have meets (x : Point) (j : Fin 9) : (proj x ∩ core j).Nonempty := by
    have h := positive_hits cov x (slots (j,false))
    rw [hits,realizes] at h
    obtain ⟨i,hi⟩ := card_pos.mp h
    obtain ⟨hx,hj⟩ := mem_inter.mp hi
    exact ⟨i,mem_inter.mpr ⟨mem_inter.mpr ⟨hx,core_ordinary j hj⟩,hj⟩⟩
  have geometry (x : Point) := affine_projection (R := proj x) inter_subset_right (meets x)
  have pureAt (y : Point) (hy : y ∈ pure) : ∃ d, proj y = direction d :=
    (geometry y).2.1 (mem_filter.mp hy).2
  have ordinarySpend : ∑ x ∈ residual, (proj x).card ≤ 72 := by
    have eq (x : Point) : (proj x).card = ∑ i ∈ ordinary, if i ∈ row B x then 1 else 0 := by
      rw [← card_filter]
      simp [proj,filter_mem_eq_inter,inter_comm]
    simp_rw [eq]
    rw [sum_comm]
    simp_rw [← card_filter]
    exact (sum_le_sum (s := ordinary) load_six).trans (by simp [ordinary_card])
  have pure16 : 16 ≤ pure.card := by
    have p (x : Point) (hx : x ∈ residual) :
        4 ≤ (proj x).card + (if x ∈ pure then 1 else 0) := by
      have h := (geometry x).1
      by_cases a : (proj x).card = 3
      · simp [show x ∈ pure from mem_filter.mpr ⟨hx,a⟩,a]
      · simp [show x ∉ pure from fun hp => a (mem_filter.mp hp).2]
        omega
    have bound := sum_le_sum p
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,res22] at bound
    have eq : ∑ x ∈ residual, (if x ∈ pure then 1 else 0) = pure.card := by
      rw [← card_filter]
      congr 1
      ext x
      exact ⟨fun hx => (mem_filter.mp hx).2,fun hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,hx⟩⟩
    rw [eq] at bound
    omega
  have low20 := (population cap cov).1
  obtain ⟨x,hx,outside⟩ := exists_mem_notMem_of_card_lt_card
    (show fixed.card < (low B).card by omega)
  have xr : rank B x = 4 := (mem_filter.mp hx).2
  have xcard : (row B x).card = 4 := xr
  have row5 : ∑ y ∈ univ.erase x, excess B x y ≤ 5 := by
    have h := row_budget cap cov x
    omega
  have xres : x ∈ residual := mem_sdiff.mpr ⟨mem_univ _,outside⟩
  have notPencil (j : Fin 9) : row B x ≠ core j := by
    intro eq
    let a := slots (j,false)
    let b := slots (j,true)
    have ab : a ≠ b := by
      intro same
      have bad := congrArg Prod.snd (slots.injective same)
      simp at bad
    have sub : ({a,b} : Finset Point) ⊆ univ.erase x := by
      have each (c : Bool) : slots (j,c) ∈ univ.erase x := by
        refine mem_erase.mpr ⟨?_,mem_univ _⟩
        intro same
        exact outside (same ▸ fixedMem j c)
      exact insert_subset (each false) (singleton_subset_iff.mpr (each true))
    have charged := sum_le_sum_of_subset (f := excess B x) sub
    have ao : a ∉ ({b} : Finset Point) := by simpa only [mem_singleton] using ab
    rw [sum_insert ao,sum_singleton] at charged
    have charge (c : Bool) : excess B x (slots (j,c)) = 3 := by
      simp [excess,hits,eq,realizes,core_card]
    change excess B x (slots (j,false)) + excess B x (slots (j,true)) ≤ _ at charged
    rw [charge,charge] at charged
    omega
  have extra (d : Fin 4) (inside : direction d ⊆ row B x) :
      ∃ f : Block, f ∉ direction d ∧ row B x = insert f (direction d) := by
    have dcard : (direction d).card = 3 := direction_card d
    have one : ((row B x) \ direction d).card = 1 := by
      rw [card_sdiff_of_subset inside,xcard,dcard]
    obtain ⟨f,hf⟩ := card_eq_one.mp one
    have fe : f ∈ row B x \ direction d := hf.symm ▸ mem_singleton_self f
    refine ⟨f,(mem_sdiff.mp fe).2,?_⟩
    rw [← sdiff_union_of_subset inside,hf]
    simp
  have notInDirection (y : Point) (hy : y ∈ pure) (d : Fin 4) (hne : proj y ≠ direction d)
      (i : Block) (hi : i ∈ direction d) : i ∉ row B y := by
    intro same
    obtain ⟨e,he⟩ := pureAt y hy
    have distinct : d ≠ e := fun q => hne (q ▸ he)
    have ine : i ∈ direction e := he ▸ mem_inter.mpr ⟨same,direction_ordinary d hi⟩
    exact disjoint_left.mp (direction_disjoint d e distinct) hi ine
  have outsideFiber (d : Fin 4) (f : Block) (shape : row B x = insert f (direction d)) :
      pure \ fiber d ⊆ residual.filter (fun y => f ∈ row B y) := by
    intro y hy
    obtain ⟨hyP,hyQ⟩ := mem_sdiff.mp hy
    have ne : proj y ≠ direction d := fun he => hyQ (mem_filter.mpr ⟨hyP,he⟩)
    obtain ⟨i,hi⟩ := card_pos.mp (positive_hits cov x y)
    obtain ⟨hix,hiy⟩ := mem_inter.mp hi
    rw [shape] at hix
    rcases mem_insert.mp hix with rfl | hin
    · exact mem_filter.mpr ⟨(mem_filter.mp hyP).1,hiy⟩
    · exact False.elim (notInDirection y hyP d ne i hin hiy)
  have pureSplit (d : Fin 4) : pure.card = (pure \ fiber d).card + (fiber d).card := by
    have sub : fiber d ⊆ pure := filter_subset _ _
    rw [card_sdiff_of_subset sub]
    have := card_le_card sub
    omega
  have smallFiber (d : Fin 4) : (fiber d).card ≤ 6 := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (direction d).card by simp [direction_card])
    have sub : fiber d ⊆ residual.filter (fun y => i ∈ row B y) := by
      intro y hy
      obtain ⟨hyP,hdir⟩ := mem_filter.mp hy
      have hm : i ∈ proj y := hdir ▸ hi
      exact mem_filter.mpr ⟨(mem_filter.mp hyP).1,(mem_inter.mp hm).1⟩
    exact (card_le_card sub).trans (load_six i (direction_ordinary d hi))
  have lowproj : (proj x).card ≤ 4 := (card_le_card inter_subset_left).trans_eq xcard
  rcases (show (proj x).card = 3 ∨ (proj x).card = 4 from by have := (geometry x).1; omega)
    with three | four
  · obtain ⟨d,hdir⟩ := (geometry x).2.1 three
    have directionIn : direction d ⊆ row B x := hdir ▸ inter_subset_left
    obtain ⟨f,_,shape⟩ := extra d directionIn
    have outside12 := (card_le_card (outsideFiber d f shape)).trans (load_le f)
    have xm : x ∈ fiber d := mem_filter.mpr ⟨mem_filter.mpr ⟨xres,three⟩,hdir⟩
    have charged (y : Point) (hy : y ∈ (fiber d).erase x) : 2 ≤ excess B x y := by
      have hym := (mem_filter.mp (mem_of_mem_erase hy)).2
      have subs : direction d ⊆ row B x ∩ row B y := subset_inter directionIn (hym ▸ inter_subset_left)
      have bound := card_le_card subs
      rw [direction_card] at bound
      change 3 ≤ hits B x y at bound
      unfold excess
      omega
    have p := sum_le_sum charged
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at p
    have all := sum_le_sum_of_subset (f := excess B x) (erase_subset_erase x (subset_univ (fiber d)))
    have card := card_erase_add_one xm
    have split := pureSplit d
    omega
  · have eq : proj x = row B x := eq_of_subset_of_card_le inter_subset_left (by omega)
    rcases (geometry x).2.2 four with ⟨j,hj⟩ | ⟨d,hd⟩
    · exact notPencil j (eq ▸ hj)
    · obtain ⟨f,_,shape⟩ := extra d (eq ▸ hd)
      have fm : f ∈ row B x := shape ▸ mem_insert_self f (direction d)
      have fo : f ∈ ordinary := (mem_inter.mp (eq ▸ fm : f ∈ proj x)).2
      have outside6 := (card_le_card (outsideFiber d f shape)).trans (load_six f fo)
      have inside6 := smallFiber d
      have split := pureSplit d
      omega

#print axioms exclude
end CoverForty.NineAffine
