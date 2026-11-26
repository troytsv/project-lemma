import EightAffineGeometry

namespace CoverForty.EightAffine

open Finset Incidence

private def load (B : Blocks) (P : Finset Point) (i : Block) : ℕ :=
  (P.filter (fun x => i ∈ row B x)).card

private theorem count_loads (B : Blocks) (P : Finset Point) (I : Finset Block) :
    (∑ i ∈ I, load B P i) = ∑ x ∈ P, (row B x ∩ I).card := by
  simp only [load,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← card_filter]
  simp [filter_mem_eq_inter,inter_comm]

set_option maxHeartbeats 1400000 in
/-- The punctured affine representative cannot be realized by eight doubled types. -/
theorem exclude {B : Blocks} (cap : ∀ i, (B i).card ≤ 12) (cov : L14.CoversPairs B)
    (slots : Fin 8 × Bool ↪ Point)
    (realizes : ∀ j c, row B (slots (j,c)) = core j) : False := by
  classical
  let fixed : Finset Point := univ.map slots
  let residual : Finset Point := univ \ fixed
  let proj (x : Point) := row B x ∩ ordinary
  let pure : Finset Point := residual.filter (fun x => (proj x).card = 3)
  let fiber (d : Fin 4) : Finset Point := pure.filter (fun x => proj x = direction d)
  let lows : Finset Point := low B \ fixed
  have fixed16 : fixed.card = 16 := by simp [fixed]
  have res24 : residual.card = 24 := by
    simp [residual,card_sdiff_of_subset (subset_univ _),fixed16]
  have fixedMem (j : Fin 8) (c : Bool) : slots (j,c) ∈ fixed :=
    mem_map.mpr ⟨_,mem_univ _,rfl⟩
  have load_le (i : Block) : load B residual i ≤ 12 := by
    have h : residual.filter (fun x => i ∈ row B x) ⊆ B i := by
      intro x hx
      simpa only [row,mem_filter,mem_univ,true_and] using (mem_filter.mp hx).2
    exact (card_le_card h).trans (cap i)
  have ordinary_load (i : Block) (hi : i ∈ ordinary) :
      load B residual i ≤ if i ∈ missing then 8 else 6 := by
    have count := ordinary_core_count i hi
    have fixedCount : load B fixed i = 2 * (if i ∈ missing then 2 else 3) := by
      simp only [load,fixed,card_filter,sum_map,Fintype.sum_prod_type,realizes]
      rw [show (∑ j : Fin 8, ∑ _c : Bool, if i ∈ core j then (1:ℕ) else 0) =
          2 * ∑ j : Fin 8, if i ∈ core j then (1:ℕ) else 0 by
        simp only [Fintype.sum_bool,mul_sum]
        apply sum_congr rfl
        intro j _
        split <;> decide]
      rw [← card_filter,count]
    have total : load B (residual ∪ fixed) i = (B i).card := by
      rw [show residual ∪ fixed = univ from sdiff_union_of_subset (subset_univ _)]
      unfold load
      apply congrArg Finset.card
      ext x
      simp [row]
    have separated : Disjoint residual fixed := disjoint_left.mpr (by simp [residual])
    have split : load B (residual ∪ fixed) i = load B residual i + load B fixed i := by
      simp only [load,filter_union,card_union_of_disjoint (separated.mono (filter_subset _ _) (filter_subset _ _))]
    rw [total,fixedCount] at split
    have := cap i
    split_ifs at * <;> omega
  have meets (x : Point) (j : Fin 8) : (proj x ∩ core j).Nonempty := by
    have h := positive_hits cov x (slots (j,false))
    rw [hits,realizes] at h
    obtain ⟨i,hi⟩ := card_pos.mp h
    obtain ⟨hx,hj⟩ := mem_inter.mp hi
    exact ⟨i,mem_inter.mpr ⟨mem_inter.mpr ⟨hx,core_ordinary j hj⟩,hj⟩⟩
  have geometry (x : Point) := affine_projection (R := proj x) inter_subset_right (meets x)
  have pureAt (y : Point) (hy : y ∈ pure) : ∃ d, proj y = direction d :=
    (geometry y).2.1 (mem_filter.mp hy).2
  have ordinarySpend : ∑ x ∈ residual, (proj x).card ≤ 80 := by
    rw [← count_loads B residual ordinary]
    exact (sum_le_sum ordinary_load).trans
      (show (∑ i ∈ ordinary, if i ∈ missing then 8 else 6 : ℕ) ≤ 80 by decide +kernel)
  have pure16 : 16 ≤ pure.card := by
    have p (x : Point) (hx : x ∈ residual) :
        4 ≤ (proj x).card + (if x ∈ pure then 1 else 0) := by
      have h := (geometry x).1
      by_cases a : (proj x).card = 3
      · simp [show x ∈ pure from mem_filter.mpr ⟨hx,a⟩,a]
      · simp [show x ∉ pure from fun hp => a (mem_filter.mp hp).2]
        omega
    have bound := sum_le_sum p
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,res24] at bound
    have eq : ∑ x ∈ residual, (if x ∈ pure then 1 else 0) = pure.card := by
      rw [← card_filter]
      apply congrArg Finset.card
      ext x
      simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨(mem_filter.mp h).1,h⟩⟩
    rw [eq] at bound
    omega
  have smallFiber (d : Fin 4) : (fiber d).card ≤ 6 := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (direction d \ missing).card by simp [direction_good])
    obtain ⟨hi,hiFree⟩ := mem_sdiff.mp hi
    have sub : fiber d ⊆ residual.filter (fun y => i ∈ row B y) := by
      intro y hy
      obtain ⟨hyP,hdir⟩ := mem_filter.mp hy
      have hm : i ∈ proj y := hdir ▸ hi
      exact mem_filter.mpr ⟨(mem_filter.mp hyP).1,(mem_inter.mp hm).1⟩
    exact (card_le_card sub).trans (by
      simpa [load,hiFree] using (ordinary_load i (direction_ordinary d hi)))
  let active := (univ : Finset (Fin 4)).filter fun d => (fiber d).Nonempty
  have coverPure : pure = active.biUnion fiber := by
    ext x
    constructor
    · intro hx
      obtain ⟨d,hd⟩ := pureAt x hx
      have f : x ∈ fiber d := mem_filter.mpr ⟨hx,hd⟩
      exact mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨mem_univ _,⟨x,f⟩⟩,f⟩
    · intro hx
      obtain ⟨d,_,hy⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp hy).1
  have active3 : 3 ≤ active.card := by
    have bound := card_biUnion_le_card_mul active fiber 6 (fun d _ => smallFiber d)
    rw [← coverPure] at bound
    omega
  have lowResidual4 : 4 ≤ lows.card := by
    have low20 := (population cap cov).1
    have split := card_sdiff_add_card_inter (low B) fixed
    have le := card_le_card (inter_subset_right (s₁ := low B) (s₂ := fixed))
    change 4 ≤ (low B \ fixed).card
    omega
  have notFixedPencil (x : Point) (hx : x ∈ lows) (j : Fin 8) : row B x ≠ core j := by
    intro eq
    have xr : rank B x = 4 := (mem_filter.mp (mem_sdiff.mp hx).1).2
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
        exact (mem_sdiff.mp hx).2 (same ▸ fixedMem j c)
      exact insert_subset (each false) (singleton_subset_iff.mpr (each true))
    have charged := sum_le_sum_of_subset (f := excess B x) sub
    have ao : a ∉ ({b} : Finset Point) := by simpa only [mem_singleton] using ab
    rw [sum_insert ao,sum_singleton] at charged
    have charge (c : Bool) : excess B x (slots (j,c)) = 3 := by
      simp [excess,hits,eq,realizes,core_card]
    change excess B x (slots (j,false)) + excess B x (slots (j,true)) ≤ _ at charged
    rw [charge,charge] at charged
    have budget := row_budget cap cov x
    omega
  have lowNotPure (x : Point) (hx : x ∈ lows) : (proj x).card ≠ 3 := by
    intro three
    have xres : x ∈ residual := mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
    have xr : rank B x = 4 := (mem_filter.mp (mem_sdiff.mp hx).1).2
    obtain ⟨d,hd⟩ := (geometry x).2.1 three
    have directionIn : direction d ⊆ row B x := hd ▸ inter_subset_left
    have one : ((row B x) \ direction d).card = 1 := by
      rw [card_sdiff_of_subset directionIn,show (row B x).card = 4 from xr,direction_card]
    obtain ⟨f,hf⟩ := card_eq_one.mp one
    have shape : row B x = insert f (direction d) := by
      rw [← sdiff_union_of_subset directionIn,hf]
      simp
    have xm : x ∈ fiber d := mem_filter.mpr ⟨mem_filter.mpr ⟨xres,three⟩,hd⟩
    have sub : pure \ fiber d ⊆ residual.filter (fun y => f ∈ row B y) := by
      intro y hy
      obtain ⟨hyp,hyf⟩ := mem_sdiff.mp hy
      obtain ⟨e,he⟩ := pureAt y hyp
      have de : d ≠ e := fun eq => hyf (mem_filter.mpr ⟨hyp,eq.symm ▸ he⟩)
      obtain ⟨i,hi⟩ := card_pos.mp (positive_hits cov x y)
      obtain ⟨hix,hiy⟩ := mem_inter.mp hi
      rw [shape] at hix
      refine mem_filter.mpr ⟨(mem_filter.mp hyp).1,?_⟩
      rcases mem_insert.mp hix with rfl | hi
      · exact hiy
      · have hin : i ∈ direction e := he ▸ mem_inter.mpr ⟨hiy,direction_ordinary d hi⟩
        exact False.elim (disjoint_left.mp (direction_disjoint d e de) hi hin)
    have out12 := (card_le_card sub).trans (load_le f)
    have split := card_sdiff_add_card_eq_card (show fiber d ⊆ pure from filter_subset _ _)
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
    have budget := row_budget cap cov x
    omega
  have lowOrdinary (x : Point) (hx : x ∈ lows) : proj x = row B x := by
    have rk : rank B x = 4 := (mem_filter.mp (mem_sdiff.mp hx).1).2
    have lower := (geometry x).1
    have ne := lowNotPure x hx
    apply eq_of_subset_of_card_le inter_subset_left
    change rank B x ≤ (proj x).card
    omega
  let other := lows.filter fun x => row B x ≠ missing
  have shapeOther (x : Point) (hx : x ∈ other) :
      row B x ⊆ goodSlots active ∧ active.card = 3 := by
    obtain ⟨hl,notMiss⟩ := mem_filter.mp hx
    have eq := lowOrdinary x hl
    have rk : rank B x = 4 := (mem_filter.mp (mem_sdiff.mp hl).1).2
    have attain : active ⊆ hitDirections (proj x) := by
      intro d hd
      obtain ⟨y,hy⟩ := (mem_filter.mp hd).2
      have he := (mem_filter.mp hy).2
      obtain ⟨i,hi⟩ := card_pos.mp (positive_hits cov x y)
      obtain ⟨hix,hiy⟩ := mem_inter.mp hi
      have hiO : i ∈ ordinary := (mem_inter.mp (eq.symm ▸ hix : i ∈ proj x)).2
      exact mem_filter.mpr ⟨mem_univ _,⟨i,mem_inter.mpr ⟨eq.symm ▸ hix,
        he ▸ mem_inter.mpr ⟨hiy,hiO⟩⟩⟩⟩
    have card4 : (proj x).card = 4 := eq ▸ rk
    rcases (geometry x).2.2 card4 (active3.trans (card_le_card attain)) with ⟨j,hj⟩ | hm | ⟨d3,dis⟩
    · exact False.elim (notFixedPencil x hl j (eq ▸ hj))
    · exact False.elim (notMiss (eq ▸ hm))
    have hitEq : active = hitDirections (proj x) :=
      eq_of_subset_of_card_le attain (by omega)
    refine ⟨?_,by rw [hitEq,d3]⟩
    intro i hi
    have hp : i ∈ proj x := eq.symm ▸ hi
    obtain ⟨d,hd⟩ := ordinary_partition i (mem_inter.mp hp).2
    have hm : d ∈ hitDirections (proj x) := mem_filter.mpr ⟨mem_univ _,⟨i,mem_inter.mpr ⟨hp,hd⟩⟩⟩
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨d,hitEq.symm ▸ hm,hd⟩,fun bad => disjoint_left.mp dis hp bad⟩
  have fewOther : other.card ≤ 1 := by
    by_contra! many
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < other.card by omega)
    have act := (shapeOther x hx).2
    let G := goodSlots active
    have six : G.card = 6 := by simp [G,goodSlots_card,act]
    have below (i : Block) (hi : i ∈ G) : load B (pure ∪ other) i ≤ 6 := by
      obtain ⟨hm,no⟩ := mem_sdiff.mp hi
      obtain ⟨d,_,hs⟩ := mem_biUnion.mp hm
      have ov : pure ∪ other ⊆ residual := by
        intro y hy
        rcases mem_union.mp hy with py | oy
        · exact (mem_filter.mp py).1
        · exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp (mem_filter.mp oy).1).2⟩
      have b := card_le_card (filter_subset_filter (fun y => i ∈ row B y) ov)
      exact b.trans (by simpa [load,no] using ordinary_load i (direction_ordinary d hs))
    have upper := sum_le_sum (s := G) below
    simp only [sum_const,nsmul_eq_mul,six,count_loads] at upper
    have separate : Disjoint pure other := by
      apply disjoint_left.mpr
      intro y py oy
      exact lowNotPure y (mem_filter.mp oy).1 (mem_filter.mp py).2
    rw [sum_union separate] at upper
    have p (y : Point) (hy : y ∈ pure) : 2 ≤ (row B y ∩ G).card := by
      obtain ⟨d,hd⟩ := pureAt y hy
      have f : y ∈ fiber d := mem_filter.mpr ⟨hy,hd⟩
      have on : d ∈ active := mem_filter.mpr ⟨mem_univ _,⟨y,f⟩⟩
      have sub : direction d \ missing ⊆ row B y ∩ G := by
        intro i hi
        obtain ⟨iD,iNo⟩ := mem_sdiff.mp hi
        have iP : i ∈ proj y := hd ▸ iD
        exact mem_inter.mpr ⟨(mem_inter.mp iP).1,mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨d,on,iD⟩,iNo⟩⟩
      exact (direction_good d).symm.trans_le (card_le_card sub)
    have o (y : Point) (hy : y ∈ other) : 4 ≤ (row B y ∩ G).card := by
      rw [inter_eq_left.mpr (shapeOther y hy).1]
      exact (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hy).1).1).2.ge
    have pp := sum_le_sum p
    have oo := sum_le_sum o
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at pp oo
    omega
  let pencil := lows.filter fun x => row B x = missing
  have fewPencil : pencil.card ≤ 2 := by
    by_cases h : pencil.Nonempty
    · obtain ⟨x,hx⟩ := h
      obtain ⟨hl,eq⟩ := mem_filter.mp hx
      have bound := multiplicity_le_two cap cov x (mem_filter.mp (mem_sdiff.mp hl).1).2
      exact (card_le_card (show pencil ⊆ univ.filter (fun y => row B y = row B x) from by
        intro y hy
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2.trans eq.symm⟩)).trans bound
    · simp [not_nonempty_iff_eq_empty.mp h]
  have split := card_filter_add_card_filter_not (s := lows) (fun x => row B x = missing)
  change pencil.card + other.card = lows.card at split
  omega

#print axioms exclude

end CoverForty.EightAffine
