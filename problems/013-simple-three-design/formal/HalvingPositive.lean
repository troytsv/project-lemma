import HalvingIsomorphism

namespace Design16.Halving
open Finset
set_option maxRecDepth 14000
set_option maxHeartbeats 18000000

private def turnedTag (jt : Fin 5 × Point) : Fin 5 × Point :=
  (Fin.ofNat 5 (jt.1.val+1),turn jt.2)

private def translatedTag (i : Fin 4) (jt : Fin 5 × Point) : Fin 5 × Point :=
  (jt.1,translate (generator i) jt.2)

private theorem turn_comp : ∀ (jt : Fin 5 × Point) (p : Point),
    turn (pointImage jt p) = pointImage (turnedTag jt) p := by decide +kernel

private theorem shift_comp : ∀ (i : Fin 4) (jt : Fin 5 × Point) (p : Point),
    translate (generator i) (pointImage jt p) = pointImage (translatedTag i jt) p := by decide +kernel

theorem orbitInvariant (B : Block) : Invariant (orbit B) := by
  intro U hU
  obtain ⟨jt,_,rfl⟩ := mem_image.mp hU
  constructor
  · rw [image_image,show turn ∘ pointImage jt = pointImage (turnedTag jt) from funext (turn_comp jt)]
    exact mem_image.mpr ⟨turnedTag jt,mem_univ _,rfl⟩
  · intro i
    rw [image_image,show translate (generator i) ∘ pointImage jt = pointImage (translatedTag i jt)
      from funext (shift_comp i jt)]
    exact mem_image.mpr ⟨translatedTag i jt,mem_univ _,rfl⟩

theorem hostInvariant (a b : Nat) : Invariant (hostOf a b) := by
  intro B h
  rcases mem_union.mp h with h | h
  · obtain ⟨h1,h2⟩ := orbitInvariant (ofMask a) B h
    exact ⟨mem_union_left _ h1,fun i => mem_union_left _ (h2 i)⟩
  · obtain ⟨h1,h2⟩ := orbitInvariant (ofMask b) B h
    exact ⟨mem_union_right _ h1,fun i => mem_union_right _ (h2 i)⟩

noncomputable def imagePerm (jt : Fin 5 × Point) : Equiv.Perm Point :=
  Equiv.ofBijective (pointImage jt) ⟨pointImage_inj jt,Finite.surjective_of_injective (pointImage_inj jt)⟩

theorem imagePerm_apply (jt : Fin 5 × Point) (p : Point) : imagePerm jt p = pointImage jt p := rfl

theorem imagePerm_set (jt : Fin 5 × Point) (B : Block) :
    (imagePerm jt).finsetCongr B = B.image (pointImage jt) := by
  rw [Equiv.finsetCongr_apply,map_eq_image]
  rfl

theorem countInvariant {H : Family} (h : Invariant H) (jt : Fin 5 × Point) (T : Block) :
    countAcross H (T.image (pointImage jt)) = countAcross H T := by
  have keep : relabel (imagePerm jt) H = H := by
    apply eq_of_subset_of_card_le _ (by simp [relabel])
    intro B hb
    obtain ⟨A,hA,rfl⟩ := mem_map.mp hb
    change (imagePerm jt).finsetCongr A ∈ H
    rw [imagePerm_set]
    exact invariant_image h jt hA
  have other := relabel_count (imagePerm jt) H T
  rw [keep,imagePerm_set] at other
  exact other

structure TripleRow where
  rep : Mask
  moved : List Mask

def ValidTriple (r : TripleRow) : Prop := (ofMask r.rep.val).card = 3 ∧ r.moved.length = 80 ∧
  ∀ jt : Fin 5 × Point, rawMove jt r.rep.val = (r.moved[moveIndex jt]!).val

theorem realizeTriple {r : TripleRow} (hr : ValidTriple r) :
    orbit (ofMask r.rep.val) = decode r.moved.toFinset := by
  ext B
  constructor
  · intro h
    obtain ⟨jt,_,rfl⟩ := mem_image.mp h
    have hi : moveIndex jt < r.moved.length := by
      rw [hr.2.1]
      unfold moveIndex
      have := jt.1.isLt
      have := jt.2.isLt
      omega
    have hh := hr.2.2 jt
    rw [getElem!_pos r.moved _ hi] at hh
    apply mem_image.mpr
    refine ⟨r.moved[moveIndex jt], List.mem_toFinset.mpr (List.getElem_mem hi),?_⟩
    rw [←hh,rawMove_spec]
  · intro h
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hm)
    have h80 : i < 80 := hr.2.1 ▸ hi
    let jt : Fin 5 × Point := (⟨i/16,by omega⟩,⟨i%16,by omega⟩)
    have hj : moveIndex jt = i := by change i/16*16+i%16=i; omega
    have hh := hr.2.2 jt
    rw [hj,getElem!_pos r.moved _ hi,eq] at hh
    exact mem_image.mpr ⟨jt,mem_univ _,by rw [←rawMove_spec,hh]⟩

theorem validTripleCons {r : TripleRow} {rs : List TripleRow}
    (head : ValidTriple r) (tail : ∀ x ∈ rs, ValidTriple x) : ∀ x ∈ r::rs, ValidTriple x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact head
  · exact tail x hx

theorem allTripleCoverage (rs : List TripleRow) (hv : ∀ r ∈ rs, ValidTriple r)
    (hn : (rs.flatMap TripleRow.moved).Nodup) (hl : (rs.flatMap TripleRow.moved).length = 560) :
    ∀ T : Block, T.card = 3 → ∃ r ∈ rs, ∃ jt : Fin 5 × Point, T = (ofMask r.rep.val).image (pointImage jt) := by
  let U := decode (rs.flatMap TripleRow.moved).toFinset
  let all := (univ : Block).powersetCard 3
  have mem (T : Block) (ht : T ∈ U) : ∃ r ∈ rs, T ∈ orbit (ofMask r.rep.val) := by
    obtain ⟨m,hm,rfl⟩ := mem_image.mp ht
    obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hm)
    exact ⟨r,hr,(realizeTriple (hv r hr)).symm ▸ mem_image.mpr ⟨m,List.mem_toFinset.mpr h,rfl⟩⟩
  have sub : U ⊆ all := by
    intro T ht
    obtain ⟨r,hr,memOrb⟩ := mem T ht
    obtain ⟨jt,_,rfl⟩ := mem_image.mp memOrb
    apply mem_powersetCard.mpr
    refine ⟨subset_univ _,?_⟩
    rw [card_image_of_injective _ (pointImage_inj jt)]
    exact (hv r hr).1
  have same : U = all := by
    apply eq_of_subset_of_card_le sub
    rw [show U.card = _ from decodedSize _ hn,hl]
    simp only [all,card_powersetCard,card_univ,Fintype.card_fin]
    decide
  intro T ht
  obtain ⟨r,hr,memOrb⟩ := mem T (same.symm ▸ mem_powersetCard.mpr ⟨subset_univ _,ht⟩)
  obtain ⟨jt,_,eq⟩ := mem_image.mp memOrb
  exact ⟨r,hr,jt,eq.symm⟩

theorem decodedTripCount (ls : List Mask) (nd : ls.Nodup) (t : Mask) :
    countAcross (decode ls.toFinset) (ofMask t.val) = (ls.filter (contained t)).length := by
  have e : (decode ls.toFinset).filter (fun B => ofMask t.val ⊆ B) = decode (ls.filter (contained t)).toFinset := by
    ext B
    simp only [decode,mem_filter,mem_image,List.mem_toFinset,List.mem_filter]
    constructor
    · rintro ⟨⟨m,hm,rfl⟩,hb⟩
      exact ⟨m,⟨hm,by simpa [contained] using (subsetMask_iff _ _ t.isLt).mp hb⟩,rfl⟩
    · rintro ⟨m,⟨hm,hb⟩,rfl⟩
      exact ⟨⟨m,hm,rfl⟩,(subsetMask_iff _ _ t.isLt).mpr (by simpa [contained] using hb)⟩
  unfold countAcross
  rw [e,decodedSize _ (nd.filter _)]

theorem decode_injective : Function.Injective decode := Finset.image_injective ofMask_inj

theorem decodeEq_implies_check {a b : List Mask} (same : decode a.toFinset = decode b.toFinset) :
    equalMaskSets a b = true := by
  have e := decode_injective same
  simp only [equalMaskSets,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem]
  refine ⟨fun m hm => ?_,fun m hm => ?_⟩
  · exact List.mem_toFinset.mp (e ▸ List.mem_toFinset.mpr hm)
  · exact List.mem_toFinset.mp (e.symm ▸ List.mem_toFinset.mpr hm)

end Design16.Halving
