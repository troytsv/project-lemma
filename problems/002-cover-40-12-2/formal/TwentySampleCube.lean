import TwentySampleScarcity

namespace CoverForty.TwentySample.Cube338
open Finset Incidence SmallCore BranchPrice GradedPrice

def chosen := maskRow 338
def seed : Prefix := fixedPrefix 4 firstFour + {chosen}
def axes : Finset Mask := {maskRow 212,maskRow 263,maskRow 537,chosen}
def exceptional : Finset Mask := {maskRow 424,maskRow 674,maskRow 1162}
private def binCodes := [1416,2145,4193,8289,16481]
def singleBin : Finset Mask := (binCodes.map maskRow).toFinset
def others : Finset Mask := {maskRow 928,maskRow 1666,maskRow 1920}

set_option maxHeartbeats 800000
set_option maxRecDepth 20000

private def fixedCodes := [212,263,537,1121,170,338]
private def axesCodes := [212,263,537,338]
private def candidates := (chooseMasks (List.finRange 15) 4).filter (fun m =>
  fixedCodes.all (fun r => (r &&& m) != 0) && axesCodes.all (fun r => maskRank (r &&& m) == 1))

private theorem screened : ∀ m ∈ candidates, maskRow m ∈ seed.toFinset ∨
    maskRow m ∈ exceptional ∪ (others ∪ singleBin) := by decide +kernel

private theorem cheap_catalogue : ∀ T ∈ (univ : Finset Block).powersetCard 4,
    T ∉ seed.toFinset → (∀ a ∈ axes, rowExcess a T = 0) →
    (∀ a ∈ seed.toFinset, (a ∩ T).Nonempty) → T ∈ exceptional ∪ (others ∪ singleBin) := by
  intro T ht fresh cost hits
  obtain ⟨m,hm,rfl⟩ := rankMask_complete (mem_powersetCard.mp ht).2
  have allHit (r : ℕ) (hr : r ∈ fixedCodes) : r &&& m ≠ 0 := by
    have h := hits _ ((by decide +kernel : ∀ i ∈ fixedCodes, maskRow i ∈ seed.toFinset) r hr)
    intro e
    rw [← maskRow_and,e,maskRow_zero] at h
    exact not_nonempty_empty h
  have unit (r : ℕ) (hr : r ∈ axesCodes) : maskRank (r &&& m) = 1 := by
    have aa := (by decide +kernel : ∀ i ∈ axesCodes, maskRow i ∈ axes) r hr
    have ha := (by decide +kernel : axes ⊆ seed.toFinset) aa
    have pos := card_pos.mpr (hits _ ha)
    have c := cost _ aa
    unfold rowExcess at c
    rw [maskRank_eq,maskRow_and]
    omega
  apply (screened m ?_).resolve_left fresh
  apply List.mem_filter.mpr
  exact ⟨hm,Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr (fun r hr => by simpa using allHit r hr),
    List.all_eq_true.mpr (fun r hr => by simpa using unit r hr)⟩⟩

private theorem clash : ∀ X ∈ singleBin, ∀ Y ∈ singleBin, X ≠ Y →
    ¬ resourceFit (seed + ({X,Y} : Finset Mask).val) := by
  intro X hx Y hy ne h
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
  let N := seed + ({maskRow u,maskRow v} : Finset Mask).val
  have cut := (by decide +kernel : ∀ i ∈ binCodes, ∀ j ∈ binCodes, i ≠ j →
    maskRow i ∩ maskRow j = ∅ ∨ 8 < prefixCharge (seed + ({maskRow i,maskRow j} : Finset Mask).val) (maskRow 1121)) u hu v hv (fun e => ne (congrArg maskRow e))
  have mx : maskRow u ∈ N.toFinset := by simp [N]
  have my : maskRow v ∈ N.toFinset := by simp [N]
  have ax : maskRow 1121 ∈ N.toFinset := by
    change maskRow 1121 ∈ (seed + _).toFinset
    rw [Multiset.toFinset_add]
    exact mem_union_left _ (by decide +kernel : maskRow 1121 ∈ seed.toFinset)
  rcases cut with dis | cost
  · exact not_nonempty_empty (dis ▸ h.2.1 _ mx _ my)
  · exact (not_lt_of_ge (h.1 _ ax)) cost

theorem excluded {M : Prefix} (model : SampleModel 4 firstFour M) : chosen ∉ M.toFinset := by
  classical
  obtain ⟨F,fc,eq,rank,_⟩ := singleton_sample (d := 4) (by decide) (R := firstFour) (by decide +kernel) model
  intro inM
  have spare : chosen ∉ (fixedPrefix 4 firstFour).toFinset := by decide +kernel
  rw [eq,Multiset.toFinset_add,mem_union] at inM
  have inF : chosen ∈ F := Multiset.mem_toFinset.mp (inM.resolve_left spare)
  let G := F.erase chosen
  have gc : G.card = 10 := by rw [show G.card = F.card - 1 from card_erase_of_mem inF,fc]
  have full : M = seed + G.val := by
    have e := congrArg Finset.val (insert_erase inF)
    rw [insert_val_of_notMem (show chosen ∉ F.erase chosen by simp)] at e
    rw [eq,← e]
    simp [seed,G,add_assoc]
  have good : PrefixGood (seed + G.val) := full ▸ model.2.1
  have avail := count_clean seed G axes (by decide +kernel) good
  have budget : (∑ a ∈ axes, (8 - prefixCharge seed a)) = 5 := by decide +kernel
  rw [budget,gc] at avail
  let C := G \ axes.biUnion (costly G)
  have enough : 5 ≤ C.card := by change 5 ≤ (G \ _).card; omega
  have subset : C ⊆ others ∪ singleBin := by
    intro T ht
    obtain ⟨g,out⟩ := mem_sdiff.mp ht
    have hF := mem_of_mem_erase g
    have rnk := rank T hF
    have kt : T ∈ M.toFinset := by rw [eq,Multiset.toFinset_add]; exact mem_union_right _ (Multiset.mem_toFinset.mpr hF)
    have fresh : T ∉ seed.toFinset := by
      intro e
      rw [seed,Multiset.toFinset_add,mem_union] at e
      rcases e with e | e
      · obtain ⟨j,same⟩ := mem_fixedPrefix e
        exact rnk.2 j same
      · exact (mem_erase.mp g).1 (by simpa using e)
    have clean (a : Mask) (ha : a ∈ axes) : rowExcess a T = 0 := by
      by_contra! pos
      exact out (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨g,Nat.pos_of_ne_zero pos⟩⟩)
    have hit (a : Mask) (ha : a ∈ seed.toFinset) : (a ∩ T).Nonempty := by
      apply model.2.1.2.1 _ _ _ kt
      rw [full,Multiset.toFinset_add]
      exact mem_union_left _ ha
    have possible := cheap_catalogue T (mem_powersetCard.mpr ⟨subset_univ _,rnk.1⟩) fresh clean hit
    apply (mem_union.mp possible).resolve_left
    intro ex
    simp only [exceptional,mem_insert,mem_singleton] at ex
    rcases ex with rfl | rfl | rfl <;> exact excluded_extra model _ (by decide +kernel) kt
  have bin_bound : (C ∩ singleBin).card ≤ 1 := by
    apply card_le_one.mpr
    intro X hx Y hy
    by_contra ne
    have pairSub : ({X,Y} : Finset Mask) ⊆ G :=
      insert_subset (mem_sdiff.mp (mem_inter.mp hx).1).1 (singleton_subset_iff.mpr (mem_sdiff.mp (mem_inter.mp hy).1).1)
    exact clash X (mem_inter.mp hx).2 Y (mem_inter.mp hy).2 ne
      (resourceFit_mono (resourceFit_of_good good) (add_le_add_right (Finset.val_le_iff.mpr pairSub) _))
  have coverage : C ⊆ others ∪ (C ∩ singleBin) := by
    intro T ht
    rcases mem_union.mp (subset ht) with h | h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_inter.mpr ⟨ht,h⟩)
  have bound := (card_le_card coverage).trans (card_union_le ..)
  have c3 : others.card = 3 := by decide +kernel
  omega

#print axioms excluded
end CoverForty.TwentySample.Cube338
