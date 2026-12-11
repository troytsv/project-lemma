module
public import Mills017.Model
public import Mills017.Parts

@[expose] public section
open Finset L14
namespace Mills017

def shuffle (σ : Fin 4 → Equiv.Perm (Fin 3)) : Slot ≃ Slot where
  toFun
    | .inl i => .inl i
    | .inr (j,k) => .inr (j,σ j k)
  invFun
    | .inl i => .inl i
    | .inr (j,k) => .inr (j,(σ j).symm k)
  left_inv := by rintro (i|⟨j,k⟩) <;> simp
  right_inv := by rintro (i|⟨j,k⟩) <;> simp

theorem shuffle_group (σ : Fin 4 → Equiv.Perm (Fin 3)) (j : Fin 4) :
    (shuffle σ).finsetCongr (groupSlots j) = groupSlots j := by
  ext x; rw [Equiv.finsetCongr_apply,mem_map_equiv]
  rcases x with i | ⟨j',k⟩ <;> simp [shuffle,groupSlots]

theorem shuffle_core (σ : Fin 4 → Equiv.Perm (Fin 3)) :
    (shuffle σ).finsetCongr coreSlots = coreSlots := by
  ext x; rw [Equiv.finsetCongr_apply,mem_map_equiv]
  rcases x with i | ⟨j,k⟩ <;> simp [shuffle,coreSlots]

theorem shuffle_word (σ : Fin 4 → Equiv.Perm (Fin 3)) (w : Word) :
    (shuffle σ).finsetCongr (wordSlots w) = wordSlots (fun j => σ j (w j)) := by
  ext x; rw [Equiv.finsetCongr_apply, mem_map_equiv]
  rcases x with i | ⟨j,k⟩
  · simp [shuffle,wordSlots]
  · change Sum.inr (j,(σ j).symm k) ∈ wordSlots w ↔ _
    rw [wordSlots_mem,wordSlots_mem,Equiv.eq_symm_apply]

namespace SplitParts

variable {z : EqualityData} (P : SplitParts z)

noncomputable def label (j : Fin 4) : Fin 3 ≃ ↥(P.group j) :=
  Fintype.equivOfCardEq (by simp [P.group_card])

noncomputable def point : Slot → Fin 14
  | .inl i => P.core i
  | .inr (j,k) => (P.label j k).val

noncomputable def place : Slot ≃ Fin 14 := Equiv.ofBijective P.point (by
  constructor
  · rintro (i | ⟨j,k⟩) (i' | ⟨j',k'⟩) h
    · exact congrArg Sum.inl (P.core_injective h)
    · change P.core i = (P.label j' k').val at h
      exact False.elim (P.core_not_group i j' (h.symm ▸ (P.label j' k').property))
    · change (P.label j k).val = P.core i' at h
      exact False.elim (P.core_not_group i' j (h ▸ (P.label j k).property))
    · change (P.label j k).val = (P.label j' k').val at h
      have he : j = j' := by
        by_contra hn
        exact (disjoint_left.mp (P.group_disjoint j j' hn)) (P.label j k).property
          (h ▸ (P.label j' k').property)
      subst j'
      have := (P.label j).injective (Subtype.ext h)
      subst k'; rfl
  · intro x
    rcases P.cover x with ⟨i,hi⟩ | ⟨j,hj⟩
    · exact ⟨Sum.inl i,hi⟩
    · refine ⟨Sum.inr (j,(P.label j).symm ⟨x,hj⟩),?_⟩
      change ((P.label j) ((P.label j).symm ⟨x,hj⟩)).val = x
      simp)

theorem place_group (j : Fin 4) : P.place.finsetCongr (groupSlots j) = P.group j := by
  ext x
  constructor
  · rintro hx
    obtain ⟨_,hs,rfl⟩ := mem_map.mp hx
    obtain ⟨k,_,rfl⟩ := mem_image.mp hs
    exact (P.label j k).property
  · intro hx
    let k := (P.label j).symm ⟨x,hx⟩
    refine mem_map.mpr ⟨Sum.inr (j,k), mem_image.mpr ⟨k,mem_univ _,rfl⟩,?_⟩
    change ((P.label j) k).val = x
    simp [k]

theorem place_core : P.place.finsetCongr coreSlots = {P.core 0,P.core 1} := by
  ext x
  constructor
  · intro hx
    obtain ⟨_,hs,rfl⟩ := mem_map.mp hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hs
    change P.core i ∈ _
    fin_cases i <;> simp
  · intro hx; simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_map.mpr ⟨Sum.inl 0,mem_image.mpr ⟨0,mem_univ _,rfl⟩,rfl⟩
    · exact mem_map.mpr ⟨Sum.inl 1,mem_image.mpr ⟨1,mem_univ _,rfl⟩,rfl⟩

noncomputable def words : Finset Word := by
  classical exact univ.filter (fun w => P.place.finsetCongr (wordSlots w) ∈ z.good)

theorem words_image : P.words.image (fun w => P.place.finsetCongr (wordSlots w)) = z.good := by
  classical
  ext edge
  constructor
  · rintro he; obtain ⟨w,hw,rfl⟩ := mem_image.mp he; exact (mem_filter.mp hw).2
  · intro he
    have hit (j : Fin 4) : ∃ k : Fin 3, P.point (.inr (j,k)) ∈ edge := by
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (edge ∩ P.group j).card by rw [P.good_meets edge he j]; decide)
      obtain ⟨hxe,hxg⟩ := mem_inter.mp hx
      let k := (P.label j).symm ⟨x,hxg⟩
      refine ⟨k,?_⟩
      change ((P.label j) k).val ∈ edge
      simpa [k] using hxe
    choose w hw using hit
    have sub : P.place.finsetCongr (wordSlots w) ⊆ edge := by
      rintro x hx
      obtain ⟨_,hn,rfl⟩ := mem_map.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hn
      exact hw j
    have eq := eq_of_subset_of_card_le sub (by
      rw [Equiv.finsetCongr_apply,card_map,wordSlots_card,(z.mem_F.mp (z.mem_good.mp he).1).2])
    exact mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,eq.symm ▸ he⟩,eq⟩

include P in
theorem supportCopy (h9 : z.good.card = 9) :
    ∃ e : Equiv.Perm (Fin 14), ∀ p ∈ witness, e.finsetCongr p ∈ z.s := by
  classical
  have hi : Function.Injective (fun a => P.place.finsetCongr (wordSlots a)) :=
    P.place.finsetCongr.injective.comp wordSlots_inj
  have hcard := congrArg card P.words_image
  rw [card_image_of_injective _ hi,h9] at hcard
  have hagree (a) (ha : a ∈ P.words) (b) (hb : b ∈ P.words) (hab : a ≠ b) :
      (univ.filter (fun j => a j = b j)).card = 1 := by
    have t := z.clean_inter (mem_filter.mp ha).2 (z.fourSubset (z.mem_good.mp (mem_filter.mp hb).2).1)
      (fun h => hab (hi h.symm))
    simpa only [Equiv.finsetCongr_apply,← map_inter,card_map,wordSlots_inter] using t
  obtain ⟨σ,hσ⟩ := reconstructSplitPlane P.words hcard hagree
  let b := shuffle (fun j => (σ j).symm)
  let transport := b.trans P.place
  refine ⟨namedEquiv.symm.trans transport,?_⟩
  intro p hp
  have cancel (s : Finset Slot) :
      (namedEquiv.symm.trans transport).finsetCongr (namedEquiv.finsetCongr s) =
        P.place.finsetCongr (b.finsetCongr s) := by
    simp [transport,← Equiv.finsetCongr_trans, ← Equiv.finsetCongr_symm]
    exact namedEquiv.finsetCongr.symm_apply_apply s
  rcases named_witness p hp with ⟨j,rfl⟩ | ⟨i,rfl⟩ | ⟨w,hw,rfl⟩
  · rw [cancel]
    change P.place.finsetCongr ((groupSlots j.castSucc ∪ coreSlots).map b.toEmbedding) ∈ _
    rw [map_union]
    simp only [Equiv.finsetCongr_apply,map_union,show (groupSlots j.castSucc).map b.toEmbedding =
      groupSlots j.castSucc from shuffle_group _ _,show coreSlots.map b.toEmbedding = coreSlots from shuffle_core _,
      show (groupSlots j.castSucc).map P.place.toEmbedding = P.group j.castSucc from P.place_group _,
      show coreSlots.map P.place.toEmbedding = {P.core 0,P.core 1} from P.place_core]
    exact z.highSubset (P.high_mem j)
  · rw [cancel]
    have hg := shuffle_group (fun j => (σ j).symm) 3
    have hp3 := P.place_group 3
    change ((insert (Sum.inl i) (groupSlots 3)).map b.toEmbedding).map P.place.toEmbedding ∈ _
    simp only [map_insert,show (groupSlots 3).map b.toEmbedding = groupSlots 3 from hg,
      show (groupSlots 3).map P.place.toEmbedding = P.group 3 from hp3]
    exact z.fourSubset (z.mem_bad.mp (P.bad_mem i)).1
  · rw [cancel]
    rw [← hσ] at hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    rw [show b.finsetCongr (wordSlots (fun j => σ j (v j))) = wordSlots v by
      change (shuffle _).finsetCongr _ = _; rw [shuffle_word]; simp]
    exact z.fourSubset (z.mem_good.mp (mem_filter.mp hv).2).1

end SplitParts
end Mills017
