import PencilEightCenters

namespace CoverForty.PencilRows
open Finset Incidence

abbrev zeroWord : Word := fun _ => 0

def TransverseOnly (B : Blocks) : Prop :=
  wordRow zeroWord ∈ ElevenCore.doubledTypes B ∧ ∀ T ∈ ElevenCore.doubledTypes B,
    T = wordRow zeroWord ∨ ∃ j, T = ray j

private theorem zero_out {B : Blocks} {x : Point} (hx : row B x = wordRow zeroWord) :
    x ∈ outsideLow B := by
  apply mem_sdiff.mpr
  refine ⟨mem_filter.mpr ⟨mem_univ _,(congrArg Finset.card hx).trans (word_size zeroWord)⟩,?_⟩
  intro inside
  have h : (0 : Block) ∈ row B x := mem_filter.mpr ⟨mem_univ _,inside⟩
  rw [hx] at h
  exact (by decide +kernel : (0 : Block) ∉ wordRow zeroWord) h

theorem transverse_spare_unique {B : Blocks} (tr : TransverseOnly B)
    (allLow : ∀ x ∈ B 0, rank B x = 4) :
    Set.InjOn (row B) {x | x ∈ B 0 ∧ (x ∈ B 13 ∨ x ∈ B 14)} := by
  intro x hx y hy equal
  by_contra ne
  have doubled := ElevenCore.mem_doubledTypes.mpr ⟨allLow x hx.1,x,y,ne,rfl,equal.symm⟩
  rcases tr.2 _ doubled with z | ⟨j,r⟩
  · exact (mem_sdiff.mp (zero_out z)).2 hx.1
  · have out : ∀ k, (13 : Block) ∉ ray k ∧ (14 : Block) ∉ ray k := by decide +kernel
    rcases hx.2 with h | h
    · exact (out j).1 (r ▸ (mem_filter.mpr ⟨mem_univ _,h⟩ : (13 : Block) ∈ row B x))
    · exact (out j).2 (r ▸ (mem_filter.mpr ⟨mem_univ _,h⟩ : (14 : Block) ∈ row B x))

theorem transverse_sizes {B : Blocks} (cap : ∀ i, (B i).card ≤ 12) (cov : L14.CoversPairs B)
    (anch : Fin 4 → Point) (ar : ∀ j, row B (anch j) = ray j) (tr : TransverseOnly B) :
    zeroWord ∈ lowWords B ∧ (outsideLow B).card = (lowWords B).card + 1 := by
  classical
  obtain ⟨four,u,v,uv,ru,rv⟩ := ElevenCore.mem_doubledTypes.mp tr.1
  have hu := zero_out ru
  have hv := zero_out rv
  obtain ⟨_,word,hw,_⟩ := physical_words cap cov anch ar
  let X := outsideLow B
  let R := X.image (row B)
  have toWords : R = (lowWords B).image wordRow := by
    ext T
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨word ⟨x,hx⟩,word_mem.mpr ⟨x,hx,hw ⟨x,hx⟩⟩,(hw ⟨x,hx⟩).symm⟩
    · intro h
      obtain ⟨w,hm,rfl⟩ := mem_image.mp h
      obtain ⟨x,hx,eq⟩ := word_mem.mp hm
      exact mem_image.mpr ⟨x,hx,eq⟩
  have zeroMem : wordRow zeroWord ∈ R := mem_image.mpr ⟨u,hu,ru⟩
  let fiber (T : Finset Block) := X.filter fun x => row B x = T
  have two : (fiber (wordRow zeroWord)).card = 2 := by
    have bound := multiplicity_le_two cap cov u ((congrArg Finset.card ru).trans four)
    rw [ru] at bound
    have top := (card_le_card (filter_subset_filter (fun x => row B x = wordRow zeroWord)
      (subset_univ X))).trans bound
    have sub : ({u,v} : Finset Point) ⊆ fiber (wordRow zeroWord) := by
      apply insert_subset (mem_filter.mpr ⟨hu,ru⟩)
      exact singleton_subset_iff.mpr (mem_filter.mpr ⟨hv,rv⟩)
    have bot := card_le_card sub
    rw [card_pair uv] at bot
    exact Nat.le_antisymm top bot
  have one (T : Finset Block) (ht : T ∈ R.erase (wordRow zeroWord)) : (fiber T).card = 1 := by
    obtain ⟨x,hx,rx⟩ := mem_image.mp (mem_erase.mp ht).2
    have pos := card_pos.mpr (show (fiber T).Nonempty from ⟨x,mem_filter.mpr ⟨hx,rx⟩⟩)
    suffices (fiber T).card ≤ 1 by omega
    apply card_le_one.mpr
    intro y hy z hz
    by_contra ne
    have lowX : rank B x = 4 := (mem_filter.mp (mem_sdiff.mp hx).1).2
    have doubled := ElevenCore.mem_doubledTypes.mpr
      ⟨(show T.card = 4 from rx ▸ lowX),y,z,ne,(mem_filter.mp hy).2,(mem_filter.mp hz).2⟩
    rcases tr.2 _ doubled with eq | ⟨j,eq⟩
    · exact (mem_erase.mp ht).1 eq
    · have m : (0 : Block) ∈ row B x := (rx.trans eq) ▸ mem_insert_self ..
      exact (mem_sdiff.mp hx).2 (mem_filter.mp m).2
  have ct := sum_card_fiberwise_eq_card_filter X R (row B)
  have cut : X.filter (fun x => row B x ∈ R) = X :=
    filter_true_of_mem fun x hx => mem_image_of_mem _ hx
  rw [cut] at ct
  change ∑ T ∈ R, (fiber T).card = X.card at ct
  rw [← sum_erase_add _ _ zeroMem,two,sum_congr rfl one] at ct
  simp only [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at ct
  have remove := card_erase_add_one zeroMem
  have count : R.card = (lowWords B).card := by rw [toWords,card_image_of_injective _ wordRow_inj]
  exact ⟨word_mem.mpr ⟨u,hu,ru⟩,show X.card = _ by omega⟩

#print axioms transverse_sizes

/-- The other physical copy spends three of the five repeat units of the
transverse low point. Each other word with two zero symbols spends one more. -/
theorem transverse_agreement_budget {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) (tr : TransverseOnly B) :
    ((lowWords B).filter (fun w => (univ.filter fun j => (0 : Fin 3) = w j).card = 2)).card ≤ 2 := by
  classical
  let S := (lowWords B).filter (fun w => (univ.filter fun j => (0 : Fin 3) = w j).card = 2)
  obtain ⟨four,u,v,uv,ru,rv⟩ := ElevenCore.mem_doubledTypes.mp tr.1
  have h (s : ↥S) := word_mem.mp (mem_filter.mp s.property).1
  choose p hp rp using h
  have inj : Function.Injective p := by
    intro s t eq
    exact Subtype.ext (wordRow_inj ((rp s).symm.trans ((congrArg (row B) eq).trans (rp t))))
  let P := univ.image p
  have cost (z : Point) (hz : z ∈ P) : excess B u z = 1 := by
    obtain ⟨s,_,rfl⟩ := mem_image.mp hz
    have e := (by decide +kernel : ∀ w : Word,
      (wordRow zeroWord ∩ wordRow w).card = (univ.filter fun j => (0 : Fin 3) = w j).card) s.val
    change (row B u ∩ row B (p s)).card - 1 = 1
    rw [ru,rp,e,(mem_filter.mp s.property).2]
  have self : excess B u u = 3 := by simp [excess,hits,ru,four]
  have twin : excess B u v = 3 := by simp [excess,hits,ru,rv,four]
  have noU : u ∉ P := fun hm => by have := cost u hm; omega
  have noV : v ∉ P := fun hm => by have := cost v hm; omega
  have sub : insert v P ⊆ univ.erase u := by
    intro z hz
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rcases mem_insert.mp hz with rfl | hz
    · exact uv.symm
    · exact fun e => noU (e ▸ hz)
  have limit := sum_le_sum_of_subset (f := excess B u) sub
  have budget := row_budget cap cov u
  rw [show rank B u = 4 from (congrArg Finset.card ru).trans four] at budget
  rw [sum_insert noV,twin,sum_congr rfl cost] at limit
  have size : P.card = S.card := by simp [P,card_image_of_injective _ inj]
  simp only [sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at limit
  change S.card ≤ 2
  omega

#print axioms transverse_agreement_budget
end CoverForty.PencilRows
