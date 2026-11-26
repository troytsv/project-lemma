import SmallCorePrefix

/-! Select a physical twenty-point low sample containing every doubled copy. -/
namespace CoverForty.SmallCore

open Finset Incidence

def fixedPoints {d : ℕ} (slots : Fin d × Bool ↪ Point) : Finset Point :=
  univ.map slots

theorem fixedPoints_card {d : ℕ} (slots : Fin d × Bool ↪ Point) :
    (fixedPoints slots).card = 2 * d := by simp [fixedPoints,Nat.mul_comm]

theorem fixedPoints_low {B : Blocks} {d : ℕ} {slots : Fin d × Bool ↪ Point}
    {core : Fin d → Mask} (four : ∀ j, (core j).card = 4)
    (realizes : ∀ j c, row B (slots (j,c)) = core j) : fixedPoints slots ⊆ low B := by
  intro x hx
  obtain ⟨⟨j,c⟩,_,rfl⟩ := mem_map.mp hx
  exact mem_filter.mpr ⟨mem_univ _,by simp [rank,realizes,four]⟩

private theorem outside_slots_singleton {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {d : ℕ} {slots : Fin d × Bool ↪ Point} {core : Fin d → Mask}
    (realizes : ∀ j c, row B (slots (j,c)) = core j)
    (all : ∀ T ∈ ElevenCore.doubledTypes B, ∃ j, core j = T)
    {x : Point} (lowx : x ∈ low B) (outside : x ∉ fixedPoints slots) :
    ∀ y, row B y = row B x → y = x := by
  intro y hy
  by_contra ne
  have rk := (mem_filter.mp lowx).2
  have doubled : row B x ∈ ElevenCore.doubledTypes B :=
    ElevenCore.mem_doubledTypes.mpr ⟨rk,y,x,ne,hy,rfl⟩
  obtain ⟨j,hj⟩ := all _ doubled
  let p := slots (j,false)
  let q := slots (j,true)
  have inside (c : Bool) : slots (j,c) ∈ fixedPoints slots := mem_map.mpr ⟨_,mem_univ _,rfl⟩
  have xp : x ≠ p := fun eq => outside (eq.symm ▸ inside false)
  have xq : x ≠ q := fun eq => outside (eq.symm ▸ inside true)
  have pq : p ≠ q := by
    intro eq
    have contradiction := congrArg Prod.snd (slots.injective eq)
    cases contradiction
  let F := (univ : Finset Point).filter fun z => row B z = row B x
  have sub : ({x,p,q} : Finset Point) ⊆ F := by
    have same (c : Bool) : slots (j,c) ∈ F := mem_filter.mpr ⟨mem_univ _,(realizes j c).trans hj⟩
    exact insert_subset (by simp [F]) (insert_subset (same false) (singleton_subset_iff.mpr (same true)))
  have three : ({x,p,q} : Finset Point).card = 3 := by simp [xp,xq,pq]
  have lower := card_le_card sub
  have upper := multiplicity_le_two cap cov x rk
  change F.card ≤ 2 at upper
  omega

structure SingletonSelection (B : Blocks) (P : Finset Point) (target : ℕ) where
  K : Finset Point
  card : K.card = target
  only_low : K ⊆ low B
  separate : Disjoint P K
  singleton : ∀ x ∈ K, ∀ y, row B y = row B x → y = x

theorem select_singletons_of_population {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {d target : ℕ} (slots : Fin d × Bool ↪ Point)
    (core : Fin d → Mask) (realizes : ∀ j c, row B (slots (j,c)) = core j)
    (all : ∀ T ∈ ElevenCore.doubledTypes B, ∃ j, core j = T)
    (enoughLow : target + 2*d ≤ (low B).card) :
    Nonempty (SingletonSelection B (fixedPoints slots) target) := by
  let S := low B \ fixedPoints slots
  have split := card_sdiff_add_card_inter (low B) (fixedPoints slots)
  have bound := card_le_card (inter_subset_right (s₁ := low B) (s₂ := fixedPoints slots))
  rw [fixedPoints_card] at bound
  have enough : target ≤ S.card := by
    change target ≤ (low B \ fixedPoints slots).card
    omega
  obtain ⟨K,hK,hsize⟩ := exists_subset_card_eq enough
  refine ⟨⟨K,hsize,hK.trans sdiff_subset,?_,?_⟩⟩
  · exact disjoint_sdiff.mono_right hK
  · intro x hx
    have m := mem_sdiff.mp (hK hx)
    exact outside_slots_singleton cap cov realizes all m.1 m.2

theorem select_remaining_singletons {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {d : ℕ} (small : d ≤ 10) (slots : Fin d × Bool ↪ Point)
    (core : Fin d → Mask) (realizes : ∀ j c, row B (slots (j,c)) = core j)
    (all : ∀ T ∈ ElevenCore.doubledTypes B, ∃ j, core j = T) :
    Nonempty (SingletonSelection B (fixedPoints slots) (20 - 2*d)) := by
  have lower := (population cap cov).1
  exact select_singletons_of_population cap cov slots core realizes all (by omega)

theorem select_admissible_masks {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) {d : ℕ} (small : d ≤ 10) (slots : Fin d × Bool ↪ Point)
    (core : Fin d → Mask) (four : ∀ j, (core j).card = 4)
    (realizes : ∀ j c, row B (slots (j,c)) = core j)
    (all : ∀ T ∈ ElevenCore.doubledTypes B, ∃ j, core j = T) :
    ∃ F : Finset Mask, F.card = 20 - 2*d ∧
      Admissible (prefixRows B (fixedPoints slots)) F := by
  obtain ⟨selected⟩ := select_remaining_singletons cap cov small slots core realizes all
  obtain ⟨ok,card⟩ := physical_admissible cap cov (fixedPoints_low four realizes)
    selected.only_low selected.separate selected.singleton
  exact ⟨selected.K.image (row B),card.trans selected.card,ok⟩

#print axioms select_remaining_singletons
#print axioms select_admissible_masks

end CoverForty.SmallCore
