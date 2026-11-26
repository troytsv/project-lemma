import PencilSlack
import SixPackingPhysical

namespace CoverForty.PencilRows
open Finset Incidence

abbrev Rays (B : Blocks) (slots : Fin 4 × Bool ↪ Point) :=
  ∀ j b, row B (slots (j,b)) = ray j

def copies (slots : Fin 4 × Bool ↪ Point) := SmallCore.fixedPoints slots
def centers (B : Blocks) (slots : Fin 4 × Bool ↪ Point) := B 0 \ copies slots
def exterior (B : Blocks) := univ \ B 0
def outsideLow (B : Blocks) := low B \ B 0
def petalSet (j : Fin 4) := univ.image (petal j)
def spares : Finset Block := {13,14}

theorem copies_in_center {B : Blocks} {slots : Fin 4 × Bool ↪ Point}
    (r : Rays B slots) : copies slots ⊆ B 0 := by
  intro x hx
  obtain ⟨⟨j,b⟩,_,rfl⟩ := mem_map.mp hx
  have hr : (0 : Block) ∈ row B (slots (j,b)) := r j b ▸ mem_insert_self ..
  exact (mem_filter.mp hr).2

theorem sizes {B : Blocks} (full : ∀ i, (B i).card = 12) {slots : Fin 4 × Bool ↪ Point}
    (r : Rays B slots) : (exterior B).card = 28 ∧ (centers B slots).card = 4 := by
  have k8 : (copies slots).card = 8 := SmallCore.fixedPoints_card slots
  simp only [centers,exterior,card_sdiff_of_subset (copies_in_center r),
    card_sdiff_of_subset (subset_univ _),k8,card_univ,Fintype.card_fin,full]
  decide

theorem center_petals {B : Blocks} (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B)
    {slots : Fin 4 × Bool ↪ Point} (r : Rays B slots) {x : Point} (hx : x ∈ centers B slots) :
    (row B x ∩ petalBlocks).card = 2 := by
  have eq := saturated_pencil full cov slots r x
  change petalDegree B x = 2
  have outside : x ∉ SmallCore.fixedPoints slots := (mem_sdiff.mp hx).2
  simpa only [localFloor,ite_eq_right outside,ite_eq_left (mem_sdiff.mp hx).1] using eq

theorem word_petal (w : Word) (j : Fin 4) (a : Fin 3) :
    petal j a ∈ wordRow w ↔ w j = a := by
  constructor
  · intro hi
    obtain ⟨k,_,h⟩ := mem_image.mp hi
    have both := @petal_inj (k,w k) (j,a) h
    obtain rfl : k = j := congrArg Prod.fst both
    exact congrArg Prod.snd both
  · rintro rfl
    exact mem_image_of_mem _ (mem_univ j)

theorem physical_word_distinct {B : Blocks} {slots : Fin 4 × Bool ↪ Point} (r : Rays B slots)
    (d4 : (ElevenCore.doubledTypes B).card = 4) {x y : Point}
    (lowx : x ∈ outsideLow B) (equal : row B x = row B y) : x = y := by
  by_contra ne
  let codes : Fin 4 → ℕ := ![15,113,897,7169]
  have realizes (j : Fin 4) (b : Bool) : row B (slots (j,b)) = SixPacking.core codes j :=
    (r j b).trans (concrete_rays j)
  have all := SixPacking.labels_complete codes (by decide +kernel)
    (by unfold Function.Injective; decide +kernel) slots realizes d4
  have rank4 := (mem_filter.mp (mem_sdiff.mp lowx).1).2
  obtain ⟨j,hj⟩ := all _ (ElevenCore.mem_doubledTypes.mpr ⟨rank4,x,y,ne,rfl,equal.symm⟩)
  have eq := (concrete_rays j).trans hj
  have center : (0 : Block) ∈ row B x := eq ▸ mem_insert_self ..
  exact (mem_sdiff.mp lowx).2 (mem_filter.mp center).2

/-- Every exterior word uses one coordinate per petal. Every residual center
uses a total of two. Each individual petal receives two center incidences. -/
theorem residual_petal_load {B : Blocks} (full : ∀ i, (B i).card = 12) (cov : L14.CoversPairs B)
    {slots : Fin 4 × Bool ↪ Point} (r : Rays B slots) (j : Fin 4) :
    ∑ x ∈ centers B slots, (row B x ∩ petalSet j).card = 2 := by
  classical
  let n (x : Point) := (row B x ∩ petalSet j).card
  have colCard : (petalSet j).card = 3 := (by decide +kernel : ∀ i, (petalSet i).card = 3) j
  have total : ∑ x, n x = 36 := by
    have cell (x : Point) : n x = ∑ i ∈ petalSet j, if x ∈ B i then 1 else 0 := by
      rw [← sum_filter]
      have eq : (petalSet j).filter (fun i => x ∈ B i) = row B x ∩ petalSet j := by
        ext i; simp [row,and_comm]
      simp [n,eq]
    simp_rw [cell]
    rw [sum_comm]
    simp [full,colCard]
  have subpetal : petalSet j ⊆ petalBlocks := by
    intro i hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    exact mem_image_of_mem (fun q : Fin 4 × Fin 3 => petal q.1 q.2) (mem_univ (j,a))
  have cout (x : Point) (hx : x ∈ exterior B) : n x = 1 := by
    obtain ⟨w,hw⟩ := outside_is_word full cov slots r x (mem_sdiff.mp hx).2
    have eq : row B x ∩ petalSet j = {petal j (w j)} := by
      ext i
      constructor
      · intro hit
        obtain ⟨a,_,ea⟩ := mem_image.mp (mem_inter.mp hit).2
        subst i
        have h : petal j a ∈ row B x ∩ petalBlocks := mem_inter.mpr
          ⟨(mem_inter.mp hit).1,subpetal (mem_inter.mp hit).2⟩
        rw [hw,word_petal] at h
        simp [h]
      · intro e
        obtain rfl := mem_singleton.mp e
        have h := (word_petal w j (w j)).mpr rfl
        rw [← hw] at h
        exact mem_inter.mpr ⟨(mem_inter.mp h).1,mem_image_of_mem _ (mem_univ _)⟩
    simp [n,eq]
  have ex : ∑ x ∈ exterior B, n x = 28 := by
    rw [sum_congr rfl cout]
    simp [(sizes full r).1]
  have geom : ∀ a b : Fin 4, (ray a ∩ petalSet b).card = (if a = b then 3 else 0) := by decide +kernel
  have fixed : ∑ x ∈ copies slots, n x = 6 := by
    rw [copies,SmallCore.fixedPoints,sum_map]
    have hn (q : Fin 4 × Bool) : n (slots q) = (if q.1 = j then 3 else 0) := by
      rcases q with ⟨a,b⟩
      simp only [n,r,geom]
    rw [sum_congr rfl (fun q _ => hn q)]
    exact (by decide +kernel : ∀ k : Fin 4, (∑ q : Fin 4 × Bool, if q.1 = k then 3 else 0) = 6) j
  have left := sum_sdiff (f := n) (copies_in_center r)
  have right := sum_sdiff (f := n) (subset_univ (B 0))
  change (∑ x ∈ centers B slots, n x) + _ = _ at left
  change (∑ x ∈ exterior B, n x) + _ = _ at right
  change (∑ x ∈ centers B slots, n x) = 2
  omega

#print axioms residual_petal_load
end CoverForty.PencilRows
