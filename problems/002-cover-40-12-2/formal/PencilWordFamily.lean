import PencilPhysical

namespace CoverForty.PencilRows
open Finset Incidence

def lowWords (B : Blocks) : Finset Word :=
  univ.filter fun w => ∃ x ∈ outsideLow B, row B x = wordRow w

theorem wordRow_inj : Function.Injective wordRow := by
  intro a b equal
  funext i
  have h := (word_petal a i (a i)).mpr rfl
  rw [equal,word_petal] at h
  exact h.symm

theorem word_mem {B : Blocks} {w : Word} :
    w ∈ lowWords B ↔ ∃ x ∈ outsideLow B, row B x = wordRow w := by simp [lowWords]

theorem low_words_intersect {B : Blocks} (cov : L14.CoversPairs B) :
    ∀ w ∈ lowWords B, ∀ v ∈ lowWords B, ∃ j, w j = v j := by
  intro w hw v hv
  obtain ⟨x,_,hx⟩ := word_mem.mp hw
  obtain ⟨y,_,hy⟩ := word_mem.mp hv
  apply (word_hits_iff w v).mp
  rw [← hx,← hy]
  exact card_pos.mp (positive_hits cov x y)

theorem low_words_card {B : Blocks} (cap : ∀ i, (B i).card ≤ 12) (cov : L14.CoversPairs B)
    {slots : Fin 4 × Bool ↪ Point} (r : Rays B slots) (d4 : (ElevenCore.doubledTypes B).card = 4) :
    (lowWords B).card = (outsideLow B).card := by
  classical
  obtain ⟨_,words,rows,_⟩ := physical_words cap cov (fun j => slots (j,false)) (fun j => r j false)
  have all : lowWords B = univ.image words := by
    ext w
    constructor
    · intro hw
      obtain ⟨x,hx,eq⟩ := word_mem.mp hw
      exact mem_image.mpr ⟨⟨x,hx⟩,mem_univ _,wordRow_inj ((rows ⟨x,hx⟩).symm.trans eq)⟩
    · intro hw
      obtain ⟨x,_,rfl⟩ := mem_image.mp hw
      exact word_mem.mpr ⟨x,x.property,rows x⟩
  have inj : Function.Injective words := by
    intro x y eq
    apply Subtype.ext
    exact physical_word_distinct r d4 x.property ((rows x).trans ((congrArg wordRow eq).trans (rows y).symm))
  rw [all,card_image_of_injective _ inj]
  simp [outsideLow]

theorem low_words_load_of_rays {B : Blocks} (cap : ∀ i, (B i).card ≤ 12) (cov : L14.CoversPairs B)
    (anch : Fin 4 → Point) (r : ∀ j, row B (anch j) = ray j) (k : Fin 4) (a : Fin 3) :
    ((lowWords B).filter fun w => w k = a).card ≤ 7 := by
  classical
  let U := (lowWords B).filter fun w => w k = a
  have get (w : ↥U) := word_mem.mp (mem_filter.mp w.property).1
  choose x hx eq using get
  have inj : Function.Injective x := by
    intro v w same
    apply Subtype.ext
    exact wordRow_inj ((eq v).symm.trans ((congrArg (row B) same).trans (eq w)))
  have inside : univ.image x ⊆ (low B \ B 0) ∩ B (petal k a) := by
    intro z hz
    obtain ⟨w,_,rfl⟩ := mem_image.mp hz
    have hit := (word_petal w.val k a).mpr (mem_filter.mp w.property).2
    rw [← eq w] at hit
    exact mem_inter.mpr ⟨hx w,(mem_filter.mp hit).2⟩
  have bound := (card_le_card inside).trans (symbol_load_le_seven cap cov anch r k a)
  simpa only [card_image_of_injective _ inj,card_univ,Fintype.card_coe] using bound

theorem low_words_load {B : Blocks} (cap : ∀ i, (B i).card ≤ 12) (cov : L14.CoversPairs B)
    {slots : Fin 4 × Bool ↪ Point} (r : Rays B slots) (k : Fin 4) (a : Fin 3) :
    ((lowWords B).filter fun w => w k = a).card ≤ 7 :=
  low_words_load_of_rays cap cov (fun j => slots (j,false)) (fun j => r j false) k a

/-- An exterior point can avoid either spare and still project to a whole word.
Each physical low word intersects this projection, including when the exterior
point itself has rank five or six. -/
theorem exterior_hits_low {B : Blocks} (cov : L14.CoversPairs B)
    {z : Point} {v : Word} (proj : row B z ∩ petalBlocks = wordRow v)
    {w : Word} (hw : w ∈ lowWords B) : ∃ i, w i = v i := by
  obtain ⟨x,_,rx⟩ := word_mem.mp hw
  obtain ⟨i,hi⟩ := card_pos.mp (positive_hits cov x z)
  obtain ⟨left,right⟩ := mem_inter.mp hi
  rw [rx] at left
  have all : wordRow w ⊆ petalBlocks := by
    intro k hk
    obtain ⟨j,_,rfl⟩ := mem_image.mp hk
    exact mem_image_of_mem (fun q : Fin 4 × Fin 3 => petal q.1 q.2) (mem_univ (j,w j))
  exact (word_hits_iff w v).mp ⟨i,mem_inter.mpr ⟨left,proj ▸ mem_inter.mpr ⟨right,all left⟩⟩⟩

#print axioms low_words_card
#print axioms low_words_load
end CoverForty.PencilRows
