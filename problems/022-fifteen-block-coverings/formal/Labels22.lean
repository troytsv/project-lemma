import Coordinates22

open Finset
namespace Stars15.Grid
open Inverse

abbrev Key := Cell ⊕ Fin 3
def label : Key → Site := Sum.elim (fun p => line p.1 p.2) extra

theorem onto : Function.Bijective label := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · have inj : ∀ i j, label i = label j → i = j := by decide +kernel
    exact fun _ _ => inj _ _
  · norm_num [Key,Cell,Site]

variable {z : Model} {c : Chart z}

/-- One permutation on the whole ground set, including the three labels
that do not occur on a four-set. -/
structure Naming (c : Chart z) where
  σ : Equiv.Perm Site
  lines : ∀ i j, σ (line i j) = c.site i j
  others : ∀ j, σ (extra j) ∈ newSites z

noncomputable def naming (c : Chart z) (h : Frame z) : Naming c := by
  let e : Fin 3 ≃ ↥(newSites z) := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe,h.outside_size])).symm
  let f : Key → Site := Sum.elim (fun p => c.site p.1 p.2) (fun j => (e j).val)
  have inj : Function.Injective f := by
    rintro (⟨i,j⟩ | u) (⟨k,l⟩ | v) eq
    · change c.site i j = c.site k l at eq
      by_cases ik : i = k
      · subst k
        have jl := (c.name i).injective (Subtype.ext eq : c.name i j = c.name i l)
        rw [jl]
      exact (c.separate h ik j l eq).elim
    · exact ((mem_sdiff.mp (e v).property).2
        (show f (.inr v) ∈ old z from eq ▸ (show f (.inl (i,j)) ∈ old z from c.isOld i j))).elim
    · exact ((mem_sdiff.mp (e u).property).2
        (show f (.inr u) ∈ old z from eq.symm ▸ (show f (.inl (k,l)) ∈ old z from c.isOld k l))).elim
    · have uv := e.injective (Subtype.ext eq : e u = e v)
      rw [uv]
  let b := Equiv.ofBijective label onto
  let t := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inj,Fintype.card_congr b⟩)
  let σ := b.symm.trans t
  have map (a) : σ (label a) = f a := congrArg t (b.symm_apply_apply a)
  refine ⟨σ,fun i j => map (.inl (i,j)),fun j => ?_⟩
  rw [show σ (extra j) = (e j).val from map (.inr j)]
  exact (e j).property

namespace Naming
variable (n : Naming c)
include n

theorem points {h : Frame z} (a : c.Axes h) (p : Point) :
    (point p).image n.σ = (c.atXY h p).val := by
  rcases p with ⟨x,y⟩
  apply eq_of_subset_of_card_le
  · rw [point,image_insert,image_insert,image_insert,image_singleton,
        n.lines,n.lines,n.lines,n.lines]
    have hit (i : Fin 4) (j : Fin 3) (eq : c.coord h i x y = j) :
        c.site i j ∈ (c.atXY h (x,y)).val := by
      rw [← eq]
      exact c.hit _ _
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hit 0 x (c.xy h x y).1,hit 1 y (c.xy h x y).2,
      hit 2 _ (a.plus x y),hit 3 _ (a.minus x y)⟩
  · rw [card_image_of_injective _ n.σ.injective,point_size,
      (mem_filter.mp (c.atXY h (x,y)).property).2]

theorem row (r : Fin 4) :
    (univ : Finset (Fin 3)).image (fun j => n.σ (line r j)) = (c.cls r).val := by
  ext x
  constructor
  · rintro hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    rw [n.lines]
    exact (c.name r j).property
  · intro hx
    obtain ⟨j,hj⟩ := (c.name r).surjective ⟨x,hx⟩
    exact mem_image.mpr ⟨j,mem_univ _,(n.lines r j).trans (congrArg Subtype.val hj)⟩

theorem omits (h : Frame z) :
    univ.image (fun j => n.σ (extra j)) = newSites z := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact n.others j
  · have inj : Function.Injective (fun j => n.σ (extra j)) :=
      fun i j e => Sum.inr.inj (onto.1 (a₁ := .inr i) (a₂ := .inr j) (n.σ.injective e))
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,h.outside_size]

end Naming
end Stars15.Grid
