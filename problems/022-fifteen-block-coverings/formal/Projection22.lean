import Sharp15
import Converse22

open Finset
namespace Stars15.Grid
open Inverse

/-- A numbering of the four classes of labels and the three labels in each.
Each four-set carries one such label from each class. -/
structure Chart (z : Model) where
  cls : Fin 4 ≃ ↥(rows z)
  name : ∀ i, Fin 3 ≃ ↥(cls i).val
  idx : Fin 4 → ↥z.F → Fin 3
  hit : ∀ i p, (name i (idx i p)).val ∈ p.val

variable {z : Model}
noncomputable section

def chart (h : Frame z) : Chart z := by
  let R : Fin 4 ≃ ↥(rows z) := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe,h.four_rows])).symm
  let L (i : Fin 4) : Fin 3 ≃ ↥(R i).val := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_coe,h.row_size _ (R i).property])).symm
  have hits (i : Fin 4) (p : ↥z.F) : ∃ j, (L i j).val ∈ p.val := by
    obtain ⟨q,hq,eq⟩ := mem_image.mp (R i).property
    obtain ⟨x,hx⟩ := z.hi _ (mem_filter.mp p.property).1 q (mem_filter.mp hq).1
    obtain ⟨xp,xq⟩ := mem_inter.mp hx
    have xr : x ∈ (R i).val := by
      rw [← eq]
      exact mem_inter.mpr ⟨xq,inside p.property xp⟩
    obtain ⟨j,hj⟩ := (L i).surjective ⟨x,xr⟩
    exact ⟨j,by rw [hj]; exact xp⟩
  choose f hf using hits
  exact ⟨R,L,f,hf⟩

namespace Chart
variable (c : Chart z)

def site (i : Fin 4) (j : Fin 3) : Site := (c.name i j).val

theorem isOld (i j) : c.site i j ∈ old z := by
  have r : c.site i j ∈ (c.cls i).val := (c.name i j).property
  obtain ⟨q,_,eq⟩ := mem_image.mp (c.cls i).property
  rw [← eq] at r
  exact (mem_inter.mp r).2

theorem separate (h : Frame z) {i k : Fin 4} (ne : i ≠ k) (j l) :
    c.site i j ≠ c.site k l := by
  have d := h.row_partition.2 _ (c.cls i).property _ (c.cls k).property
    (fun eq => ne (c.cls.injective (Subtype.ext eq)))
  intro eq
  have mem : c.site i j ∈ (c.cls i).val := (c.name i j).property
  rw [eq] at mem
  exact disjoint_left.mp d mem (c.name k l).property

/-- Two different classes determine a point. All nine pairs occur. -/
theorem projection (h : Frame z) {i k : Fin 4} (ne : i ≠ k) :
    Function.Bijective (fun p => (c.idx i p,c.idx k p)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by rw [Fintype.card_coe,h.nine,Fintype.card_prod]; decide⟩
  intro p q eq
  obtain ⟨e,f⟩ := Prod.mk.inj eq
  by_contra diff
  have one := h.linear _ p.property _ (mem_filter.mp q.property).1
    (fun a => diff (Subtype.ext a))
  apply c.separate h ne (c.idx i p) (c.idx k p)
  apply card_le_one.mp one.le
  · exact mem_inter.mpr ⟨c.hit i p, by rw [e]; exact c.hit i q⟩
  · exact mem_inter.mpr ⟨c.hit k p, by rw [f]; exact c.hit k q⟩

def atXY (h : Frame z) : Point ≃ ↥z.F :=
  (Equiv.ofBijective _ (c.projection h (by decide : (0 : Fin 4) ≠ 1))).symm

theorem xy (h : Frame z) (x y) :
    c.idx 0 (c.atXY h (x,y)) = x ∧ c.idx 1 (c.atXY h (x,y)) = y :=
  Prod.mk.inj ((c.atXY h).symm_apply_apply (x,y))

end Chart
end
end Stars15.Grid
