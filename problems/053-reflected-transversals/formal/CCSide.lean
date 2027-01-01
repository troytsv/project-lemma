import CCActive
import CCAdd

namespace CriticalJoin.Restrict
open Finset
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
variable {I : Finset ι} {F : ι → Finset α} {W C : Finset α} {x : α}

theorem rank_side (cv : Covered I F W) (s : Side I F W C) :
    rank I F W = rank I F C + rank I F (W \ C) := by
  have eq : C ∪ (W \ C) = W := union_sdiff_of_subset s.1
  have cu : Covered I F (C ∪ (W \ C)) := eq.symm ▸ cv
  simpa only [eq] using rank_union cu s.2.2

/-- A single deletion on the side leaves the complement's exact bill intact. -/
theorem rank_erase_side (cv : Covered I F W) (s : Side I F W C) (hx : x ∈ C) :
    rank I F (W.erase x) = rank I F (C.erase x) + rank I F (W \ C) := by
  have eq : C.erase x ∪ (W \ C) = W.erase x := by
    ext a
    constructor
    · intro ha
      rcases mem_union.mp ha with hc | hd
      · exact mem_erase.mpr ⟨(mem_erase.mp hc).1,s.1 (mem_erase.mp hc).2⟩
      · exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp hd).2 (h.symm ▸ hx),(mem_sdiff.mp hd).1⟩
    · intro ha
      obtain ⟨ne,hw⟩ := mem_erase.mp ha
      by_cases h : a ∈ C
      · exact mem_union.mpr (Or.inl (mem_erase.mpr ⟨ne,h⟩))
      · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨hw,h⟩))
  have sub : C.erase x ∪ (W \ C) ⊆ W :=
    union_subset (Subset.trans (erase_subset _ _) s.1) sdiff_subset
  have sep : Separated I F (C.erase x) (W \ C) :=
    s.2.2.mono (erase_subset _ _) (Subset.refl _)
  exact eq ▸ rank_union (cv.mono sub) sep

theorem drop_side_iff (cv : Covered I F W) (s : Side I F W C) (hx : x ∈ C) :
    rank I F (W.erase x) + 1 = rank I F W ↔ rank I F (C.erase x) + 1 = rank I F C := by
  rw [rank_erase_side cv s hx, rank_side cv s]
  omega

theorem critical_side (cv : Covered I F W) (crit : Critical I F W) (s : Side I F W C) :
    Critical I F C :=
  fun x hx => (drop_side_iff cv s hx).mp (crit x (s.1 hx))

theorem lift_drop (cv : Covered I F W) (s : Side I F W C)
    (crit : Critical I F C) (hx : x ∈ C) :
    rank I F (W.erase x) + 1 = rank I F W :=
  (drop_side_iff cv s hx).mpr (crit x hx)

end CriticalJoin.Restrict
