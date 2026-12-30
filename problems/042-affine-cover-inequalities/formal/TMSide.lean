import TMRestrict

namespace CriticalJoin.Terminal
open Finset RealPrice Restrict Greedy
set_option autoImplicit false
universe u v
variable {α : Type u} {ι : Type v} [DecidableEq α]
variable {I : Finset ι} {F : ι → Finset α} {W U V : Finset α} {x : ι → ℝ}

/-- Separation partitions the active IDs. Both sides pay at the original sizes on W. -/
theorem split_Q (cv : Covered I F U) (side : Side I F U V) :
    Q I F W x U = Q I F W x V + Q I F W x (U \ V) := by
  have sep : Disjoint (active I F V) (active I F (U \ V)) := side.2.2
  have ids := active_disjUnion (I := I) (F := F) (C := V) (D := U \ V) sep
  rw [union_sdiff_of_subset side.1] at ids
  have sizes : U.card = V.card + (U \ V).card := by
    rw [card_sdiff_of_subset side.1, Nat.add_sub_of_le (card_le_card side.1)]
  have fees : cost (active I F U) (orig F W) x =
      cost (active I F V) (orig F W) x + cost (active I F (U \ V)) (orig F W) x := by
    unfold RealPrice.cost
    rw [ids, Finset.sum_disjUnion]
  delta Q
  rw [sizes, rank_side cv side, fees]
  rw [Nat.cast_add, Nat.cast_add]
  have regroup (a b c d e f : ℝ) :
      19 * (a + b) / 4 + (c + d) - 21 * (e + f) =
        (19 * a / 4 + c - 21 * e) + (19 * b / 4 + d - 21 * f) := by
    ring
  exact regroup _ _ _ _ _ _

theorem Minimal.unsplit_of_min (h : Minimal I F W x U) : Unsplit I F U := by
  intro V side
  by_contra ne
  have left := h.smaller V (Finset.ssubset_iff_subset_ne.mpr ⟨side.1, ne⟩)
  have right : U \ V ⊂ U := by
    obtain ⟨a, ha⟩ := side.2.1
    exact ⟨sdiff_subset, fun sub => (mem_sdiff.mp (sub (side.1 ha))).2 ha⟩
  have neg := h.neg
  rw [split_Q (covered_of_trace h.traces) side] at neg
  exact (not_lt_of_ge (add_nonneg left (h.smaller _ right))) neg

end CriticalJoin.Terminal
