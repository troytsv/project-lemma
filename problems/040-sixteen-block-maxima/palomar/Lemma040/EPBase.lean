module

public import Lemma040.EPElim
public import Lemma040.SLChoose

@[expose] public section

namespace Capacity16.Pencil8
open Finset
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2200

variable {k v : Nat} {A : Family} {w : Mask → Nat} {S : Mask}

def outs : Mask := {12,13,14,15}
def core (S : Mask) := S ∩ range 12
def tail (S : Mask) := S ∩ outs

theorem split_mask (hs : S ⊆ range 16) : S = core S ∪ tail S := by
  apply Subset.antisymm
  · intro i hi
    have z : i ∈ range 12 ∪ outs := (show range 16 ⊆ range 12 ∪ outs by decide) (hs hi)
    apply mem_union.mpr
    rcases mem_union.mp z with h | h
    · exact Or.inl (mem_inter.mpr ⟨hi,h⟩)
    · exact Or.inr (mem_inter.mpr ⟨hi,h⟩)
  · exact union_subset inter_subset_left inter_subset_left

theorem split_card (hs : S ⊆ range 16) : S.card = (core S).card + (tail S).card := by
  have d : Disjoint (core S) (tail S) := by
    apply disjoint_left.mpr
    intro i hi he
    have a : i ∈ range 12 := (mem_inter.mp hi).2
    have b : i ∈ outs := (mem_inter.mp he).2
    exact disjoint_left.mp (show Disjoint (range 12) outs by decide) a b
  exact (congrArg card (split_mask hs)).trans (card_union_of_disjoint d)

theorem core_le : core S ⊆ S := inter_subset_left

theorem shape_four (g : Geometry) (h : Weighted k v A w) (sub : eight ⊆ Weighted.fours A)
    (free : ∀ F ∈ Weighted.fours A, Free F) {F : Mask} (f : F ∈ Weighted.fours A) :
    core F = F ∧ Shape F := by
  have sf : F ∈ A ∧ F.card = 4 := mem_filter.mp f
  have sh : Shape (core F) := projection g h (Subset.trans sub (filter_subset _ _)) sf.1
  have large := sh.lower
  have strict : (core F).card ≠ 3 := by
    intro e
    obtain ⟨i,hi,he⟩ := sh.triple e
    exact free F f i hi (he ▸ (core_le (S := F)))
  have eq : core F = F := eq_of_subset_of_card_le core_le (by omega)
  exact ⟨eq,eq ▸ sh⟩

theorem mask_size (h : Weighted k v A w) (hk : 0 < k) (hv : 41*k ≤ 12*v)
    (s : S ∈ A) : 4 ≤ S.card := by
  by_contra small
  have cut := (h.volume s).trans (Nat.mul_le_mul_right k (show S.card ≤ 3 by omega))
  omega

theorem edge_in : ∀ e ∈ range 6, Pencil7.edge e ⊆ outs := by decide +kernel

theorem edge_card : ∀ e ∈ range 6, (Pencil7.edge e).card = 2 := by decide +kernel

theorem edge_exists {X : Mask} (sub : X ⊆ outs) (size : X.card = 2) :
    ∃ e ∈ range 6, X = Pencil7.edge e := by
  obtain ⟨a,b,neq,rfl⟩ := card_eq_two.mp size
  have ha := sub (mem_insert_self a {b})
  have hb := sub (mem_insert.mpr (Or.inr (mem_singleton_self b)))
  exact (show ∀ i ∈ outs, ∀ j ∈ outs, i ≠ j → ∃ e ∈ range 6, ({i,j} : Mask) = Pencil7.edge e
    by decide +kernel) a ha b hb neq

theorem triple_test (hs : S ⊆ range 16) (sh : Shape (core S)) (u : (core S).card = 3)
    (t : (tail S).card = 2) : S ∈ Pencil7.tests := by
  obtain ⟨i,hi,he⟩ := sh.triple u
  obtain ⟨e,hf,eq⟩ := edge_exists (show tail S ⊆ outs from inter_subset_right) t
  refine mem_biUnion.mpr ⟨e,hf,mem_image.mpr ⟨i,hi,?_⟩⟩
  change lines i ∪ Pencil7.edge e = S
  rw [← he,← eq]
  exact (split_mask hs).symm

theorem exterior_three {e : Nat} (he : e ∈ range 6) (t : 3 ≤ (tail S).card) :
    (S ∩ Pencil7.edge e).Nonempty := by
  have lim : ((tail S) ∪ Pencil7.edge e).card ≤ 4 :=
    (card_le_card (union_subset inter_subset_right (edge_in e he))).trans
      (show outs.card ≤ 4 by decide)
  have cnt := card_union_add_card_inter (tail S) (Pencil7.edge e)
  have size := edge_card e he
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (tail S ∩ Pencil7.edge e).card by omega)
  exact ⟨x,mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1,(mem_inter.mp hx).2⟩⟩

end Capacity16.Pencil8
