module

public import Lemma040.SLData

@[expose] public section

namespace Capacity16.Pencil7
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 3000

private theorem opposite_owner :
    ∀ j ∈ range 3, ∀ i ∈ range 4, ∀ l ∈ range 4,
      (test i (2*j) ∩ test l (2*j+1)).Nonempty → i = l := by
  decide +kernel

private theorem test_cover : tests ⊆ pair 0 ∪ pair 1 ∪ pair 2 := by
  decide +kernel

variable {k v : Nat} {A : Family} {w : Mask → Nat}

/-- A test on each side pins both owners and then every other owner.
    A missing side makes the other side optional, even if both are missing. -/
private theorem choose_pair (h : Weighted k v A w) (j : Nat) (hj : j ∈ range 3) :
    ∃ t < 6, need j t ⊆ A ∧ ∀ S ∈ A, S ∈ pair j → S ∈ permit j t := by
  by_cases left : ∃ X ∈ A, X ∈ onEdge (2*j)
  · by_cases right : ∃ Y ∈ A, Y ∈ onEdge (2*j+1)
    · obtain ⟨X, hX, hx⟩ := left
      obtain ⟨Y, hY, hy⟩ := right
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨l, hl, rfl⟩ := mem_image.mp hy
      have same := opposite_owner j hj i hi l hl (h.meet _ hX _ hY)
      subst l
      have small := mem_range.mp hi
      refine ⟨i, Nat.lt_trans small (by decide), ?_, ?_⟩
      · rw [need, ite_eq_left small]
        intro S hs
        rcases mem_insert.mp hs with e | e
        · rw [e]
          exact hX
        · rw [mem_singleton.mp e]
          exact hY
      · intro S hS hp
        rw [permit, ite_eq_left small, need, ite_eq_left small]
        rcases mem_union.mp hp with u | u
        · obtain ⟨m, hm, rfl⟩ := mem_image.mp u
          have eq := opposite_owner j hj m hm i hi (h.meet _ hS _ hY)
          subst m
          exact mem_insert_self _ _
        · obtain ⟨m, hm, rfl⟩ := mem_image.mp u
          have eq := opposite_owner j hj i hi m hm (h.meet _ hX _ hS)
          subst m
          exact mem_insert.mpr (.inr (mem_singleton.mpr rfl))
    · refine ⟨4, by decide, empty_subset _, ?_⟩
      intro S hS hp
      exact (mem_union.mp hp).resolve_right (fun u => right ⟨S, hS, u⟩)
  · refine ⟨5, by decide, empty_subset _, ?_⟩
    intro S hS hp
    exact (mem_union.mp hp).resolve_left (fun u => left ⟨S, hS, u⟩)

theorem choose (h : Weighted k v A w) :
    ∃ a < 6, ∃ b < 6, ∃ c < 6,
      lower (a,b,c) ⊆ A ∧ ∀ S ∈ A, S ∈ tests → S ∈ upper (a,b,c) := by
  obtain ⟨a, ha, la, ua⟩ := choose_pair h 0 (by decide)
  obtain ⟨b, hb, lb, ub⟩ := choose_pair h 1 (by decide)
  obtain ⟨c, hc, lc, uc⟩ := choose_pair h 2 (by decide)
  refine ⟨a, ha, b, hb, c, hc, union_subset (union_subset la lb) lc, ?_⟩
  intro S hS ht
  rcases mem_union.mp (test_cover ht) with hab | h2
  · rcases mem_union.mp hab with h0 | h1
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl (ua S hS h0))))
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr (ub S hS h1))))
  · exact mem_union.mpr (.inr (uc S hS h2))

end Capacity16.Pencil7
