module

public import Lemma040.C16Board

@[expose] public section

namespace Capacity16
set_option autoImplicit false

/-- Keep the block IDs and give each point i the two IDs i and i + 41. -/
def duplicate (B : Board 41) : Board 82 := fun j =>
  (B j).image (fun i => (⟨i.val, by omega⟩ : Fin 82)) ∪
  (B j).image (fun i => (⟨i.val + 41, by omega⟩ : Fin 82))

theorem duplicate_mem (B : Board 41) (j : Fin 16) (x : Fin 82) :
    x ∈ duplicate B j ↔ (⟨x.val % 41, by omega⟩ : Fin 41) ∈ B j := by
  unfold duplicate
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
    · have he : (⟨i.val % 41, by omega⟩ : Fin 41) = i := by
        apply Fin.ext
        change i.val % 41 = i.val
        omega
      exact (congrArg (fun u => u ∈ B j) he).mpr hi
    · have he : (⟨(i.val + 41) % 41, by omega⟩ : Fin 41) = i := by
        apply Fin.ext
        change (i.val + 41) % 41 = i.val
        omega
      exact (congrArg (fun u => u ∈ B j) he).mpr hi
  · intro hx
    by_cases h : x.val < 41
    · refine Or.inl ⟨_, hx, ?_⟩
      apply Fin.ext
      change x.val % 41 = x.val
      omega
    · refine Or.inr ⟨_, hx, ?_⟩
      apply Fin.ext
      change x.val % 41 + 41 = x.val
      omega

theorem duplicate_cover (B : Board 41) (h : Cover 12 B) : Cover 24 (duplicate B) := by
  constructor
  · intro j
    unfold duplicate
    refine (Finset.card_union_le _ _).trans ?_
    exact Nat.add_le_add (b := 12) (d := 12) (Finset.card_image_le.trans (h.1 j))
      (Finset.card_image_le.trans (h.1 j))
  · intro x y _
    -- For two copies of one point, pair the original with a different ID
    -- to obtain a block containing it.
    have pair : ∀ u v : Fin 41, ∃ j, u ∈ B j ∧ v ∈ B j := by
      intro u v
      by_cases huv : u = v
      · subst v
        obtain ⟨w, hw⟩ : ∃ w : Fin 41, u ≠ w := by
          by_cases hu : u = 0
          · subst u
            exact ⟨1, by decide⟩
          · exact ⟨0, hu⟩
        obtain ⟨j, hu, _⟩ := h.2 u w hw
        exact ⟨j, hu, hu⟩
      · exact h.2 u v huv
    obtain ⟨j, hx, hy⟩ := pair ⟨x.val % 41, by omega⟩ ⟨y.val % 41, by omega⟩
    exact ⟨j, (duplicate_mem B j x).mpr hx, (duplicate_mem B j y).mpr hy⟩

end Capacity16
