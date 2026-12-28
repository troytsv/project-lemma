module

public import Lemma040.C16Board
public import Mathlib.Data.Fintype.Fin

@[expose] public section

namespace Capacity16
set_option autoImplicit false

/-- Restrict the points to an initial segment without changing the block indices.
    This includes populations zero and one. -/
theorem restrict_cover {k v w : Nat} (hw : w ≤ v) (B : Board v) (hB : Cover k B) :
    ∃ C : Board w, Cover k C := by
  let f : Fin w → Fin v := fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hw⟩
  have hinj : Function.Injective f := by
    intro x y h
    have same := congrArg (fun t : Fin v => t.val) h
    exact Fin.ext same
  let C : Board w := fun j => Finset.univ.filter fun i => f i ∈ B j
  refine ⟨C, ?_, ?_⟩
  · intro j
    apply Nat.le_trans _ (hB.1 j)
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      exact (Finset.mem_filter.mp hi).2
    · intro x _ y _ he
      exact hinj he
  · intro x y hxy
    obtain ⟨j, hx, hy⟩ := hB.2 (f x) (f y) (fun eq => hxy (hinj eq))
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩

end Capacity16
