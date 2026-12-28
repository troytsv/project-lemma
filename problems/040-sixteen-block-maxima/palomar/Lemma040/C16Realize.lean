module

public import Lemma040.C16Board
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.OfFn

@[expose] public section

namespace Capacity16
set_option autoImplicit false

def visits (xs : List Nat) (j : Nat) : Nat :=
  (xs.filter fun m => m.testBit j).length

/-- Points are list positions, so equal masks still contribute separately to each load. -/
theorem realize {k v : Nat} (xs : List Nat) (len : xs.length = v)
    (bounded : ∀ j : Fin 16, visits xs j.val ≤ k)
    (meet : ∀ a ∈ xs, ∀ b ∈ xs, ∃ j : Fin 16,
      a.testBit j.val = true ∧ b.testBit j.val = true) :
    ∃ B : Board v, Cover k B := by
  subst v
  let B : Board xs.length := fun j =>
    Finset.univ.filter fun i => (xs.get i).testBit j.val = true
  refine ⟨B, ?_, ?_⟩
  · intro j
    have h := List.countP_ofFn xs.get (fun m => m.testBit j.val)
    rw [List.ofFn_get, List.countP_eq_length_filter] at h
    exact h.symm.le.trans (bounded j)
  · intro x y _
    obtain ⟨j, hx, hy⟩ := meet (xs.get x) (List.get_mem xs x) (xs.get y) (List.get_mem xs y)
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩

end Capacity16
