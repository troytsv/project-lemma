module

public import Proof.Window

@[expose] public section

namespace Thin
open Zebra

/-- Linear-size input for an actual cycle. An inverse index per cell is
    checked on the occupied squares. Elsewhere its value is arbitrary. -/
theorem read_cycle {r n m : ℕ} (f : Fin m → Cell (3*r+1) n)
    (idx : Cell (3*r+1) n → Fin m) (big : 3≤m)
    (inverse : ∀ i, idx (f i)=i)
    (step : ∀ i, Leap r (f i) (f (turn i))) :
    IsPath (Leap r) f ∧ Closes (Leap r) f := by
  refine ⟨⟨Function.LeftInverse.injective inverse,?_⟩,big,?_⟩
  · intro i j t
    have h : turn i=j := Fin.ext ((turn_val _ (by omega)).trans t.symm)
    exact h ▸ step i
  intro i j t u
  have h : turn i=j := Fin.ext ((turn_last _ t).trans u.symm)
  exact h ▸ step i

/-- For each middle square of the correct family we also check that the
    inverse index actually points to it. -/
theorem read_colour {r n m a : ℕ} (f : Fin m → Cell (3*r+1) n)
    (idx : Cell (3*r+1) n → Fin m) (big : 3≤m)
    (inverse : ∀ i, idx (f i)=i)
    (step : ∀ i, Leap r (f i) (f (turn i)))
    (same : ∀ i, family r (coords (f i))=a)
    (full : ∀ j k, Middle (j,k) → tone (j,k)=a → f (idx (j,k)) = (j,k))
    (access : ∃ u v, Boundary r a u v ∧ Link true f u v) :
    ColourLoop r n a f := by
  obtain ⟨h,c⟩ := read_cycle f idx big inverse step
  exact ⟨h,c,same,fun z t y => ⟨idx z,full _ _ t y⟩,access⟩

end Thin
