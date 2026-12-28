module

public import Lemma039.WholeGrid

@[expose] public section

open Finset LatinPhase
noncomputable section
namespace LatinBetween

/-- Center the jump itself, including zero. -/
def saw (y : ℝ) : ℝ := if Int.fract y = 0 then 0 else 1 - 2 * Int.fract y

theorem saw_period {x y : ℝ} (h : Period x y) : saw x = saw y := by
  obtain ⟨i,rfl⟩ := h
  simp only [saw, Int.fract_add_intCast]

variable {m : ℕ}

def det (b c : H m) : ZMod m := b.1 * c.2 - b.2 * c.1

def ord (w : ZMod m) : ℕ := m / w.val.gcd m

end LatinBetween
end
