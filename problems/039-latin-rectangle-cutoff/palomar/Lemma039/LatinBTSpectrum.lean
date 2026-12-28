module

public import Lemma039.LatinDiscDyadic
public import Lemma039.SumStar

@[expose] public section

open Finset LatinPhase LatinDisc
noncomputable section
namespace LatinBetween

variable {p : ℕ} [Fact p.Prime]

def spec (f : ZMod p → ℂ) (n : ℕ) (i : ZMod p) := hat f i * window p n i

def cross (A D : ZMod p → ℂ) (q : ZMod p) : ℂ :=
  ∑ h ∈ LatinPhase.star p, A (-q * h) * D h

def rms (F : ZMod p → ℂ) : ℝ := Real.sqrt (∑ q ∈ LatinPhase.star p, ‖F q‖^2)

def fullNorm (A : ZMod p → ℂ) : ℝ := Real.sqrt (∑ i, ‖A i‖^2)

end LatinBetween
end
