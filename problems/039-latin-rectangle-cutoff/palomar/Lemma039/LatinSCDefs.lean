module

public import Lemma039.Signs
public import Lemma039.Grid

@[expose] public section

open Finset
noncomputable section
namespace LatinStrict

variable {p : ℕ} [Fact p.Prime]

def affCount (K V : Finset (ZMod p)) (r h : ZMod p) : ℝ :=
  ∑ v ∈ K, if r*v+h ∈ V then (1 : ℝ) else 0

def density (V : Finset (ZMod p)) : ℝ := (V.card:ℝ)/p
def mean (K V : Finset (ZMod p)) : ℝ := (K.card:ℝ) * density V

end LatinStrict
end
