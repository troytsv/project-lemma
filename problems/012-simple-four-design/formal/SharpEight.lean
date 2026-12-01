import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Powerset

namespace Design13.Links
open Finset

/-- A three-vertex path, a triangle and an isolated edge on the eight vertices. -/
def sharpEdges : Finset (Finset (Fin 8)) := {{0,1},{1,2},{3,4},{3,5},{4,5},{6,7}}

def sharpBlocks : Finset (Finset (Fin 8)) := sharpEdges.image (fun E => univ \ E)

theorem eight_sharp : ∃ E : Finset (Finset (Fin 8)),
    (∀ B ∈ E, B.card = 6) ∧ E.card = 6 ∧
    (((univ : Finset (Fin 8)).powersetCard 4).filter (fun Q => ∀ B ∈ E, ¬ Q ⊆ B)).card = 6 := by
  refine ⟨sharpBlocks, ?_, ?_, ?_⟩ <;> decide +kernel

#print axioms eight_sharp
end Design13.Links
