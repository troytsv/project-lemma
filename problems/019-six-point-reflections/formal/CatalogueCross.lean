import BaseFloor
import Crossing
import SlopeCount

namespace SixthCross
open Finset
variable {p : ℕ} [Fact p.Prime]

/-- Only pairs with distinct field slopes can supply a quotient. -/
def roots (B : Finset (ZMod p)) : Finset (ZMod p) :=
  ((laws B ×ˢ laws B).filter (fun q => q.1.2 ≠ q.2.2)).image
    (fun q => (q.2.1-q.1.1)/(q.1.2-q.2.2))

/-- For the large-prime lift the released five-point counts alone suffice. -/
theorem catalogue_root (hp : 81 < p) (B : Finset (ZMod p)) (z : ZMod p)
    (hc : B.card = 5) (hf : Prime019.ProgressionFree B) (hb : (Prime019.reflections B).card ≤ 21)
    (hs : (Modular019.reflections (insert z B)).card ≤ 26) :
    z ∈ roots B := by
  have floor := physical_floor hp B hc hf hb
  have count : (laws B).card = (Prime019.reflections B).card + 2*B.card + 1 :=
    four_card (by omega : 3 < p) (Prime019.reflections B) B
  obtain ⟨f,hf',g,hg,hne,he⟩ := cross_of_small hs (by omega)
  exact mem_image.mpr ⟨(f,g),mem_filter.mpr ⟨mem_product.mpr ⟨hf',hg⟩,hne⟩,he.symm⟩

#print axioms catalogue_root
end SixthCross
