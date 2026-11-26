import PencilNineCenters
import PencilWordMoments

namespace CoverForty.PencilRows
open Finset Incidence

/-- Any four distinct rank-four rows through a common coordinate, disjoint
elsewhere, permit at most eight exterior low membership types. -/
theorem pencil_words_le_eight {B : Blocks} (full : ∀ i, (B i).card = 12)
    (cov : L14.CoversPairs B) (anch : Fin 4 → Point) (ar : ∀ j, row B (anch j) = ray j) :
    (lowWords B).card ≤ 8 := by
  have dist : TwoDistances (lowWords B) := fun _ hw _ hv ne =>
    pencil_word_agreements (fun i => (full i).le) cov anch ar hw hv ne
  have bound := two_distance_card_le_nine _ dist
  by_contra! many
  have size : (lowWords B).card = 9 := by omega
  exact pencil_nine_centers_impossible full cov anch ar size (nine_word_equality _ dist size)

#print axioms pencil_words_le_eight
end CoverForty.PencilRows
