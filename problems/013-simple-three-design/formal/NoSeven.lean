import FixedCore
import PriceMask

namespace Design16.LeePrefix
open Finset

/-- The literal seven blocks of the unique normalized open path
cannot lie in any derived design with the stated triple multiplicities. -/
theorem no_literal_path (family : Finset Block) (hk : ∀ b ∈ family, b.card = 6)
    (hp : ∀ q : Block, q.card = 2 → (family.filter (q ⊆ ·)).card = 5)
    (ht : ∀ q : Block, q.card = 3 →
      (family.filter (q ⊆ ·)).card = 1 ∨ (family.filter (q ⊆ ·)).card = 2)
    (sub : ({A,B,C,D,E,F,G} : Finset Block) ⊆ family) : False := by
  apply impossible_price family hk hp ht sub priceTerms price_term_sizes price_required
  intro b hc legal
  exact column_price_le b hc (legal_numeric legal)

end Design16.LeePrefix
