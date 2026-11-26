import FiveBound
import ProtectedPadding
import LowTrade

namespace CoverForty.CoreExtend
open Incidence

/-- Padding can preserve the two representatives of every repeated rank-four
type, so the upper bound also applies directly to undersized blocks. -/
theorem doubled_types_le_four {B : Blocks} (cap : ∀ i, (B i).card ≤ 12)
    (cov : L14.CoversPairs B) : (ElevenCore.doubledTypes B).card ≤ 4 := by
  obtain ⟨D,full,covered,_,keep⟩ := pad_preserving_doubled cap cov
  exact (Finset.card_le_card keep).trans (full_doubled_types_le_four full covered)

#print axioms doubled_types_le_four
end CoverForty.CoreExtend

namespace CoverForty.LowTrade
open Incidence ElevenCore

theorem trade_budget_four {B : Blocks} (cap : ∀ i, (B i).card ≤ 12) (cov : L14.CoversPairs B)
    {P : Finset Point} {f : Point → Point} (counts : balanced B P f)
    (donors : ∀ x ∈ P, ∀ y, row B y = row B x → y = x) (outside : ∀ x ∈ P, f x ∉ P)
    (rank4 : ∀ x ∈ P, rank B (f x) = 4) (fresh : ∀ x ∈ P, row B (f x) ∉ doubledTypes B)
    (distinct : Set.InjOn (fun x => row B (f x)) P) :
    (doubledTypes B).card + P.card ≤ 4 :=
  (count_gain donors outside rank4 fresh distinct).trans
    (CoreExtend.doubled_types_le_four (fun i => (sizes_replace counts i).trans_le (cap i))
      (cover_replace cov P f))

#print axioms trade_budget_four
end CoverForty.LowTrade
