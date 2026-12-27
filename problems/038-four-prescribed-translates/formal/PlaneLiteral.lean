import FourForward

namespace AbelianFour.Stability.Checks
open Finset

universe u

def raw : Prop :=
  ∀ (G : Type u) [AddCommGroup G] [DecidableEq G] (S T : Finset G),
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x + z = y + y → x = y ∧ y = z) →
    (∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x + z = y + y → x = y ∧ y = z) →
    T.card = 4 →
    (∃ t a b : G, T = {t, t+a, t+b, t+a+b}) →
    (¬ ∃ t a b : G, T = {t, t+a, t+b, t+a+b} ∧
      a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b ∧ a+a+a = 0 ∧ b+b+b = 0) →
    (((S ×ˢ T).image fun p => p.1 + p.2).filter fun z =>
      ((S ×ˢ T).filter fun p => p.1 + p.2 = z).card = 1).card +
    (((S ×ˢ T).image fun p => p.1 + p.2).filter fun z =>
      ((S ×ˢ T).filter fun p => p.1 + p.2 = z).card = 3).card ≤
      6 * (((S ×ˢ T).image fun p => p.1 + p.2).card - 2 * S.card) →
    S.card ≤ 24 * (((S ×ˢ T).image fun p => p.1 + p.2).card - 2 * S.card)

end AbelianFour.Stability.Checks
