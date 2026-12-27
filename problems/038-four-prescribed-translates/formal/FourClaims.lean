import FourEquality

/-! Type-zero entries for the stock literal checker. Every mathematical
    statement below is also checked on its original, arbitrary universe. -/
namespace AbelianFour.Checked
open AbelianTriple

theorem equality (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G)
    (ne : S.Nonempty) :
    (Free S ∧ Free T ∧ T.card = 4 ∧ (sums S T).card = 2*S.card) ↔ Shape S T :=
  AbelianFour.equality S T ne

theorem physical_equality (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G)
    (ne : S.Nonempty) (n : T.card = 4) :
    (Free S ∧ Free T ∧ (sums S T).card = 2*S.card) ↔
    ∃ t a b : G, T = square t a b ∧ Axes a b ∧ Crosses S a b ∧ QuotFree S a b :=
  AbelianFour.physical_equality S T ne n

theorem parametrization (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G) :
    (S.Nonempty ∧ Free S ∧ Free T ∧ T.card = 4 ∧ (sums S T).card = 2*S.card) ↔
    ∃ (t a b : G) (Z : Finset G), T = square t a b ∧ Plane a b ∧ Z.Nonempty ∧
      CentersDistinct Z a b ∧ Free (occupiedCosets Z a b) ∧ S = crossesAt Z a b :=
  AbelianFour.parametrization S T

theorem construction (G : Type) [AddCommGroup G] [DecidableEq G] (Z : Finset G)
    (t a b : G) (ne : Z.Nonempty) (ax : Axes a b) (hd : CentersDistinct Z a b)
    (qf : QuotFree Z a b) :
    let S := crossesAt Z a b
    let T := square t a b
    Free S ∧ Free T ∧ T.card = 4 ∧ S.card = 4*Z.card ∧ (sums S T).card = 2*S.card :=
  AbelianFour.construction Z t a b ne ax hd qf

theorem choose_centers (G : Type) [AddCommGroup G] [DecidableEq G]
    (Z : Finset G) (t a b : G) (pl : Plane a b)
    (hd : CentersDistinct Z a b) (c : G → G) (hc : ∀ x ∈ Z, InH a b (c x-x)) :
    let R := crossesAt (Z.image c) a b
    (Free R ↔ QuotFree Z a b) ∧ R.card = 4*Z.card ∧
      (sums R (square t a b)).card = 8*Z.card :=
  AbelianFour.choose_centers Z t pl hd c hc

theorem occupied_iff (G : Type) [AddCommGroup G] [DecidableEq G] (Z : Finset G)
    (a b : G) (pl : Plane a b) (c : G → G) (hc : ∀ x ∈ Z, InH a b (c x-x)) (u : G) :
    (∃ y ∈ crossesAt (Z.image c) a b, InH a b (u-y)) ↔ ∃ x ∈ Z, InH a b (u-x) :=
  AbelianFour.occupied_iff Z pl c hc u

theorem order_nine (G : Type) [AddCommGroup G] (a b : G) (pl : Plane a b) :
    ∃ K : Finset G, K.card = 9 ∧ ∀ x, x ∈ K ↔ x ∈ AddSubgroup.closure ({a,b} : Set G) :=
  AbelianFour.order_nine pl

theorem actual_quotient (G : Type) [AddCommGroup G] (a b : G) (S : Finset G)
    (pl : Plane a b) (cr : Crosses S a b) :
    Free S ↔ Free (occupiedCosets S a b) :=
  AbelianFour.actual_quotient S pl cr

theorem pair_count (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G)
    (ap : Free S) (ft : Free T) (n : T.card = 4) (eq : (sums S T).card = 2*S.card) :
    ∀ z ∈ sums S T, ((S ×ˢ T).filter fun p => p.1+p.2 = z).card = 2 :=
  AbelianFour.pair_count S T ap ft n eq

theorem above_four (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G)
    (ap : Free S) (ft : Free T) (ne : S.Nonempty) (many : 5 ≤ T.card) :
    2*S.card < (sums S T).card :=
  AbelianFour.above_four ap ft ne many

end AbelianFour.Checked
