import JointSharp

/-! Root-level copies for the standard type checker. The audit checks
the universal declarations directly at arbitrary levels as well. -/
namespace AbelianFour.Stability.Joint.Checked
open AbelianTriple Finset

theorem floor_bound (G : Type) [AddCommGroup G] [DecidableEq G]
    (S T : Finset G) (ap : Free S) (ft : Free T) (n : 4 ≤ T.card) :
    2*S.card ≤ (sums S T).card :=
  @AbelianFour.Stability.Joint.floor_bound G _ _ S T ap ft n

theorem five_shifts (G : Type) [AddCommGroup G] [DecidableEq G]
    (S T : Finset G) (ap : Free S) (ft : Free T) (n : 5 ≤ T.card) :
    S.card ≤ 7*((sums S T).card - 2*S.card) :=
  @AbelianFour.Stability.Joint.five_shifts G _ _ S T ap ft n

theorem gap (G : Type) [AddCommGroup G] [DecidableEq G]
    (S T : Finset G) (ap : Free S) (ft : Free T) (n : 4 ≤ T.card)
    (off : ¬ ∃ t a b : G, T = square t a b ∧ Axes a b) :
    S.card ≤ 24*((sums S T).card - 2*S.card) :=
  @AbelianFour.Stability.Joint.gap G _ _ S T ap ft n off

theorem expansion (G : Type) [AddCommGroup G] [DecidableEq G]
    (S T : Finset G) (ap : Free S) (ft : Free T) (n : 4 ≤ T.card)
    (off : ¬ ∃ t a b : G, T = square t a b ∧ Axes a b) :
    49*S.card ≤ 24*(sums S T).card :=
  @AbelianFour.Stability.Joint.expansion G _ _ S T ap ft n off

theorem must_plane (G : Type) [AddCommGroup G] [DecidableEq G]
    (S T : Finset G) (ap : Free S) (ft : Free T) (n : 4 ≤ T.card)
    (small : 24*((sums S T).card-2*S.card) < S.card) :
    T.card = 4 ∧ ∃ t a b : G, T = square t a b ∧ Axes a b :=
  @AbelianFour.Stability.Joint.must_plane G _ _ S T ap ft n small

theorem only_empty (G : Type) [AddCommGroup G] [DecidableEq G]
    (S T : Finset G) (ap : Free S) (ft : Free T) (n : 4 ≤ T.card)
    (off : ¬ ∃ t a b : G, T = square t a b ∧ Axes a b) :
    ∀ U ⊆ S, (sums U T).card = 2*U.card ↔ U = ∅ :=
  @AbelianFour.Stability.Joint.only_empty G _ _ S T ap ft n off

theorem on_plane (G : Type) [AddCommGroup G] [DecidableEq G]
    (S T : Finset G) (ap : Free S) (t a b : G)
    (eq : T = square t a b) (ax : Axes a b) :
    ∃ R : Finset G, R ⊆ S ∧
      (∀ x : G, x ∈ R ↔ ∃ z : G, x ∈ ({z+a,z-a,z+b,z-b} : Finset G) ∧
        ({z+a,z-a,z+b,z-b} : Finset G) ⊆ S) ∧
      S.card-R.card ≤ 4*((sums S T).card-2*S.card) ∧ (sums R T).card = 2*R.card ∧
      (∀ U ⊆ S, (sums U T).card = 2*U.card → U ⊆ R) ∧
      Crosses R a b ∧ QuotFree R a b :=
  @AbelianFour.Stability.Joint.on_plane G _ _ S T ap t a b eq ax

theorem greatest (G : Type) [AddCommGroup G] [DecidableEq G]
    (S T : Finset G) (ap : Free S) (ft : Free T) (n : 4 ≤ T.card) :
    ∃! R : Finset G, R ⊆ S ∧ (sums R T).card = 2*R.card ∧
      ∀ U ⊆ S, (sums U T).card = 2*U.card → U ⊆ R :=
  @AbelianFour.Stability.Joint.greatest G _ _ S T ap ft n

theorem stability (G : Type) [AddCommGroup G] [DecidableEq G]
    (S T : Finset G) (ap : Free S) (ft : Free T) (n : 4 ≤ T.card)
    (small : 24*((sums S T).card-2*S.card) < S.card) :
    T.card = 4 ∧ ∃ t a b : G, T = square t a b ∧ Axes a b ∧
      ∃ R : Finset G, R ⊆ S ∧ R.Nonempty ∧
        S.card-R.card ≤ 4*((sums S T).card-2*S.card) ∧
        (sums R T).card = 2*R.card ∧
        (∀ U ⊆ S, (sums U T).card = 2*U.card → U ⊆ R) ∧
        Crosses R a b ∧ QuotFree R a b :=
  @AbelianFour.Stability.Joint.stability G _ _ S T ap ft n small

end AbelianFour.Stability.Joint.Checked
