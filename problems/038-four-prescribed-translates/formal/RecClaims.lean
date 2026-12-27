import RecBoundary

/-! The project checker reads level-zero entry points. The corresponding
polymorphic theorems are also checked directly at an arbitrary level. -/
namespace AbelianFour.Stability.Recognition.Checked
open AbelianTriple Finset

theorem singleton_bound (G : Type) [AddCommGroup G] [DecidableEq G]
    (S T : Finset G) (ap : Free S) (ft : Free T) (n : T.card = 4) :
    2*S.card ≤ (sums S T).card ∧ (singles S T).card ≤ 4*((sums S T).card-2*S.card) :=
  @AbelianFour.Stability.Recognition.singleton_bound G _ _ S T ap ft n

theorem outside (G : Type) [AddCommGroup G] [DecidableEq G]
    (S T : Finset G) (ap : Free S) (ft : Free T) (n : T.card = 4)
    (off : ¬ ∃ t a b : G, T = square t a b ∧ Axes a b) :
    S.card ≤ 5*(singles S T).card :=
  @AbelianFour.Stability.Recognition.outside G _ _ S T ap ft n off

theorem square_pass (G : Type) [AddCommGroup G] [DecidableEq G]
    (S T : Finset G) (ap : Free S) (t a b : G)
    (sq : T = square t a b) (ax : Axes a b) :
    let R := survivors S T
    R ⊆ S ∧ (∀ x : G, x ∈ R ↔ x ∈ S ∧ ∀ i ∈ T, x+i ∉ singles S T) ∧
    (∀ x : G, x ∈ R ↔ ∃ z : G, x ∈ ({z+a,z-a,z+b,z-b} : Finset G) ∧
      ({z+a,z-a,z+b,z-b} : Finset G) ⊆ S) ∧
    S.card-R.card ≤ (singles S T).card ∧ (sums R T).card = 2*R.card ∧
    (∀ U ⊆ S, (sums U T).card = 2*U.card → U ⊆ R) ∧
    Crosses R a b ∧ QuotFree R a b :=
  @AbelianFour.Stability.Recognition.square_pass G _ _ S T ap t a b sq ax

theorem trigger (G : Type) [AddCommGroup G] [DecidableEq G]
    (S T : Finset G) (ap : Free S) (ft : Free T) (n : T.card = 4)
    (small : 5*(singles S T).card < S.card ∨ 20*((sums S T).card - 2*S.card) < S.card) :
    let R := survivors S T
    5*(singles S T).card < S.card ∧ R.Nonempty ∧
    ∃ t a b : G, T = square t a b ∧ Axes a b ∧ R ⊆ S ∧
      S.card-R.card ≤ (singles S T).card ∧ (sums R T).card = 2*R.card ∧
      (∀ U ⊆ S, (sums U T).card = 2*U.card → U ⊆ R) ∧
      Crosses R a b ∧ QuotFree R a b :=
  @AbelianFour.Stability.Recognition.trigger G _ _ S T ap ft n small

theorem excess_trigger (G : Type) [AddCommGroup G] [DecidableEq G]
    (S T : Finset G) (ap : Free S) (ft : Free T) (n : 4 ≤ T.card)
    (small : 20*((sums S T).card - 2*S.card) < S.card) :
    T.card = 4 ∧ 5*(singles S T).card < S.card ∧ (survivors S T).Nonempty ∧
      ∃ t a b : G, T = square t a b ∧ Axes a b :=
  @AbelianFour.Stability.Recognition.excess_trigger G _ _ S T ap ft n small

theorem no_singletons (G : Type) [AddCommGroup G] [DecidableEq G]
    (S T : Finset G) (ap : Free S) (ft : Free T) (n : T.card = 4) :
    (sums S T).card = 2*S.card ↔ singles S T = ∅ :=
  @AbelianFour.Stability.Recognition.no_singletons G _ _ S T ap ft n

theorem loss (G : Type) [AddCommGroup G] [DecidableEq G] (S T : Finset G) :
    S.card - (survivors S T).card ≤ (singles S T).card :=
  @AbelianFour.Stability.Recognition.loss G _ _ S T

theorem test_correct (G : Type) [AddCommGroup G] [DecidableEq G] (T : Finset G) :
    squareTest T = true ↔ ∃ t a b : G, T = square t a b ∧ Axes a b :=
  @AbelianFour.Stability.Recognition.test_correct G _ _ T

theorem recovery (G : Type) [AddCommGroup G] [DecidableEq G]
    (S T : Finset G) (ap : Free S) (ft : Free T) (n : 4 ≤ T.card) :
    let R := recover S T
    R ⊆ S ∧ (sums R T).card = 2*R.card ∧
    (∀ U ⊆ S, (sums U T).card = 2*U.card → U ⊆ R) ∧
    ∀ x : G, x ∈ R ↔ x ∈ S ∧ (∃ t a b : G, T = square t a b ∧ Axes a b) ∧
      ∀ i ∈ T, x+i ∉ singles S T :=
  @AbelianFour.Stability.Recognition.recovery G _ _ S T ap ft n

theorem empty_board (G : Type) [AddCommGroup G] [DecidableEq G] (T : Finset G) :
    let S : Finset G := ∅
    (sums S T).card = 2*S.card ∧ 5*(singles S T).card = S.card ∧
    20*((sums S T).card-2*S.card) = S.card ∧ survivors S T = ∅ ∧ recover S T = ∅ ∧
    ¬ ∃ R : Finset G, R ⊆ S ∧ R.Nonempty :=
  @AbelianFour.Stability.Recognition.empty_board G _ _ T

end AbelianFour.Stability.Recognition.Checked
