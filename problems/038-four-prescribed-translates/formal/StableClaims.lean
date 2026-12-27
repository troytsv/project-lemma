import StablePhysical

/-! Entries specialized to the universe used by the stock type audit. -/
namespace AbelianFour.Stability.Checked
open AbelianTriple

theorem uniform_floor (G : Type) [AddCommGroup G] [DecidableEq G]
    (S T : Finset G) (ap : Free S) (ft : Free T) (n : T.card = 4) :
    2*S.card ≤ (sums S T).card :=
  AbelianFour.Stability.uniform_floor S T ap ft n

theorem multiplicities (G : Type) [AddCommGroup G] [DecidableEq G]
    (S T : Finset G) (ap : Free S) (ft : Free T) (n : T.card = 4) :
    (layer S T 1).card ≤ 4*((sums S T).card - 2*S.card) ∧
    (layer S T 3).card ≤ 2*((sums S T).card - 2*S.card) :=
  AbelianFour.Stability.multiplicities S T ap ft n

theorem odd_counts (G : Type) [AddCommGroup G] [DecidableEq G]
    (S T : Finset G) (ap : Free S) (ft : Free T) (n : T.card = 4) :
    (layer S T 1).card + (layer S T 3).card ≤ 6*((sums S T).card - 2*S.card) :=
  AbelianFour.Stability.odd_counts S T ap ft n

theorem all_charges (G : Type) [AddCommGroup G] [DecidableEq G]
    (S T : Finset G) (ap : Free S) (ft : Free T) (n : T.card = 4)
    (sep : Separate T) :
    S.card ≤ 5*(layer S T 1).card + 2*(layer S T 3).card :=
  AbelianFour.Stability.all_charges S T ap ft n sep

theorem by_differences (G : Type) [AddCommGroup G] [DecidableEq G]
    (S T : Finset G) (ap : Free S) (ft : Free T) (n : T.card = 4)
    (sep : Separate T) :
    S.card ≤ 24*((sums S T).card - 2*S.card) :=
  AbelianFour.Stability.by_differences S T ap ft n sep

theorem by_shape (G : Type) [AddCommGroup G] [DecidableEq G]
    (S T : Finset G) (ap : Free S) (ft : Free T) (n : T.card = 4)
    (off : ¬ ∃ t a b : G, T = {t,t+a,t+b,t+a+b}) :
    S.card ≤ 24*((sums S T).card - 2*S.card) :=
  AbelianFour.Stability.by_shape S T ap ft n off

theorem ratio (G : Type) [AddCommGroup G] [DecidableEq G]
    (S T : Finset G) (ap : Free S) (ft : Free T) (n : T.card = 4)
    (off : ¬ ∃ t a b : G, T = {t,t+a,t+b,t+a+b}) :
    49*S.card ≤ 24*(sums S T).card :=
  AbelianFour.Stability.ratio S T ap ft n off

theorem forces_rectangle (G : Type) [AddCommGroup G] [DecidableEq G]
    (S T : Finset G) (ap : Free S) (ft : Free T) (n : T.card = 4)
    (small : 24*((sums S T).card - 2*S.card) < S.card) :
    ∃ t a b : G, T = {t,t+a,t+b,t+a+b} :=
  AbelianFour.Stability.forces_rectangle S T ap ft n small

end AbelianFour.Stability.Checked
