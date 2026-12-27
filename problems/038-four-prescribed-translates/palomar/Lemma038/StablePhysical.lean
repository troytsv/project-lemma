module

public import Lemma038.StableSharp

@[expose] public section

/-! Statements on the original sets. There is no restriction to a
finite, cyclic or torsion-free ambient group. -/
namespace AbelianFour.Stability
open AbelianTriple Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem uniform_floor (S T : Finset G) (ap : Free S) (ft : Free T) (n : T.card = 4) :
    2*S.card ≤ (sums S T).card := by
  obtain ⟨s,hs⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  have k : (T.erase s).card = 3 := by rw [card_erase_of_mem hs,n]
  have sub : sums S (T.erase s) ⊆ sums S T :=
    image_mono label (product_subset_product (Subset.refl S) (erase_subset _ _))
  exact (sum_bound S _ ap (ft.subset (erase_subset _ _)) k).trans (card_le_card sub)

theorem multiplicities (S T : Finset G) (ap : Free S) (ft : Free T) (n : T.card = 4) :
    (layer S T 1).card ≤ 4*((sums S T).card - 2*S.card) ∧
    (layer S T 3).card ≤ 2*((sums S T).card - 2*S.card) :=
  budgets ap ft n

theorem odd_counts (S T : Finset G) (ap : Free S) (ft : Free T) (n : T.card = 4) :
    (layer S T 1).card + (layer S T 3).card ≤ 6*((sums S T).card - 2*S.card) :=
  odd_bound ap ft n

theorem all_charges (S T : Finset G) (ap : Free S) (ft : Free T) (n : T.card = 4)
    (sep : Separate T) :
    S.card ≤ 5*(layer S T 1).card + 2*(layer S T 3).card :=
  tally ap ft n sep (sharp_budget ap ft n sep)

theorem by_differences (S T : Finset G) (ap : Free S) (ft : Free T) (n : T.card = 4)
    (sep : Separate T) :
    S.card ≤ 24*((sums S T).card - 2*S.card) :=
  separate_gap ap ft n sep

theorem by_shape (S T : Finset G) (ap : Free S) (ft : Free T) (n : T.card = 4)
    (off : ¬ ∃ t a b : G, T = {t,t+a,t+b,t+a+b}) :
    S.card ≤ 24*((sums S T).card - 2*S.card) := by
  apply nonrectangle_gap ap ft n
  rintro ⟨t,a,b,shape,_⟩
  exact off ⟨t,a,b,shape⟩

theorem ratio (S T : Finset G) (ap : Free S) (ft : Free T) (n : T.card = 4)
    (off : ¬ ∃ t a b : G, T = {t,t+a,t+b,t+a+b}) :
    49*S.card ≤ 24*(sums S T).card := by
  have floor := uniform_floor S T ap ft n
  have gain := by_shape S T ap ft n off
  omega

theorem forces_rectangle (S T : Finset G) (ap : Free S) (ft : Free T) (n : T.card = 4)
    (small : 24*((sums S T).card - 2*S.card) < S.card) :
    ∃ t a b : G, T = {t,t+a,t+b,t+a+b} := by
  by_contra bad
  exact Nat.not_lt_of_le (by_shape S T ap ft n bad) small

end AbelianFour.Stability
