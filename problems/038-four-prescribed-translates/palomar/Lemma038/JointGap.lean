module

public import Lemma038.StablePhysical
public import Lemma038.StablePlane
public import Lemma038.StableFive
public import Lemma038.FourEquality

@[expose] public section

/-! Near equality for prescribed translates in an arbitrary abelian group.
All cardinalities below count distinct elements of the original sumset. -/
namespace AbelianFour.Stability.Joint
open AbelianTriple Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- In particular, all later natural subtractions in the excess are exact. -/
theorem floor_bound (S T : Finset G) (ap : Free S) (ft : Free T) (n : 4 ≤ T.card) :
    2*S.card ≤ (sums S T).card := by
  obtain ⟨U,sub,size⟩ := exists_subset_card_eq n
  exact (uniform_floor S U ap (ft.subset sub) size).trans
    (card_le_card (image_mono label (product_subset_product (Subset.refl S) sub)))

theorem five_shifts (S T : Finset G) (ap : Free S) (ft : Free T) (n : 5 ≤ T.card) :
    S.card ≤ 7*((sums S T).card - 2*S.card) :=
  five_gap ap ft n

/-- The plane alternative is existential over every translation and
every ordering of the directions, not tied to one proposed square. -/
theorem gap (S T : Finset G) (ap : Free S) (ft : Free T) (n : 4 ≤ T.card)
    (off : ¬ ∃ t a b : G, T = square t a b ∧ Axes a b) :
    S.card ≤ 24*((sums S T).card - 2*S.card) := by
  by_cases size : T.card = 4
  · by_cases rect : Rectangle T
    · have no : ¬ ∃ t a b, T = square t a b ∧ Plane a b := by
        rintro ⟨t,a,b,h,p⟩
        exact off ⟨t,a,b,h,axes.mp p⟩
      exact rectangle_gap ap ft size rect no (odd_bound ap ft size)
    · exact nonrectangle_gap ap ft size rect
  have high := five_shifts S T ap ft (by omega)
  omega

theorem expansion (S T : Finset G) (ap : Free S) (ft : Free T) (n : 4 ≤ T.card)
    (off : ¬ ∃ t a b : G, T = square t a b ∧ Axes a b) :
    49*S.card ≤ 24*(sums S T).card := by
  have h := floor_bound S T ap ft n
  have g := gap S T ap ft n off
  omega

theorem must_plane (S T : Finset G) (ap : Free S) (ft : Free T) (n : 4 ≤ T.card)
    (small : 24*((sums S T).card-2*S.card) < S.card) :
    T.card = 4 ∧ ∃ t a b : G, T = square t a b ∧ Axes a b := by
  have ex : ∃ t a b : G, T = square t a b ∧ Axes a b := by
    by_contra off
    exact Nat.not_lt_of_le (gap S T ap ft n off) small
  obtain ⟨t,a,b,sq,ax⟩ := ex
  exact ⟨sq ▸ (Fibre.square_card t (axes.mpr ax)), t,a,b,sq,ax⟩

/-- Outside this plane the empty set is the sole equality subset.
This does not require the starting set itself to be nonempty. -/
theorem only_empty (S T : Finset G) (ap : Free S) (ft : Free T) (n : 4 ≤ T.card)
    (off : ¬ ∃ t a b : G, T = square t a b ∧ Axes a b) :
    ∀ U ⊆ S, (sums U T).card = 2*U.card ↔ U = ∅ := by
  intro U sub
  constructor
  · intro eq
    have h := gap U T (ap.subset sub) ft n off
    apply card_eq_zero.mp
    omega
  · intro e
    simp [e,sums]

end AbelianFour.Stability.Joint
