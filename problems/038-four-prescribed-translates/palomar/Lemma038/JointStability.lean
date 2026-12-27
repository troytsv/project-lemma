module

public import Lemma038.JointGap
public import Lemma038.StableFibreKeep

@[expose] public section

/-! Deletion keeps precisely the complete crosses in the exceptional
case. Outside it there is no nonempty equality subset. -/
namespace AbelianFour.Stability.Joint
open AbelianTriple Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The same characterization works for every representation on the
plane. Containment of every equality subset implies uniqueness. -/
theorem on_plane (S T : Finset G) (ap : Free S) (t a b : G)
    (eq : T = square t a b) (ax : Axes a b) :
    ∃ R : Finset G, R ⊆ S ∧
      (∀ x : G, x ∈ R ↔ ∃ z : G, x ∈ ({z+a,z-a,z+b,z-b} : Finset G) ∧
        ({z+a,z-a,z+b,z-b} : Finset G) ⊆ S) ∧
      S.card-R.card ≤ 4*((sums S T).card-2*S.card) ∧ (sums R T).card = 2*R.card ∧
      (∀ U ⊆ S, (sums U T).card = 2*U.card → U ⊆ R) ∧
      Crosses R a b ∧ QuotFree R a b := by
  subst T
  obtain ⟨sub,cost,same,great,cr,q,_⟩ := canonical ap t (axes.mpr ax)
  exact ⟨wholeCrosses S a b,sub,fun _ => mem_wholeCrosses,cost,same,great,cr,q⟩

/-- This statement allows empty S and an empty remainder. The
qualifying subset is greatest under inclusion, even when there are
several choices of axes. -/
theorem greatest (S T : Finset G) (ap : Free S) (ft : Free T) (n : 4 ≤ T.card) :
    ∃! R : Finset G, R ⊆ S ∧ (sums R T).card = 2*R.card ∧
      ∀ U ⊆ S, (sums U T).card = 2*U.card → U ⊆ R := by
  have ex : ∃ R : Finset G, R ⊆ S ∧ (sums R T).card = 2*R.card ∧
      ∀ U ⊆ S, (sums U T).card = 2*U.card → U ⊆ R := by
    by_cases plane : ∃ t a b : G, T = square t a b ∧ Axes a b
    · obtain ⟨t,a,b,sq,ax⟩ := plane
      obtain ⟨R,sub,_,_,same,g,_⟩ := on_plane S T ap t a b sq ax
      exact ⟨R,sub,same,g⟩
    · have none := only_empty S T ap ft n plane
      refine ⟨∅,empty_subset S,(none ∅ (empty_subset S)).mpr rfl,?_⟩
      intro U sub eq
      exact ((none U sub).mp eq).le
  obtain ⟨R,h,e,g⟩ := ex
  refine ⟨R,⟨h,e,g⟩,?_⟩
  rintro U ⟨sub,eq,gr⟩
  exact Subset.antisymm (g U sub eq) (gr R h e)

/-- Near equality forces precisely four shifts on the order-nine plane.
All quotient constraints below refer to the retained rows. -/
theorem stability (S T : Finset G) (ap : Free S) (ft : Free T) (n : 4 ≤ T.card)
    (small : 24*((sums S T).card-2*S.card) < S.card) :
    T.card = 4 ∧ ∃ t a b : G, T = square t a b ∧ Axes a b ∧
      ∃ R : Finset G, R ⊆ S ∧ R.Nonempty ∧
        S.card-R.card ≤ 4*((sums S T).card-2*S.card) ∧
        (sums R T).card = 2*R.card ∧
        (∀ U ⊆ S, (sums U T).card = 2*U.card → U ⊆ R) ∧
        Crosses R a b ∧ QuotFree R a b := by
  obtain ⟨k,t,a,b,sq,ax⟩ := must_plane S T ap ft n small
  obtain ⟨R,h,_,c,e,g,cr,q⟩ := on_plane S T ap t a b sq ax
  exact ⟨k,t,a,b,sq,ax,R,h,card_pos.mp (by omega),c,e,g,cr,q⟩

end AbelianFour.Stability.Joint
