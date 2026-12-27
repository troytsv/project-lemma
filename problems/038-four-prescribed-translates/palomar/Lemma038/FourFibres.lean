module

public import Lemma038.FourFibresChoice
public import Lemma038.FourFibresEight

@[expose] public section

/-! The constructive direction for four prescribed translates. The count
    holds for every family of crosses even before testing the quotient. -/
namespace AbelianFour
open AbelianTriple Finset Fibre
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {S : Finset G}

lemma split_sums (Z : Finset G) (t a b : G) :
    sums (crossesAt Z a b) (square t a b) =
      Z.biUnion (fun z => sums (cross z a b) (square t a b)) := by
  ext x
  rw [mem_sums,mem_biUnion]
  constructor
  · rintro ⟨y,hy,v,hv,e⟩
    obtain ⟨z,hz,h⟩ := mem_biUnion.mp hy
    exact ⟨z,hz,mem_sums.mpr ⟨y,h,v,hv,e⟩⟩
  · rintro ⟨z,hz,h⟩
    obtain ⟨y,hy,v,hv,e⟩ := mem_sums.mp h
    exact ⟨y,mem_biUnion.mpr ⟨z,hz,hy⟩,v,hv,e⟩

theorem crosses_sums (Z : Finset G) (t : G) {a b : G}
    (pl : Plane a b) (hd : CentersDistinct Z a b) :
    (sums (crossesAt Z a b) (square t a b)).card = 8*Z.card := by
  let W (z : G) := sums (cross z a b) (square t a b)
  have coset {w z : G} (h : w ∈ W z) : InH a b (w-t-z) := by
    unfold W at h
    rw [shifted z t pl,mem_image] at h
    obtain ⟨u,hu,rfl⟩ := h
    rw [show z+t+u-t-z=u by abel]
    exact eight_mem hu
  have disj : (↑Z : Set G).PairwiseDisjoint W := by
    intro z hz w hw ne
    exact disjoint_left.mpr fun _ u v => ne (hd.same pl hz hw (coset u) (coset v))
  have local_card (z : G) : (W z).card = 8 := by
    unfold W
    rw [shifted z t pl,card_image_of_injective _ (fun _ _ e => add_left_cancel e),
        eight_card pl]
  rw [split_sums,card_biUnion disj]
  simp only [local_card,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]

theorem count_crosses (t : G) {a b : G} (pl : Plane a b) (cr : Crosses S a b) :
    (sums S (square t a b)).card = 2*S.card := by
  obtain ⟨Z,hd,e⟩ := representatives pl cr
  rw [← e,crosses_sums Z t pl hd,crosses_card Z pl hd,← mul_assoc]
  rfl

theorem converse (t : G) {a b : G} (pl : Plane a b) (cr : Crosses S a b) (qf : QuotFree S a b) :
    Free S ∧ Free (square t a b) ∧ (square t a b).card = 4 ∧
      (sums S (square t a b)).card = 2*S.card :=
  ⟨(quotient_iff pl cr).mpr qf,square_free t pl,square_card t pl,count_crosses t pl cr⟩

theorem centers_free (Z : Finset G) {a b : G} (pl : Plane a b)
    (hd : CentersDistinct Z a b) :
    Free (crossesAt Z a b) ↔ QuotFree Z a b :=
  (quotient_iff pl (all_centers Z pl hd)).trans (centers_quotient Z pl)

/-- On a fixed set of different cosets one chooses the centers freely.
    The sum count does not depend on the progression condition. -/
theorem choose_centers (Z : Finset G) (t : G) {a b : G} (pl : Plane a b)
    (hd : CentersDistinct Z a b) (c : G → G) (hc : ∀ x ∈ Z, InH a b (c x-x)) :
    let R := crossesAt (Z.image c) a b
    (Free R ↔ QuotFree Z a b) ∧ R.card = 4*Z.card ∧
      (sums R (square t a b)).card = 8*Z.card := by
  obtain ⟨hd',n,q⟩ := independent_centers Z pl hd c hc
  exact ⟨(centers_free _ pl hd').trans q,(crosses_card _ pl hd').trans (congrArg (4*·) n),
    (crosses_sums _ t pl hd').trans (congrArg (8*·) n)⟩

end AbelianFour
