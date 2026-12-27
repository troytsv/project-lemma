module

public import Lemma038.FourFibresCenters

@[expose] public section

/-! The representatives in the quotient may be fixed before the centers
    are chosen. Only the displacement condition involves the choice map. -/
namespace AbelianFour
open Finset Fibre
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem independent_centers (Z : Finset G) {a b : G} (pl : Plane a b)
    (hd : CentersDistinct Z a b) (c : G → G) (hc : ∀ x ∈ Z, InH a b (c x-x)) :
    CentersDistinct (Z.image c) a b ∧ (Z.image c).card = Z.card ∧
    (QuotFree (Z.image c) a b ↔ QuotFree Z a b) := by
  have same {x y : G} (hx : x ∈ Z) (hy : y ∈ Z) (h : InH a b (c x-c y)) : x = y := by
    apply hd x hx y hy
    rw [show x-y = (c x-c y)-(c x-x)+(c y-y) by abel]
    exact hadd pl (hsub pl h (hc x hx)) (hc y hy)
  refine ⟨?_,card_image_iff.mpr ?_,?_⟩
  · intro u hu v hv e
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact congrArg c (same hx hy e)
  · intro x hx y hy eq
    exact same hx hy (by rw [eq,sub_self]; exact hzero a b)
  · constructor
    · intro q
      apply quotient_cover pl q
      intro x hx
      exact ⟨c x,mem_image_of_mem c hx,by rw [← neg_sub]; exact hneg (hc x hx)⟩
    · intro q
      apply quotient_cover pl q
      intro u hu
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
      exact ⟨x,hx,hc x hx⟩

theorem occupied_iff (Z : Finset G) {a b : G} (pl : Plane a b)
    (c : G → G) (hc : ∀ x ∈ Z, InH a b (c x-x)) (u : G) :
    (∃ y ∈ crossesAt (Z.image c) a b, InH a b (u-y)) ↔ ∃ x ∈ Z, InH a b (u-x) := by
  constructor
  · rintro ⟨y,hy,e⟩
    obtain ⟨w,hw,m⟩ := mem_crossesAt.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    refine ⟨x,hx,?_⟩
    rw [show u-x = u-y+(y-c x)+(c x-x) by abel]
    exact hadd pl (hadd pl e (arm_mem m)) (hc x hx)
  · rintro ⟨x,hx,h⟩
    refine ⟨c x+a,mem_crossesAt.mpr ⟨c x,mem_image_of_mem c hx,Or.inl (by abel)⟩,?_⟩
    rw [show u-(c x+a) = (u-x)-(c x-x)-a by abel]
    exact hsub pl (hsub pl h (hc x hx)) (arm_mem (Or.inl rfl))

end AbelianFour
