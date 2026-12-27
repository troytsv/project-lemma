module

public import Lemma038.StableFibre

@[expose] public section

/-! A finite recipe for the unique greatest equality subset. A possible center
is x-a for a row x. Keep the four rows exactly when all four are present. -/
namespace AbelianFour.Stability
open AbelianTriple Finset Fibre FibreStep

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {S : Finset G} {a b : G}

def wholeCrosses (S : Finset G) (a b : G) : Finset G :=
  crossesAt ((S.image (fun x => x-a)).filter (fun z => cross z a b ⊆ S)) a b

theorem mem_wholeCrosses {x : G} :
    x ∈ wholeCrosses S a b ↔ ∃ z : G, x ∈ cross z a b ∧ cross z a b ⊆ S := by
  rw [wholeCrosses, crossesAt, mem_biUnion]
  constructor
  · rintro ⟨z,h,k⟩
    exact ⟨z,k,(mem_filter.mp h).2⟩
  · rintro ⟨z,k,h⟩
    have m : z+a ∈ S := h (by simp [cross])
    exact ⟨z,mem_filter.mpr ⟨mem_image.mpr ⟨z+a,m,add_sub_cancel_right _ _⟩,h⟩,k⟩

theorem keep_crosses (ap : Free S) (t : G) (pl : Plane a b) :
    Retains S (square t a b) (wholeCrosses S a b) := by
  obtain ⟨R,h⟩ := plane_retain ap t pl
  have cr := plane_crosses (ap.subset h.sub) t pl h.same
  have e : wholeCrosses S a b = R := by
    ext x
    rw [mem_wholeCrosses]
    constructor
    · rintro ⟨z,hx,sub⟩
      have good : (sums (cross z a b) (square t a b)).card = 2*(cross z a b).card := by
        rw [shifted z t pl,card_image_of_injective _ (fun _ _ k => add_left_cancel k),
          eight_card pl,cross_card z pl]
      exact h.greatest _ sub good hx
    · intro hx
      obtain ⟨z,m,k⟩ := cr x hx
      refine ⟨z,mem_cross.mpr m,?_⟩
      intro y hy
      have arm := mem_cross.mp hy
      exact h.sub ((k y (arm_mem arm)).mpr arm)
  rw [e]
  exact h

theorem whole_iff (ap : Free S) (t : G) (pl : Plane a b) :
    (sums S (square t a b)).card = 2*S.card ↔ wholeCrosses S a b = S := by
  have h := keep_crosses ap t pl
  exact ⟨fun eq => Subset.antisymm h.sub (h.greatest S (Subset.refl S) eq),
    fun e => e ▸ h.same⟩

theorem canonical (ap : Free S) (t : G) (pl : Plane a b) :
    let R := wholeCrosses S a b
    R ⊆ S ∧ S.card-R.card ≤ 4*((sums S (square t a b)).card - 2*S.card) ∧
    (sums R (square t a b)).card = 2*R.card ∧
    (∀ U ⊆ S, (sums U (square t a b)).card = 2*U.card → U ⊆ R) ∧
    Crosses R a b ∧ QuotFree R a b ∧ Free (occupiedCosets R a b) := by
  have h := keep_crosses ap t pl
  have f := ap.subset h.sub
  have cr := plane_crosses f t pl h.same
  exact ⟨h.sub,h.cost,h.same,h.greatest,cr,(quotient_iff pl cr).mp f,
    (actual_quotient _ pl cr).mp f⟩

end AbelianFour.Stability
