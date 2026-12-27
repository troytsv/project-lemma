module

public import Lemma038.FourEquality

@[expose] public section

/-! A slice has at most four rows because its sums fit into nine places. -/
namespace AbelianFour.Stability.FibreStep
open AbelianTriple Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {S T P Q : Finset G}

lemma sub_sums {A B : Finset G} (h : A ⊆ S) (k : B ⊆ T) : sums A B ⊆ sums S T :=
  image_mono label (product_subset_product h k)

lemma lower_three (ap : Free S) (ft : Free T) (n : 3 ≤ T.card) :
    2*S.card ≤ (sums S T).card := by
  obtain ⟨U,sub,c⟩ := exists_subset_card_eq n
  exact (sum_bound S U ap (ft.subset sub) c).trans
    (card_le_card (sub_sums (Subset.refl S) sub))

open Fibre
variable {a b : G}

lemma square_lower (ap : Free S) (t : G) (pl : Plane a b) :
    2*S.card ≤ (sums S (square t a b)).card :=
  lower_three ap (square_free t pl) (by rw [square_card t pl]; decide)

lemma shifted_offset {t u : G} (h : u ∈ square t a b) : InH a b (u-t) := by
  have e := square_move.mp h
  simp only [square,mem_insert,mem_singleton,zero_add] at e
  rcases e with m|m|m|m <;> rw [m] <;> simp [InH,Arm]

/-- All sums above a row have the same displacement class. -/
lemma offset_iff {x c t u : G} (pl : Plane a b) (h : u ∈ square t a b) :
    InH a b (x+u-(c+t)) ↔ InH a b (x-c) := by
  rw [show x+u-(c+t) = (x-c)+(u-t) by abel]
  exact ⟨fun e => by simpa only [add_sub_cancel_right] using hsub pl e (shifted_offset h),
    fun e => hadd pl e (shifted_offset h)⟩

lemma plane_capacity (ap : Free P) (t c : G) (pl : Plane a b)
    (inside : ∀ x ∈ P, InH a b (x-c)) : P.card ≤ 4 := by
  have lim : (sums P (square t a b)).card ≤ (nine a b).card := by
    apply card_le_card_of_injOn (fun w => w-(c+t))
    · intro z hz
      obtain ⟨x,hx,u,hu,rfl⟩ := mem_sums.mp hz
      exact mem_nine.mpr ((offset_iff pl hu).mpr (inside x hx))
    · exact fun _ _ _ _ h => sub_left_inj.mp h
  rw [nine_card pl] at lim
  have low := square_lower ap t pl
  omega

lemma apart (t c : G) (pl : Plane a b) (inside : ∀ x ∈ P, InH a b (x-c))
    (outside : ∀ x ∈ Q, ¬ InH a b (x-c)) :
    Disjoint (sums P (square t a b)) (sums Q (square t a b)) := by
  apply disjoint_left.mpr
  intro z hp hq
  obtain ⟨x,hx,u,hu,rfl⟩ := mem_sums.mp hp
  obtain ⟨y,hy,v,hv,e⟩ := mem_sums.mp hq
  apply outside y hy
  exact (offset_iff pl hv).mp (by rw [e]; exact (offset_iff pl hu).mpr (inside x hx))

lemma union_sums (P Q T : Finset G) :
    sums (P ∪ Q) T = sums P T ∪ sums Q T := by
  ext z
  simp only [mem_sums,mem_union]
  constructor
  · rintro ⟨x,hx,u,hu,e⟩
    rcases hx with l|r
    · exact Or.inl ⟨x,l,u,hu,e⟩
    · exact Or.inr ⟨x,r,u,hu,e⟩
  · rintro (⟨x,hx,u,hu,e⟩|⟨x,hx,u,hu,e⟩)
    · exact ⟨x,Or.inl hx,u,hu,e⟩
    · exact ⟨x,Or.inr hx,u,hu,e⟩

lemma separated_count {U V : Finset G}
    (sep : Disjoint (sums P T) (sums Q T)) (up : U ⊆ P) (vq : V ⊆ Q) :
    (sums (U ∪ V) T).card = (sums U T).card + (sums V T).card := by
  rw [union_sums,card_union_of_disjoint
    (sep.mono (sub_sums up (Subset.refl T)) (sub_sums vq (Subset.refl T)))]

end AbelianFour.Stability.FibreStep
