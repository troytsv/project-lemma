module

public import Lemma038.StablePlaneSmall

@[expose] public section

/-!
Short-axis recognition. Adapted from the invariant block argument of
StablePlaneSmall.lean. Translation into the block bounds the number of
sums, and strict excess then bounds the number of rows by seven.
-/

namespace AbelianFour.Stability.Recognition
open AbelianTriple Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {S T H : Finset G} {a b t : G}

/-- Membership in the block is recovered from a sum by subtracting the
fixed origin of the shifts. Hence the two pieces give disjoint sums. -/
private lemma block_sums (S : Finset G) (sq : T = square t a b)
    (ha : ∀ y, y+a ∈ H ↔ y ∈ H) (hb : ∀ y, y+b ∈ H ↔ y ∈ H) :
    (sums (S.filter fun y => y ∈ H) T).card ≤ H.card ∧
    (sums (S.filter fun y => y ∈ H) T).card +
    (sums (S.filter fun y => y ∉ H) T).card ≤ (sums S T).card := by
  have recov (y : G) (j : G) (hj : j ∈ T) : y+j-t ∈ H ↔ y ∈ H := by
    rw [sq] at hj
    simp only [square, mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · rw [add_sub_cancel_right]
    · rw [show y+(t+a)-t = y+a by abel, ha]
    · rw [show y+(t+b)-t = y+b by abel, hb]
    · rw [show y+(t+a+b)-t = y+a+b by abel, hb, ha]
  let A := S.filter fun y => y ∈ H
  let B := S.filter fun y => y ∉ H
  have inside : sums A T ⊆ H.image (fun z => z+t) := by
    intro u hu
    obtain ⟨x,hx,j,hj,e⟩ := mem_sums.mp hu
    exact mem_image.mpr ⟨x+j-t, (recov x j hj).mpr (mem_filter.mp hx).2,
      (sub_add_cancel _ _).trans e⟩
  refine ⟨(card_le_card inside).trans card_image_le, ?_⟩
  have dj : Disjoint (sums A T) (sums B T) := by
    apply disjoint_left.mpr
    intro u p q
    obtain ⟨x,hx,i,hi,e⟩ := mem_sums.mp p
    obtain ⟨y,hy,j,hj,f⟩ := mem_sums.mp q
    have m := (recov x i hi).mpr (mem_filter.mp hx).2
    rw [e, ← f] at m
    exact (mem_filter.mp hy).2 ((recov y j hj).mp m)
  rw [← card_union_of_disjoint dj]
  apply card_le_card
  exact union_subset (image_mono label (product_subset_product (filter_subset _ _) (Subset.refl T)))
    (image_mono label (product_subset_product (filter_subset _ _) (Subset.refl T)))

lemma tiny_gap (ap : Free S) (ft : Free T) (n : T.card = 4)
    (sq : T = square t a b) (off : ¬ ∃ t a b, T = square t a b ∧ Plane a b)
    (sa : a+a+a = 0 ∨ a+a+a+a = 0) (sb : b+b+b = 0 ∨ b+b+b+b = 0) :
    S.card ≤ 7 * ((sums S T).card - 2 * S.card) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases emp : S = ∅
    · simp [emp]
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr emp
    obtain ⟨H,xh,cap,ha,hb⟩ := box x a b sa sb
    let A := S.filter fun y => y ∈ H
    let B := S.filter fun y => y ∉ H
    have live : A.Nonempty := ⟨x,mem_filter.mpr ⟨hx,xh⟩⟩
    have proper : B ⊂ S := ⟨filter_subset _ _,fun h => (mem_filter.mp (h hx)).2 xh⟩
    have pos : 0 < A.card := card_pos.mpr live
    have first := small_gap (ap.subset (show A ⊆ S from filter_subset _ _)) ft n sq off sa sb
    have next := ih B proper (ap.subset proper.1)
    obtain ⟨bound,split⟩ := block_sums S sq ha hb
    change (sums A T).card ≤ H.card at bound
    change (sums A T).card + (sums B T).card ≤ (sums S T).card at split
    have strict : 2*A.card < (sums A T).card := by omega
    have seven : A.card ≤ 7 := by omega
    have rows : A.card + B.card = S.card := card_filter_add_card_filter_not (fun y => y ∈ H)
    omega

end AbelianFour.Stability.Recognition
