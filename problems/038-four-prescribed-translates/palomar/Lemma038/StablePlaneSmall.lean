module

public import Lemma038.StablePlaneBox

@[expose] public section

/-!
# Short axes

For two short cycles each invariant block costs at least one unit of
excess by the equality theorem. The size bound 16 already suffices.
-/

namespace AbelianFour.Stability
open AbelianTriple Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {S T H : Finset G} {a b t : G}

private lemma strict_excess (ap : Free S) (ft : Free T) (ne : S.Nonempty) (n : T.card = 4)
    (off : ¬ ∃ t a b, T = square t a b ∧ Plane a b) : 2*S.card < (sums S T).card := by
  obtain ⟨i,hi,j,hj,k,hk,ij,ik,jk⟩ := two_lt_card.mp (show 2 < T.card by omega)
  let A : Finset G := {i,j,k}
  have sub : A ⊆ T := by simp [A,insert_subset_iff,hi,hj,hk]
  have three : A.card = 3 := card_eq_three.mpr ⟨i,j,k,ij,ik,jk,rfl⟩
  have mono : sums S A ⊆ sums S T := image_mono label (product_subset_product (Subset.refl S) sub)
  have low := (AbelianTriple.sum_bound S A ap (ft.subset sub) three).trans (card_le_card mono)
  by_contra! h
  obtain ⟨t,a,b,sq,plane,_⟩ := forward ap ft ne n (le_antisymm h low)
  exact off ⟨t,a,b,sq,plane⟩

/-- Membership in the block is recovered from a sum by subtracting the
fixed origin of the shifts. Hence the two pieces give disjoint sums. -/
private lemma split_sums (S : Finset G) (sq : T = square t a b)
    (ha : ∀ y, y+a ∈ H ↔ y ∈ H) (hb : ∀ y, y+b ∈ H ↔ y ∈ H) :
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

theorem small_gap (ap : Free S) (ft : Free T) (n : T.card = 4)
    (sq : T = square t a b) (off : ¬ ∃ t a b, T = square t a b ∧ Plane a b)
    (sa : a+a+a = 0 ∨ a+a+a+a = 0) (sb : b+b+b = 0 ∨ b+b+b+b = 0) :
    S.card ≤ 16 * ((sums S T).card - 2 * S.card) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases emp : S = ∅
    · simp [emp]
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr emp
    obtain ⟨H,xh,cap,ha,hb⟩ := box x a b sa sb
    let A := S.filter fun y => y ∈ H
    let B := S.filter fun y => y ∉ H
    have live : A.Nonempty := ⟨x,mem_filter.mpr ⟨hx,xh⟩⟩
    have bound : A.card ≤ 16 :=
      (card_le_card (show A ⊆ H from fun _ hy => (mem_filter.mp hy).2)).trans cap
    have proper : B ⊂ S := ⟨filter_subset _ _,fun h => (mem_filter.mp (h hx)).2 xh⟩
    have first := strict_excess (ap.subset (show A ⊆ S from filter_subset _ _)) ft live n off
    have next := ih B proper (ap.subset proper.1)
    have split : (sums A T).card + (sums B T).card ≤ (sums S T).card :=
      split_sums S sq ha hb
    have rows : A.card + B.card = S.card := card_filter_add_card_filter_not (fun y => y ∈ H)
    omega

end AbelianFour.Stability
