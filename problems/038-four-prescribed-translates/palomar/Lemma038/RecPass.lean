module

public import Lemma038.RecBox
public import Lemma038.RecBalance

@[expose] public section

/-! The filter uses multiplicities in the original board only.
Neither an iteration nor a choice of square coordinates occurs in it. -/
namespace AbelianFour.Stability.Recognition
open Finset AbelianTriple
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {S T : Finset G} {x : G}

/-- These are exactly the sums with one ordered representation. -/
def singles (S T : Finset G) : Finset G :=
  (sums S T).filter fun z => ((S ×ˢ T).filter fun p => p.1+p.2=z).card = 1

lemma singles_eq (S T : Finset G) : singles S T = layer S T 1 := by
  unfold layer singles
  simp only [col_card,label]

/-- Compute the original singleton set once, then test each row against it. -/
def survivors (S T : Finset G) : Finset G :=
  let ones := layer S T 1
  S.filter fun x => ∀ i ∈ T, x+i ∉ ones

lemma mem_survivors : x ∈ survivors S T ↔ x ∈ S ∧ ∀ i ∈ T, x+i ∉ singles S T := by
  rw [singles_eq]
  exact mem_filter

lemma keep_full (hx : x ∈ S) : x ∈ survivors S T ↔ Full S T x := by
  rw [mem_survivors,singles_eq]
  constructor
  · intro h i hi
    by_contra miss
    apply h.2 i hi
    apply live_output (by decide)
    apply card_eq_one.mpr
    refine ⟨i,?_⟩
    ext j
    simp only [mem_columns,mem_singleton]
    constructor
    · rintro ⟨hj,hr⟩
      by_contra ne
      exact miss ⟨j,hj,Ne.symm ne,by rwa [← add_sub_assoc]⟩
    · rintro rfl
      exact ⟨hi,by rwa [add_sub_cancel_right]⟩
  · refine fun full => ⟨hx,?_⟩
    intro i hi hz
    obtain ⟨j,hj,ne,row⟩ := full i hi
    have ci : i ∈ columns S T (x+i) := mem_columns.mpr ⟨hi,by rwa [add_sub_cancel_right]⟩
    have cj : j ∈ columns S T (x+i) := mem_columns.mpr ⟨hj,by rwa [add_sub_assoc]⟩
    exact ne (card_le_one.mp (le_of_eq (mem_filter.mp hz).2) i ci j cj)

/-- Each discarded row owns at least one original singleton. This estimate
alone does not require either progression hypothesis or a fixed size. -/
theorem loss (S T : Finset G) : S.card - (survivors S T).card ≤ (singles S T).card := by
  let rows (z : G) := (columns S T z).image (fun i => z-i)
  have small (z : G) (hz : z ∈ singles S T) : (rows z).card ≤ 1 := by
    rw [singles_eq] at hz
    exact card_image_le.trans (le_of_eq (mem_filter.mp hz).2)
  have cover : S \ survivors S T ⊆ (singles S T).biUnion rows := by
    intro x hx
    obtain ⟨mem,miss⟩ := mem_sdiff.mp hx
    by_contra bad
    apply miss
    refine mem_survivors.mpr ⟨mem,?_⟩
    intro i hi hz
    have ci : i ∈ columns S T (x+i) := mem_columns.mpr ⟨hi,by rwa [add_sub_cancel_right]⟩
    exact bad (mem_biUnion.mpr ⟨x+i,hz,mem_image.mpr ⟨i,ci,add_sub_cancel_right _ _⟩⟩)
  have sub : survivors S T ⊆ S := filter_subset _ _
  have price := (card_le_card cover).trans (cover_card _ rows 1 small)
  rwa [card_sdiff_of_subset sub,Nat.mul_one] at price

/-- No row contained in any equality subset is discarded. -/
theorem include_eq (ap : Free S) (ft : Free T) (n : 4 ≤ T.card)
    (U : Finset G) (sub : U ⊆ S) (eq : (sums U T).card = 2*U.card) : U ⊆ survivors S T := by
  intro x hx
  rw [mem_survivors,singles_eq]
  refine ⟨sub hx,?_⟩
  intro i hi hz
  have big := two_missing (ap.subset sub) ft eq (mem_sums.mpr ⟨x,hx,i,hi,rfl⟩)
  have mono : columns U T (x+i) ⊆ columns S T (x+i) := by
    intro j hj
    obtain ⟨mem,row⟩ := mem_columns.mp hj
    exact mem_columns.mpr ⟨mem,sub row⟩
  have h := big.trans (card_le_card mono)
  rw [(mem_filter.mp hz).2] at h
  omega

theorem pass_eq (ap : Free S) (t a b : G) (pl : Plane a b) :
    survivors S (square t a b) = wholeCrosses S a b := by
  apply Subset.antisymm
  · intro x hx
    have mem := (mem_survivors.mp hx).1
    exact full_cross ap pl mem ((keep_full mem).mp hx)
  · obtain ⟨sub,_,eq,_⟩ := canonical ap t pl
    exact include_eq ap (Fibre.square_free t pl) (Fibre.square_card t pl).ge _ sub eq

end AbelianFour.Stability.Recognition
