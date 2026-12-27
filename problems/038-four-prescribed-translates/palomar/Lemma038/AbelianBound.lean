module

public import Lemma038.AbelianCount
public import Mathlib.Algebra.Ring.Int.Defs

@[expose] public section

/-! # Three translates of a finite subset of an abelian group -/
namespace AbelianTriple
open Finset Rows

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
variable {S A T : Finset G} {x i z : G}

lemma mem_sums : z ∈ sums S T ↔ ∃ y ∈ S, ∃ j ∈ T, y + j = z := by
  simp only [sums, mem_image, mem_product, Prod.exists, label]
  constructor
  · rintro ⟨y,j,⟨hy,hj⟩,e⟩
    exact ⟨y,hy,j,hj,e⟩
  · rintro ⟨y,hy,j,hj,e⟩
    exact ⟨y,j,⟨hy,hj⟩,e⟩

lemma sums_mono (s : A ⊆ S) (T : Finset G) : sums A T ⊆ sums S T :=
  image_mono label (product_subset_product s (Subset.refl T))

lemma whole_row (x : G) (T : Finset G) :
    sums {x} T = T.image (x + ·) := by
  ext z
  rw [mem_sums,mem_image]
  simp only [mem_singleton,exists_eq_left]

lemma row_size (x : G) (T : Finset G) :
    (sums {x} T).card = T.card := by
  rw [whole_row, card_image_of_injective _ (show Function.Injective (x + ·)
    from fun _ _ h => add_left_cancel h)]

lemma add_row (x : G) (A T : Finset G) (n : T.card=3) :
    (sums (insert x A) T).card + (sums {x} T ∩ sums A T).card =
      3 + (sums A T).card := by
  have u : sums (insert x A) T = sums {x} T ∪ sums A T := by
    ext z
    simp only [mem_sums,mem_union,mem_insert,mem_singleton]
    constructor
    · rintro ⟨y,h|h,p⟩
      · exact .inl ⟨y,h,p⟩
      · exact .inr ⟨y,h,p⟩
    · rintro (⟨y,h,p⟩|⟨y,h,p⟩)
      · exact ⟨y,.inl h,p⟩
      · exact ⟨y,.inr h,p⟩
  rw [u,card_union_add_card_inter,row_size,n]

lemma shared_iff :
    Shared S T x i ↔ x+i ∈ sums (S.erase x) T := by
  constructor
  · rintro ⟨j,hj,ne,h⟩
    exact mem_sums.mpr ⟨_,mem_erase.mpr ⟨step_ne x ne.symm,h⟩,j,hj,by abel⟩
  · intro h
    obtain ⟨y,hy,j,hj,e⟩ := mem_sums.mp h
    obtain ⟨ne,v⟩ := mem_erase.mp hy
    exact ⟨j,hj,fun h' => ne (add_right_cancel (show y+i=x+i by simpa only [h'] using e)),
      by rwa [offset e.symm]⟩

lemma dense_iff :
    Dense S T ↔ ∀ x ∈ S, 1 < (sums {x} T ∩ sums (S.erase x) T).card := by
  constructor
  · intro d y hy
    obtain ⟨i,hi,_,u⟩ := d y hy 0
    obtain ⟨j,hj,ne,v⟩ := d y hy i
    refine one_lt_card.mpr ⟨y+j,mem_inter.mpr ⟨?_,shared_iff.mp v⟩,
      y+i,mem_inter.mpr ⟨?_,shared_iff.mp u⟩,fun h => ne (add_left_cancel h)⟩
    · exact mem_sums.mpr ⟨y,mem_singleton_self _,j,hj,rfl⟩
    · exact mem_sums.mpr ⟨y,mem_singleton_self _,i,hi,rfl⟩
  · intro h y hy k
    obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (h y hy)
    obtain ⟨ua,va⟩ := mem_inter.mp ha
    obtain ⟨ub,vb⟩ := mem_inter.mp hb
    rw [whole_row] at ua ub
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ua
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ub
    by_cases e : i = k
    · subst k
      exact ⟨j,hj,fun e' => ab (by rw [e']),shared_iff.mpr vb⟩
    · exact ⟨i,hi,e,shared_iff.mpr va⟩

lemma leaf_gain (n : T.card=3) (hx : x ∈ S)
    (h : (sums {x} T ∩ sums (S.erase x) T).card ≤ 1) :
    2 + (sums (S.erase x) T).card ≤ (sums S T).card := by
  have := add_row x (S.erase x) T n
  rw [insert_erase hx] at this
  omega

/-- Three prescribed translates double a progression-free set in any
additive abelian group, provided the triple of shifts is progression-free. -/
theorem sum_bound (S T : Finset G) (ap : Free S) (f : Free T) (n : T.card = 3) :
    2 * S.card ≤ (sums S T).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases d : Dense S T
    · exact (dense_count ap f n d).ge
    rw [dense_iff] at d
    push Not at d
    obtain ⟨x,hx,h⟩ := d
    have := ih (S.erase x) (erase_ssubset hx) (ap.subset (erase_subset _ _))
    have gain := leaf_gain n hx h
    have len := card_erase_add_one hx
    omega

lemma free_integers (A : Finset ℤ) : Free A ↔
    ∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, i+k=2*j → i=j := by
  constructor
  · intro h i hi j hj k hk e
    exact (h i hi j hj k hk (by omega)).1
  · intro h i hi j hj k hk e
    have ij := h i hi j hj k hk (by omega)
    exact ⟨ij,by omega⟩

/-- Literal specialization to the existing integer specification. -/
theorem integer_sum (S T : Finset ℤ)
    (ap : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i+k=2*j → i=j)
    (f : ∀ i ∈ T, ∀ j ∈ T, ∀ k ∈ T, i+k=2*j → i=j)
    (n : T.card=3) : 2*S.card ≤ ((S ×ˢ T).image fun xy => xy.1+xy.2).card :=
  sum_bound S T ((free_integers S).mpr ap) ((free_integers T).mpr f) n

end AbelianTriple
