import PencilRows

namespace CoverForty.PencilRows
open Finset

def wordMarginal (W : Finset Word) (i : Fin 4) (a : Fin 3) : ℕ :=
  (W.filter fun w => w i = a).card

def wordJoint (W : Finset Word) (i j : Fin 4) (a b : Fin 3) : ℕ :=
  (W.filter fun w => w i = a ∧ w j = b).card

/-- The equality case of the degree-two bound fixes each joint count from its marginals. -/
def NineMarginalEquality (W : Finset Word) : Prop :=
  ∀ i j : Fin 4, i ≠ j → ∀ a b : Fin 3,
    3 * (wordJoint W i j a b : ℤ) = (wordMarginal W i a : ℤ) + (wordMarginal W j b : ℤ) - 3

theorem wordMarginal_sum (W : Finset Word) (i : Fin 4) :
    ∑ a : Fin 3, wordMarginal W i a = W.card := by
  simpa [wordMarginal] using
    sum_card_fiberwise_eq_card_filter W (univ : Finset (Fin 3)) (fun w => w i)

theorem nine_marginal_mod_three {W : Finset Word} (equal : NineMarginalEquality W)
    (i : Fin 4) (a : Fin 3) : wordMarginal W i a % 3 = 0 := by
  obtain ⟨j,k,ij,ik,jk⟩ :=
    (by decide +kernel : ∀ i : Fin 4, ∃ j k : Fin 4, i ≠ j ∧ i ≠ k ∧ j ≠ k) i
  have p := equal i j ij a 0
  have q := equal i k ik a 0
  have r := equal j k jk 0 0
  omega

theorem nine_no_two_missing {W : Finset Word} (equal : NineMarginalEquality W)
    {i j : Fin 4} (different : i ≠ j) {a b : Fin 3}
    (missing_i : wordMarginal W i a = 0) (missing_j : wordMarginal W j b = 0) : False := by
  have counts := equal i j different a b
  omega

private theorem missing_of_six {W : Finset Word} (size : W.card = 9)
    (equal : NineMarginalEquality W) {i : Fin 4} {a : Fin 3}
    (six : wordMarginal W i a = 6) : ∃ z : Fin 3, wordMarginal W i z = 0 := by
  obtain ⟨b,c,ab,ac,bc⟩ :=
    (by decide +kernel : ∀ a : Fin 3, ∃ b c : Fin 3, a ≠ b ∧ a ≠ c ∧ b ≠ c) a
  have all_symbols : (univ : Finset (Fin 3)) = {a,b,c} := by
    symm
    apply eq_of_subset_of_card_le (subset_univ _)
    simp [ab,ac,bc]
  have mass := wordMarginal_sum W i
  rw [all_symbols, sum_insert (by simp [ab,ac]), sum_insert (by simp [bc]), sum_singleton, size] at mass
  have bm := nine_marginal_mod_three equal i b
  have cm := nine_marginal_mod_three equal i c
  by_cases bz : wordMarginal W i b = 0
  · exact ⟨b,bz⟩
  · exact ⟨c,by omega⟩

/-- In the nine-word equality case, two symbols on different columns do not cover the words. -/
theorem nine_no_cross_cover {W : Finset Word} (size : W.card = 9)
    (equal : NineMarginalEquality W) (light : ∀ i a, wordMarginal W i a ≤ 7)
    {i j : Fin 4} (ne : i ≠ j) (a b : Fin 3)
    (cover : ∀ w ∈ W, w i = a ∨ w j = b) : False := by
  let A := W.filter fun w => w i = a
  let B := W.filter fun w => w j = b
  have union : A ∪ B = W := by
    ext w
    simp only [A,B,mem_union,mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun h =>
      (cover w h).elim (fun e => Or.inl ⟨h,e⟩) (fun e => Or.inr ⟨h,e⟩)⟩
  have inter : A ∩ B = W.filter (fun w => w i = a ∧ w j = b) := by
    ext w
    simp [A,B]
    tauto
  have counts := card_union_add_card_inter A B
  rw [union,inter,size] at counts
  change 9 + wordJoint W i j a b = wordMarginal W i a + wordMarginal W j b at counts
  have eq := equal i j ne a b
  have ai := light i a
  have bj := light j b
  have am := nine_marginal_mod_three equal i a
  have bm := nine_marginal_mod_three equal j b
  obtain ⟨a',ha⟩ := missing_of_six size equal (show wordMarginal W i a = 6 by omega)
  obtain ⟨b',hb⟩ := missing_of_six size equal (show wordMarginal W j b = 6 by omega)
  exact nine_no_two_missing equal ne ha hb

#print axioms nine_no_two_missing
#print axioms nine_no_cross_cover
end CoverForty.PencilRows
