module

public import Lemma038.FourEquality

@[expose] public section

namespace AbelianFour.Stability.Five
open AbelianTriple Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {T : Finset G}

def lost (S T : Finset G) (z : G) : ℕ :=
  if z ∈ sums S T then 0 else 1

def once (S T : Finset G) (z : G) : ℕ :=
  ∑ j ∈ T, lost S (T.erase j) z

lemma erase_cols (S T : Finset G) (i z : G) :
    columns S (T.erase i) z = (columns S T z).erase i := by
  ext j
  simp only [mem_columns, mem_erase, and_assoc]

/-- With four shifts, a singleton column is lost upon its own deletion.
If the sum was absent already, all four deletions miss it. -/
lemma four_loss (n : T.card = 4) (S : Finset G) (z : G) :
    2 ≤ (columns S T z).card + once S T z := by
  have miss (i : G) (h : (columns S T z).erase i = ∅) :
      lost S (T.erase i) z = 1 := by
    unfold lost
    apply ite_eq_right
    intro hz
    obtain ⟨x, hx, j, hj, eq⟩ := mem_sums.mp hz
    have col : j ∈ columns S (T.erase i) z :=
      mem_columns.mpr ⟨hj, by rwa [sub_eq_iff_eq_add.mpr eq.symm]⟩
    rw [erase_cols, h] at col
    simp at col
  have hcases : (columns S T z).card = 0 ∨ (columns S T z).card = 1 ∨
      2 ≤ (columns S T z).card := by omega
  rcases hcases with h | h | h
  · have hall : once S T z = T.card * 1 := by
      unfold once
      apply sum_const_nat
      intro i _
      exact miss i (by simp [card_eq_zero.mp h])
    omega
  · obtain ⟨i, he⟩ := card_eq_one.mp h
    have col : i ∈ columns S T z := by simp [he]
    have gone := miss i (by simp [he])
    unfold once
    rw [← add_sum_erase T (fun j => lost S (T.erase j) z) (mem_columns.mp col).1, gone]
    omega
  · omega

end AbelianFour.Stability.Five
