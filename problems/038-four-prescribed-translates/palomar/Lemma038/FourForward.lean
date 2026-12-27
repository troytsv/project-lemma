module

public import Lemma038.FourRectangle
public import Lemma038.FourGrid

@[expose] public section

/-! Counting the columns at x+t+a+b converts exact multiplicity into even square parity. -/
namespace AbelianFour
open AbelianTriple Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {S T : Finset G}

private lemma add_column {i : G} (z : G) (hi : i ∉ T) :
    (columns S (insert i T) z).card =
      (if z-i ∈ S then 1 else 0) + (columns S T z).card := by
  unfold columns
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (fun h => hi (mem_filter.mp h).1), Nat.add_comm]
  · simp

theorem parity {t a b : G} (ap : Free S) (ft : Free T) (n : T.card=4)
    (eq : (sums S T).card=2*S.card) (sq : T = square t a b)
    (h : Four T t (t+a) (t+b) (t+a+b)) : EvenSquare S a b := by
  intro x
  let z := x+t+a+b
  have value : (columns S T z).card = 0 ∨ (columns S T z).card = 2 := by
    by_cases hz : z ∈ sums S T
    · exact Or.inr (twice ap ft n eq hz)
    · left
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨hj,hr⟩ := mem_columns.mp hj
      exact hz (mem_sums.mpr ⟨_,hr,j,hj,sub_add_cancel _ _⟩)
  have count : (columns S T z).card = (if x+a+b ∈ S then 1 else 0) +
      ((if x+b ∈ S then 1 else 0) + ((if x+a ∈ S then 1 else 0) +
        ((if x ∈ S then 1 else 0) + 0))) := by
    rw [sq,square, add_column _ (by simp [h.ab,h.ac,h.ad]),
        add_column _ (by simp [h.bc,h.bd]), add_column _ (by simp [h.cd])]
    rw [← insert_empty_eq (t+a+b), add_column _ (notMem_empty _)]
    rw [show z-t=x+a+b by unfold z; abel, show z-(t+a)=x+b by unfold z; abel,
      show z-(t+b)=x+a by unfold z; abel, show z-(t+a+b)=x by unfold z; abel]
    simp [columns]
  rw [count] at value
  by_cases p : x ∈ S <;> by_cases q : x+a ∈ S <;> by_cases r : x+b ∈ S <;>
    by_cases s : x+a+b ∈ S <;> simp [p,q,r,s] at value ⊢

theorem forward (ap : Free S) (ft : Free T) (ne : S.Nonempty) (n : T.card = 4)
    (eq : (sums S T).card = 2*S.card) :
    ∃ t a b, T = square t a b ∧ Plane a b ∧ Crosses S a b := by
  obtain ⟨t,a,b,sq,h⟩ := rectangle ap ft ne n eq
  obtain ⟨a0,b0,ab,anb,a2,b2⟩ := nondegenerate ft h
  exact ⟨t,a,b,sq,grid ap ne a0 b0 ab anb a2 b2 (parity ap ft n eq sq h)⟩

end AbelianFour
