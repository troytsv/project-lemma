import StableFibreAxes
import FourLiteral

namespace AbelianFour.Stability.Boundary
open AbelianTriple AbelianFour.Literal

theorem rows_plane :
    Plane ((0,1) : Point) (1,0) ∧ rows = square (0,0) (0,1) (1,0) := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_⟩ <;> decide +kernel

/-- The same four rows with the diagonal shift square attain equality. -/
theorem diagonal_control :
    Plane ((1,2) : Point) (2,2) ∧ shifts = square (0,0) (1,2) (2,2) ∧
    Free rows ∧ Free shifts ∧ rows.card = 4 ∧ shifts.card = 4 ∧
    (sums rows shifts).card = 8 ∧ (sums rows shifts).card = 2 * rows.card := by
  obtain ⟨ap,ft,n,m,_,sz,eq⟩ := eight_sums
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,ap,ft,n,m,sz,eq⟩ <;> decide +kernel

/-- For the original shift square the excess is one, but all four rows must go. -/
theorem square_fault :
    Free rows ∧ rows.card = 4 ∧ (sums rows rows).card = 9 ∧
    (sums rows rows).card - 2 * rows.card = 1 ∧
    ∀ R : Finset Point, R ⊆ rows → ((sums R rows).card = 2 * R.card ↔ R = ∅) := by
  obtain ⟨ap,n,_,sz,bad⟩ := nine_sums
  refine ⟨ap,n,sz,by omega,?_⟩
  intro R sub
  constructor
  · intro eq
    by_cases ne : R.Nonempty
    · have lb : 4 ≤ R.card := plane_min (ap.subset sub) (0,0) rows_plane.1
        (by rw [← rows_plane.2]; exact eq) ne
      have full : R = rows := Finset.eq_of_subset_of_card_le sub (n.le.trans lb)
      rw [full] at eq
      exact (bad eq).elim
    · exact Finset.eq_empty_of_forall_notMem (fun x hx => ne ⟨x,hx⟩)
  · rintro rfl
    decide +kernel

/-- This refutes every smaller natural coefficient in the deletion bound. -/
theorem coefficient_sharp (C : ℕ) (hc : C < 4) :
    ¬ ∃ R : Finset Point, R ⊆ rows ∧
      rows.card - R.card ≤ C * ((sums rows rows).card - 2 * rows.card) ∧
      (sums R rows).card = 2 * R.card := by
  rintro ⟨R,sub,bound,eq⟩
  obtain ⟨_,n,_,excess,hiff⟩ := square_fault
  rw [(hiff R sub).mp eq, Finset.card_empty, excess, Nat.mul_one, n] at bound
  omega

end AbelianFour.Stability.Boundary
