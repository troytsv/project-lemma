import RecSharp

/-! A false positive for an unconditional row filter and the empty
endpoint. Both are evaluated on the original finite sets. -/
namespace AbelianFour.Stability.Recognition
open Finset AbelianTriple

/-- The row 2 has no singleton but has no place in any equality subset.
The failure occurs even over the integers with all differences distinct. -/
theorem filter_alone :
    let S : Finset ℤ := {-88,-7,1,2,102}
    let T : Finset ℤ := {0,1,10,100}
    Free S ∧ Free T ∧ T.card = 4 ∧ squareTest T = false ∧ survivors S T = {2} ∧
    (sums (survivors S T) T).card = 4 ∧ recover S T = ∅ := by
  intro S T
  have f : squareTest T = false := by decide +kernel
  have v : survivors S T = {2} := by decide +kernel
  refine ⟨?_,?_,by decide +kernel,f,v,?_,?_⟩
  · unfold Free
    decide +kernel
  · unfold Free
    decide +kernel
  · rw [v]
    decide +kernel
  · simp only [recover,f,Bool.false_eq_true,↓reduceIte]

theorem empty_board (G : Type*) [AddCommGroup G] [DecidableEq G] (T : Finset G) :
    let S : Finset G := ∅
    (sums S T).card = 2*S.card ∧ 5*(singles S T).card = S.card ∧
    20*((sums S T).card-2*S.card) = S.card ∧ survivors S T = ∅ ∧ recover S T = ∅ ∧
    ¬ ∃ R : Finset G, R ⊆ S ∧ R.Nonempty := by
  intro S
  simp [S,sums,singles,survivors,recover]

end AbelianFour.Stability.Recognition
