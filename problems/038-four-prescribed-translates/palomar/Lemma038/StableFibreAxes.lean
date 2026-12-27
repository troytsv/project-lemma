module

public import Lemma038.FourEquality

@[expose] public section

namespace AbelianFour.Stability
open AbelianTriple Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {S : Finset G}

/-- Enumerate the four columns in the order prescribed by the given axes. -/
lemma plane_four (t : G) {a b : G} (pl : Plane a b) :
    Four (square t a b) t (t+a) (t+b) (t+a+b) := by
  have step (x : G) {v : G} (hv : v ≠ 0) : x ≠ x+v :=
    fun f => hv (add_left_cancel (show x+v = x+0 by rw [f.symm, add_zero]))
  have diag : a+b ≠ 0 := fun h => pl.anb (eq_neg_of_add_eq_zero_left h)
  refine ⟨by simp [square], by simp [square], by simp [square], by simp [square],
    step t pl.a0, step t pl.b0, ?_, fun f => pl.ab (add_left_cancel f),
    step (t+a) pl.b0, fun f => step t pl.a0 (add_right_cancel f), ?_⟩
  · rw [add_assoc]
    exact step t diag
  · intro j hj
    simpa only [square, mem_insert, mem_singleton] using hj

/-- Equality forces crosses on these very axes, including vacuously for empty rows. -/
theorem plane_crosses (ap : Free S) (t : G) {a b : G} (pl : Plane a b)
    (eq : (sums S (square t a b)).card = 2*S.card) : Crosses S a b := by
  by_cases ne : S.Nonempty
  · have ft := Fibre.square_free t pl
    have h := plane_four t pl
    obtain ⟨a0,b0,ab,anb,a2,b2⟩ := nondegenerate ft h
    have even : EvenSquare S a b := parity ap ft (Fibre.square_card t pl) eq rfl h
    exact (grid ap ne a0 b0 ab anb a2 b2 even).2
  · intro x hx
    exact (ne ⟨x,hx⟩).elim

lemma plane_min (ap : Free S) (t : G) {a b : G} (pl : Plane a b)
    (eq : (sums S (square t a b)).card = 2*S.card) (ne : S.Nonempty) :
    4 ≤ S.card := by
  obtain ⟨Z,hd,e⟩ := representatives pl (plane_crosses ap t pl eq)
  have pos := card_pos.mpr ne
  rw [← e, crosses_card Z pl hd] at pos ⊢
  omega

end AbelianFour.Stability
