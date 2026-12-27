module

public import Lemma038.StableFirst

@[expose] public section

namespace AbelianFour.Stability.Recognition
open AbelianTriple

/-- One type A charge already rules out a fork charge at the missing shift.
In the coincident midpoint case for D, its top row would be the missing row. -/
lemma first_alone {G : Type*} [AddCommGroup G] {S T : Finset G} {y s a b c : G}
    (ap : Free S) (ft : Free T) (hy : y ∈ S) (h : Four T s a b c)
    (m : First S y (a-s) (b-s) (c-s)) : ¬ V S T y s c := by
  intro w
  have blocked : y+(c-s)-(a-s)-(a-s) ∉ S := fun rev =>
    Rows.forbidden ap rev hy (far ft (Fund.last h.swap).swap y) m.roof (by abel)
  rcases w.either (Fund.last h).swap with e|e
  · rcases e with A|E
    · exact m.absent A.left
    rcases E.cases with ⟨B,_⟩|D
    · exact blocked B.below
    have eq := (ap _ m.right _ D.row _ D.left (by abel)).1
    have step : (c-s)-(a-s) = b-s := by
      apply add_left_cancel (a := y)
      rw [← add_sub_assoc]
      exact eq.symm
    apply m.absent
    have top : y+(c-s)+(c-s)+(c-s)-(a-s)-(a-s)-(b-s)-(b-s) = y+(c-s) := by
      calc
        y+(c-s)+(c-s)+(c-s)-(a-s)-(a-s)-(b-s)-(b-s) =
            y+(c-s)+((c-s)-(a-s))+((c-s)-(a-s))-(b-s)-(b-s) := by abel
        _ = y+(c-s) := by rw [step]; abel
    rw [← top]
    exact D.top
  · rcases e with A|E
    · exact m.absent A.left
    rcases E.cases with ⟨B,_⟩|D
    · have eq := (ap _ m.roof _ B.right _ B.top (by abel)).1
      have diag : a+b = c+c := by
        apply add_left_cancel (a := y+a-b-c-s)
        calc
          y+a-b-c-s+(a+b) = y+(a-s)+(a-s)-(c-s) := by abel
          _ = y+(c-s)-(b-s)+(a-s) := eq
          _ = y+a-b-c-s+(c+c) := by abel
      exact h.bd (ft _ h.hb _ h.hd _ h.hc diag).1
    · exact blocked D.right

end AbelianFour.Stability.Recognition
