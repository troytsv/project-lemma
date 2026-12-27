import Transport

namespace Interval.Eight.Head
noncomputable section

/-- The board starts at B₀. A low attack reads two B segments and the first x C bits. -/
def Low (a : Nat) (P : Board) (x : Nat) : Prop :=
  pop P 0 x%2=1 ∧ pop P (a-7+x) a%2=1 ∧
    ((pop P a (a+x)=0 ∧ ∃ b, b<x ∧ (P b ∧ ∀ j,j<b → ¬P j) ∧ b%2=1) ∨
     (P a ∧ pop P a (a+x)%2=1 ∧ pop P (a-7+x) a=1 ∧ P (a-1)))

/-- High attacks needed when all low tests fail. -/
def High (a : Nat) (P : Board) (b : Nat) : Prop :=
  (∀ j,j<a-15 → (P j ↔ j=b)) ∧
  (∀ j,j<7 → (P (a-7+j) ↔ j=b)) ∧
  pop P (a-15) (a-7)%2=0

def trigger (a : Nat) : Mark := fun P =>
  (∃ x, x<7 ∧ Low a P x) ∨ (∃ b,b<6 ∧ b%2=1 ∧ High a P b)

end
end Interval.Eight.Head
