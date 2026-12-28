module

public import Lemma039.LiteralGrid
public import Lemma039.Independent

@[expose] public section

open Finset

namespace LatinGrid

/-- Literal starts and slopes. Checked by kernel computation independently of the pair proof. -/
def countAt (m j l x y : ℕ) : ℕ :=
  #{p ∈ range m ×ˢ range m | (p.1+j*p.2)%m=x ∧ (p.1+l*p.2)%m=y}

theorem single : countAt 1 7 5 0 0 = 1 := by decide
theorem repeated : countAt 4 2 2 1 1 = 4 ∧ countAt 4 2 2 1 3 = 0 := by decide
theorem composite : countAt 6 0 2 1 3 = 2 ∧ countAt 6 0 2 1 4 = 0 ∧
    countAt 6 2 0 1 3 = 2 ∧ countAt 6 0 1 1 4 = 1 := by decide

/-- Singleton indicators for the residue 0 in row 0 and residue y in row 2. -/
def tally (slopes : Finset ℕ) (y : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let P := range 4 ×ˢ slopes
  let A := P.filter (fun p => p.1 = 0)
  let B := P.filter (fun p => (p.1 + 2*p.2)%4 = y)
  (#(A ∩ B),#A,#B,#P)

def atFour (slopes : Finset ℕ) (y : ℕ) : ℚ :=
  let (ab,a,b,n) := tally slopes y
  (ab : ℚ) / n - (a / (n : ℚ)) * (b / (n : ℚ))

theorem sign_flip :
    let U := (range 4).filter (fun v => v.Coprime 4)
    atFour (range 4) 0 = 1/16 ∧ atFour U 0 = -1/16 ∧
    atFour (range 4) 2 = 1/16 ∧ atFour U 2 = 3/16 := by
  let U := (range 4).filter (fun v => v.Coprime 4)
  have h₀ : tally (range 4) 0 = (2,4,4,16) := by decide
  have h₁ : tally U 0 = (0,2,2,8) := by decide
  have h₂ : tally (range 4) 2 = (2,4,4,16) := by decide
  have h₃ : tally U 2 = (2,2,2,8) := by decide
  change atFour (range 4) 0 = 1/16 ∧ atFour U 0 = -1/16 ∧
    atFour (range 4) 2 = 1/16 ∧ atFour U 2 = 3/16
  norm_num [atFour,h₀,h₁,h₂,h₃]

end LatinGrid

