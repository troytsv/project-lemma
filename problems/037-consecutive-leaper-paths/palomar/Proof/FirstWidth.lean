module

public import Proof.Rectangle
public import Proof.ShortUpper
public import Proof.Bonus3
public import Proof.Bonus4
public import Proof.Bonus5
public import Proof.Bonus6
public import Proof.Bonus8
public import Proof.Bonus10

@[expose] public section
namespace Thin
variable {r n : ℕ}

theorem bonus (h : six r) : OpenAt r (3*r+1) (3*r+3) (2*(r+1)*(3*r+3)) := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact Bonus3.attained
  · exact Bonus4.attained
  · exact Bonus5.attained
  · exact Bonus6.attained
  · exact Bonus8.attained
  exact Bonus10.attained

def threshold (r : ℕ) := if six r then 3*r+3 else 3*r+4

/-- A threshold for reaching the full path bound, with no larger
exception. Widths strictly below the height are outside this assertion. -/
theorem full_nonsquare (hr : 3≤r) (hn : 3*r+1<n) :
    OpenAt r (3*r+1) n (2*(r+1)*n) ↔ threshold r≤n := by
  unfold threshold
  constructor
  · rintro ⟨f,p⟩
    by_cases h : n=3*r+2
    · have w := miss_one hr h p
      have o : 0<2*(r+1)*n := Nat.mul_pos (by omega) (by omega)
      omega
    by_cases t : n=3*r+3
    · rw [ite_eq_left (require_six hr t p rfl)]
      omega
    split <;> omega
  intro l
  by_cases z : 3*r+4≤n
  · exact (rectangle hr z).1.1
  split at l
  · next h =>
    rw [show n=3*r+3 by omega]
    exact bonus h
  omega

theorem eventual_full (hr : 3≤r) {w : ℕ} :
    (∀ n, w≤n → OpenAt r (3*r+1) n (2*(r+1)*n)) ↔ threshold r≤w := by
  constructor
  · intro f
    have u : 3*r+1<threshold r-1 := by unfold threshold;split <;> omega
    by_contra h
    have l := (full_nonsquare hr u).mp (f _ (by omega))
    omega
  intro e n h
  have : 3*r+1<threshold r := by unfold threshold;split <;> omega
  exact (full_nonsquare hr (by omega)).mpr (by omega)

end Thin
