module

public import Proof.PhysicalTime
public import Proof.OneLess
public import Proof.PairsIn
public import Proof.Paid

@[expose] public section

namespace Thin
open Zebra

/-- The complete list of steps with no path loss at two extra columns. -/
def six (r : ℕ) := r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=8 ∨ r=10
instance (r : ℕ) : Decidable (six r) := by unfold six;infer_instance

namespace Loss
open Fold Crown

theorem price2 {r a : Int} (B : Board r 2 a) :
    (r%2=1 ∧ r≤6) ∨ (r%2=0 ∧ r≤10 ∧ a=0) := by
  have p := B.account.charged
  have := B.hr
  have := B.ha
  unfold count live at p
  simp only [Crown.flip,Bool.false_eq_true,↓reduceIte,Int.sub_zero,Int.zero_add,Int.add_zero] at p
  rcases (show a=0 ∨ a=1 by omega) with rfl|rfl <;>
    rcases (show r%2=0 ∨ r%2=1 by omega) with eq|eq <;>
    simp [show (r+r)%2=0 by omega,eq,yes] at p <;> omega

end Loss

variable {r n m : ℕ} {f : Fin m → Cell (3*r+1) n}

theorem miss_one (hr : 3≤r) (hn : n=3*r+2) (p : IsPath (Leap r) f) :
    m≤2*(r+1)*n-1 := by
  have o := open_bound (m:=m) (n:=n) hr (by omega) ⟨f,p⟩
  by_cases e : m=2*(r+1)*n
  · obtain ⟨_,⟨B⟩⟩ := Loss.sample hr (d:=1) (.inl rfl) (by omega) p e
    exact False.elim B.loss_one
  omega

theorem require_six (hr : 3≤r) (hn : n=3*r+3) (p : IsPath (Leap r) f)
    (big : m=2*(r+1)*n) : six r := by
  obtain ⟨_,⟨B⟩⟩ := Loss.sample hr (d:=2) (.inr rfl) (by omega) p big
  have := Loss.price2 B
  unfold six;omega

/-- With two extra columns and r even, a path saturating the cover
has an odd-column middle jump endpoint in one of the outer intervals. -/
theorem outer_required (hr : 3≤r) (hn : n=3*r+3) (even : r%2=0) (p : IsPath (Leap r) f)
    (big : m=2*(r+1)*n) (k : Fin m) (jump : Middle (f k) ∧ Middle (f (turn k))) :
    ∃ i, (i=k ∨ i=turn k) ∧ (f i).2.val%2=1 ∧
      ((f i).2.val≤r ∨ 2*r+2≤(f i).2.val) := by
  obtain ⟨_,last,_,_,_⟩ := open_shape hr (by omega) p big
  have o : k.val+1<m := Nat.lt_of_le_of_ne (by omega)
    (fun e => last k (.inr e) jump.1)
  have j := p.2 _ _ (turn_val k o)
  by_contra fail
  have free : Loss.Unused 2 f k 1 := by
    intro i ord t l
    apply fail
    refine ⟨i,ord,?_,?_⟩
    · unfold tone at t;unfold Leap Gap at j;unfold Middle at jump
      rcases ord with rfl|rfl <;> omega
    unfold Loss.outer at l
    omega
  obtain ⟨B⟩ := Loss.sample_of_unused hr (d:=2) (.inr rfl) (by omega) p big k jump
    (a:=1) (by decide) free
  have := Loss.price2 B
  omega

end Thin
