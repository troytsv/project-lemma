import EvenStart
namespace EvenBase
open Interval
noncomputable section
variable {a c k d i j r t x y z n : Nat} {P Q : Board}

def X (a k : Nat) := 2*a+k
def Y (a : Nat) := 3*a
def Z (a t : Nat) := 3*a+t-1
def strip (a c t y : Nat) := 4*a+t+1-c≤y ∧ y<4*a+t
def reserve (a k t y : Nat) :=
  y=X a k ∨ y=Y a ∨ (t+1=k ∧ y=Z a t)

/-- The only variable places below the tips are X, Y and
    (for t=k-1 alone) Z. t=k denotes the attack at X itself. -/
structure Core (a c k d t : Nat) (P : Board) : Prop where
  front : openRow a c P
  range : d≤t ∧ t≤k
  form : t=k ∨ t%2=1
  row : ∀ y, 2*a≤y → y<3*a →
    (P y ↔ y≠2*a+t ∧ (y≠2*a+k ∨ P y))
  next : ∀ y, 3*a≤y → y<3*a+k →
    (P y ↔ y<3*a+t ∧ (y≠3*a ∨ P y) ∧ (t+1≠k ∨ y+1≠3*a+t ∨ P y))
  above : ∀ y, 3*a+k≤y → P y → strip a c t y

theorem Core.smooth (g : Grid a c k d) (s : Core a c k d t P) : Smooth a k c P := by
  have := g.row; have := g.left; have := g.four; have := g.wide
  have := g.even; have := g.par; have := s.range; have := s.form
  constructor <;> intros <;> apply (s.row _ (by omega) (by omega)).mpr <;> omega

theorem Core.full (s : Core a c k d t P)
    (l : 3*a<x) (h : x<3*a+t) (z : t+1=k → x+1≠3*a+t) : P x := by
  have := s.range
  apply (s.next _ (by omega) (by omega)).mpr
  by_cases u : t+1=k
  · have := z u; omega
  omega

theorem Core.lower (s : Core a c k d t P) (l : 3*a<x) (h : x<3*a+k)
    (z : t+1=k → x+1≠3*a+t) : P x ↔ x<3*a+t := by
  rw [s.next _ (by omega) h]
  by_cases u : t+1=k
  · have := z u; omega
  omega

theorem Core.preLo (g : Grid a c k d) (s : Core a c k d t P) (u : i≤t) :
    pre a P i=i := by
  have := s.range; have := g.four; have := g.row
  unfold pre
  rw [popfull (by intro y l h; exact (s.row _ l (by omega)).mpr (by omega))]
  omega

theorem Core.preHi (g : Grid a c k d) (s : Core a c k d t P) (u : t<i) (b : i≤k) :
    pre a P i + 1=i := by
  have := g.row; have := g.four
  have e := noOne (l:=2*a) (u:=2*a+i) (x:=2*a+t) (P:=P) (by omega) (by omega) (by
    intro z m n
    rw [s.row _ m (by omega)]
    omega)
  unfold pre; omega

theorem Core.quiet (g : Grid a c k d) (s : Core a c k d t P) : ¬early a c P := by
  have := g.row; have := g.left; have := g.four; have := g.wide
  have := g.even; have := g.par; have := s.range; have := s.form
  rw [earlyTest g s.front (Core.smooth g s)]
  rintro ⟨i,l,h,v,w⟩
  unfold win at w
  by_cases u : i≤t
  · rw [Core.preLo g s u] at v
    rw [popfull (by
      intro z r j
      apply Core.full s (by omega) (by omega)
      intro e; omega)] at w
    omega
  have e := Core.preHi g s (by omega) h
  rw [truncate (v:=3*a+t) (by
    intro z r j; apply s.lower (by omega) (by omega); intro e; omega)] at w
  omega

end
end EvenBase
