import DuoPassNext
import CoastPassCenter
namespace Screen.DuoPass
open Interval Layers
noncomputable section
variable {a c r m i b j x y : Nat} {P Q W : Board}

open Current.Wide.Arch

def hold (a c : Nat) (P : Board) := Front a c (Physical.Board a c) (4*a+1) P
def windows (a m x : Nat) := (3*a<x ∧ x≤3*a+m) ∨ (4*a-m≤x ∧ x≤4*a)

def fixed (a c : Nat) (P : Board) (f : Nat → Nat) : Prop :=
  ∀ x, 4*a<x → P x → cut a c P x (f x) ∧
    ∀ y, duo a c P x (f x) y → y<6*a

/-- All the queries here have height strictly below 6a. -/
structure Lower (a c m : Nat) (P : Board) (f : Nat → Nat) : Prop where
  exits : ∀ x, windows a m x → ¬Loss a c off (clip (6*a) (cut a c P x))
  returns : ∀ x, 4*a<x → P x → (∀ y, duo a c P x (f x) y → y<6*a) →
    Loss a c off (clip (6*a) (duo a c P x (f x)))

theorem dropClip (w : ∀ y, P y → y<b) : clip b P=P := by
  funext y; apply propext; exact ⟨And.left,fun u => ⟨u,w _ u⟩⟩

theorem through (s : Params a c r m) (h : 6≤m) (f : hold a c P)
    {g : Nat → Nat} (e : Lower a c m P g) (v : x≤4*a) : ¬goodAt a c off P x := by
  have := s.cm; have := s.length; have := s.away; have := s.even; have := s.em
  have size : Size a c (a-c) m := ⟨by omega,by omega,h,by omega,by omega⟩
  have t := frontRoom size.region (by omega) f
  by_cases u : x≤3*a
  · exact CoastPass.initial size s.em t (by omega) u
  by_cases k : windows a m x
  · intro z
    exact e.exits x k (by rw [dropClip (by intro y p; have := p.2; unfold D at this; omega)]; exact z.2)
  unfold windows at k
  have o := CoastPass.center size s.em t (by omega) (j:=x-3*a) (by omega) (by omega)
  rw [show 3*a+(x-3*a)=x by omega] at o
  exact o.reject

theorem solve (s : Params a c r m) (h : 6≤m) (p : hold a c P)
    {g : Nat → Nat} (e : Lower a c m P g)
    (q : ∀ x, 4*a<x → P x → cut a c P x (g x) ∧
      ((∀ y, duo a c P x (g x) y → y<6*a) ∨ Loss a c off (duo a c P x (g x)))) :
    Loss a c off P := by
  apply recursion.mpr
  refine ⟨fun h => h,?_⟩
  rintro ⟨x,t⟩
  by_cases u : x≤4*a
  · exact through s h p e u t
  obtain ⟨v,k⟩ := q x (by omega) t.1
  refine (recursion.mp t.2).2 ⟨g x,v,?_⟩
  rcases k with w|w
  · have y := e.returns x (by omega) t.1 w
    rwa [dropClip w] at y
  exact w

theorem solveFixed (s : Params a c r m) (h : 6≤m) (p : hold a c P)
    {g : Nat → Nat} (e : Lower a c m P g) (q : fixed a c P g) :
    Loss a c off P := by
  apply solve s h p e
  intro x v w
  exact ⟨(q _ v w).1,.inl (q _ v w).2⟩

#print axioms solveFixed

end
end Screen.DuoPass

