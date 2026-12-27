import LowerValue
namespace Twins
open JournalSix Fixed Interval
noncomputable section
variable {a c i k h q d n u t j v w : Nat} {P : Board}


def place (i h : Nat) : Key → Node
  | .row n => ⟨true,n,h⟩
  | .reply n => ⟨false,n,i⟩
  | .one => ⟨true,0,h-2⟩
  | .two => ⟨true,0,h-1⟩
  | .join => ⟨true,1,h-2⟩

variable {x y : Key} {g : Fork} {b : Nat}

theorem Fork.rest (u : g.fits x) :
    (g.move x).fits y → g.fits y := by
  cases x <;> cases y <;> simp [fits,move] at * <;> grind

structure Placed (i h q d b : Nat) (g : Fork) : Prop where
  ok : g.sound
  allow : ∀ x, g.fits x → Inside i h q d (place i h x)
  floor : ∀ x, g.fits x → (place i h x).up=true →
    (place i h x).t<q ∧ b<(place i h x).j
  tips : 0<i ∧ 0<h

theorem Placed.next (s : Placed i h q d b g) (u : g.fits x) :
    Placed i h q d b (g.move x) where
  ok := Fork.after s.ok u
  allow _ v := s.allow _ (Fork.rest u v)
  floor _ v := s.floor _ (Fork.rest u v)
  tips := s.tips

def inner (i h : Nat) (g : Fork) (x : Node) :=
  ∃ z, g.fits z ∧ x=place i h z

theorem Placed.change (s : Placed i h q d b g) (u : g.fits x) (v : g.fits y) :
    (g.move x).fits y ↔ ¬Below q d (place i h x) (place i h y) := by
  have a := s.floor _ u
  have e := s.floor _ v
  have := s.tips
  cases x <;> cases y <;> simp [Fork.fits,Fork.move,place,Below,Node.mk.injEq] at * <;>
    grind

theorem Placed.innerCut (s : Placed i h q d b g) (u : g.fits x) (z) :
    inner i h (g.move x) z ↔ inner i h g z ∧ ¬Below q d (place i h x) z := by
  constructor
  · rintro ⟨w,h,rfl⟩
    have := Fork.rest u h
    exact ⟨⟨_,this,rfl⟩,(s.change u this).mp h⟩
  rintro ⟨⟨w,h,rfl⟩,e⟩
  exact ⟨w,(s.change u h).mpr e,rfl⟩

#print axioms Placed.innerCut

end
end Twins
