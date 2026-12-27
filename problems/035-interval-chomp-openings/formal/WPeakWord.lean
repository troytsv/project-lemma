import WPeakCore
import WPass
namespace Current.Wide.Peak
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m : Nat} {P Q : Pos} {l : List Ink}

structure Size (a p n g : Nat) : Prop where
  start : 4≤p
  wide : 4*p+14≤a
  left : n+3*p+4=a
  upper : g=n+p+1

def target (a p : Nat) := cut a (p+4) (EvenCut.freeGame a (p+4)) (a+p-1)

def canvas (a p n x : Nat) :=
  x<p+n ∨ (a-3≤x ∧ x<2*a+p-1) ∨ (3*a-4≤x ∧ x<3*a+p-1)

theorem below (s : Size a p n g) :
    within a (p+4) (canvas a p n) (target a p) := by
  have := s.start;have := s.wide;have := s.left
  constructor
  · unfold canvas target cut EvenCut.freeGame hole D;omega
  intro x y f h d
  unfold canvas at f
  unfold target cut EvenCut.freeGame hole D at h ⊢;unfold D at d;omega

/-- L and U run four places ahead of X. This puts the final E erased by L,
    and the final V erased by U, in the column of the move. -/
def fixed (a p : Nat) : List Ink :=
  [⟨tagT,3*a-4,true⟩,⟨tagR,p,true⟩,⟨tagU,a+p,true⟩,
   ⟨tagA,a-3,true⟩,⟨tagE,2*a-3,true⟩,⟨tagT,3*a-3,true⟩,⟨tagR,p+1,true⟩,⟨tagU,a+p+1,true⟩,
   ⟨tagB,a-2,true⟩,⟨tagE,2*a-2,true⟩,⟨tagT,3*a-2,true⟩,⟨tagR,p+2,true⟩,⟨tagU,a+p+2,true⟩,
   ⟨tagC,a-1,true⟩,⟨tagE,2*a-1,true⟩,⟨tagT,3*a-1,true⟩,⟨tagR,p+3,true⟩,⟨tagU,a+p+3,true⟩]

def tile (a p i : Nat) : List Ink :=
  [⟨tagX,i,true⟩,⟨tagF,2*a-p-3+i,true⟩,⟨tagW,a+i,true⟩,⟨tagE,2*a+i,true⟩,
   ⟨tagT,3*a+i,true⟩,⟨tagR,p+(i+4),true⟩,⟨tagU,a+p+(i+4),true⟩]
def band (a p i : Nat) : Nat → List Ink
 | 0 => []
 | k+1 => tile a p i ++ band a p (i+1) k

def endcap (a p : Nat) : List Ink :=
  [⟨tagX,p-1,true⟩,⟨tagF,2*a-p-3+(p-1),true⟩,⟨tagZ,a+p-1,false⟩]
def ru (a p i : Nat) : List Ink :=
  [⟨tagR,p+i,true⟩,⟨tagU,a+p+i,true⟩]
def pairs (a p i : Nat) : Nat → List Ink
 | 0 => []
 | k+1 => ru a p i ++ pairs a p (i+1) k
def strip (a p i : Nat) : Nat → List Ink
 | 0 => []
 | k+1 => ⟨tagU,a+p+i,true⟩::strip a p (i+1) k

def word (a p n g : Nat) : List Ink :=
  fixed a p ++ (band a p 0 (p-1) ++ (endcap a p ++
    (pairs a p (p+3) (n-(p+3)) ++ strip a p n (g-n))))
#print axioms below
end
end Current.Wide.Peak

