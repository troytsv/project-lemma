import CCoveData
import CPass
namespace Current.Cove
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m : Nat} {P Q : Pos} {l : List Ink}

/- A single canvas covers both kinds of reply containing negative W.
   t=0 is the even-indexed pair with W at -3. The other cases have
   t=1 or 2 and take W and T at -t. -/
def key : Key := fun d=>
  if d=tagA ∨ d=tagB then 1 else if d=tagC ∨ d=tagX then 2 else if d=tagW then 3 else 0
def fixed (a p : Nat) : List Ink :=
  [⟨tagY,p,true⟩,⟨tagH,a+p,true⟩,⟨tagZ,p+1,true⟩,⟨tagK,a+p+1,true⟩]
def ru (a p i : Nat) : List Ink :=
  [⟨tagR,p+i,true⟩,⟨tagU,a+p+i,true⟩]
def pairs (a p i : Nat) : Nat → List Ink
 | 0 => []
 | k+1 => ru a p i ++ pairs a p (i+1) k
def strip (a p i : Nat) : Nat → List Ink
 | 0 => []
 | k+1 => ⟨tagU,a+p+i,true⟩::strip a p (i+1) k

def fence (a p t : Nat) : List Ink :=
  [⟨tagA,a-3,decide (0<t)⟩,⟨tagD,2*a-3,decide (0<t)⟩,
   ⟨tagB,a-2,decide (t≠2)⟩,⟨tagG,2*a-2,decide (t=1)⟩,
   ⟨tagC,a-1,decide (t≠1)⟩,⟨tagT,3*a-p-4,decide (t=2)⟩]

def tile (a p t j i : Nat) : List Ink :=
  [⟨tagX,i,true⟩,⟨tagW,a+i,decide (0<t ∨ i≠j)⟩,⟨tagF,2*a-p-3+i,true⟩,
   ⟨tagT,3*a-p-3+i,decide (0<t ∨ j≤i)⟩]
def band (a p t j i : Nat) : Nat → List Ink
 | 0 => []
 | k+1 => tile a p t j i ++ band a p t j (i+1) k

def extra (a t : Nat) : List Ink :=
  [⟨tagI,3*a-3,decide (0<t)⟩,⟨tagJ,3*a-2,decide (t=1)⟩]
def word (a p n g t j : Nat) : List Ink :=
  fixed a p ++ (pairs a p 2 (n-2) ++ (strip a p n (g-n) ++ (fence a p t ++
  (band a p t j 0 p ++ extra a t))))

def canvas (a p n x : Nat) :=
  x<p+n ∨ (a-3≤x ∧ x<2*a-1) ∨ (3*a-p-4≤x ∧ x<3*a-1)
def target (a p t j : Nat) :=
  if t=0 then duo a (p+4) (EvenCut.freeGame a (p+4)) (a-3) (a+j)
  else duo a (p+4) (EvenCut.freeGame a (p+4)) (a-t) (3*a-p-3-t)
def mode (p t j : Nat) :=
  (t=0 ∧ 2≤j ∧ j+2≤p ∧ j%2=0) ∨ t=1 ∨ t=2
structure Size (a p n g : Nat) : Prop where
  start : 4≤p
  wide : 4*p+14≤a
  left : n+3*p+4=a
  upper : g=n+p+1

theorem withinTarget (s : Size a p n g) (b : mode p t j) :
    within a (p+4) (canvas a p n) (target a p t j) := by
  have := s.start;have := s.wide;have := s.left
  unfold mode at b
  have k : ∀ x, canvas a p n x → EvenCut.freeGame a (p+4) x := by
    unfold canvas EvenCut.freeGame hole;omega
  constructor
  · intro x y
    unfold target at y
    split at y <;> unfold duo cut D EvenCut.freeGame hole at y <;> unfold canvas <;>omega
  intro x y f m d
  have e := k x f
  unfold target at m ⊢
  split <;> rename_i h
  · rw [ite_eq_left h] at m;unfold duo cut D at m ⊢;unfold D at d;exact ⟨⟨e,by omega⟩,by omega⟩
  rw [ite_eq_right h] at m;unfold duo cut D at m ⊢;unfold D at d;exact ⟨⟨e,by omega⟩,by omega⟩
#print axioms withinTarget
end
end Current.Cove
