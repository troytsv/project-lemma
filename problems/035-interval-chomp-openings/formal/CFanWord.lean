import CFanData
import CBoard
import EvenAnswers
namespace Current.Fan
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}

/-- Site lists in reading order. The three negative sites use indices 0,1,2.
    The ordinary sites use indices i = 0,...,p−1. -/
def neg (a p j t₀ t₁ t₂ : Nat) : List Tile :=
  [⟨t₀,tagW,a-3+j⟩,⟨t₁,tagE,2*a-3+j⟩,⟨t₂,tagR,p+1+j⟩]

def col (a p i t₀ t₁ t₂ t₃ t₄ : Nat) : List Tile :=
  [⟨t₀,tagX,i⟩,⟨t₁,tagW,a+i⟩,⟨t₂,tagE,2*a+i⟩,
   ⟨t₃,tagR,p+4+i⟩,⟨t₄,tagF,2*a-(p+3)+i⟩]

def first (a p : Nat) : List Tile :=
  neg a p 0 A0 A1 A2 ++ neg a p 1 A3 A4 A5 ++ neg a p 2 A6 A7 A8 ++
  col a p 0 A9 A10 A11 A12 A13 ++ col a p 1 A14 A15 A16 A17 A18 ++
  col a p 2 A19 A20 A21 A22 A23 ++ col a p 3 A24 A25 A26 A27 A28

def block (a p i : Nat) : List Tile :=
  if i=4 then col a p i A30 A31 A32 A33 A34 ++ col a p (i+1) A35 A36 A37 A38 A39
  else if i=6 then col a p i A41 A42 A43 A44 A45 ++ col a p (i+1) A46 A47 A48 A49 A50
  else if i=8 then col a p i A52 A53 A54 A55 A56 ++ col a p (i+1) A57 A58 A59 A60 A61
  else col a p i A63 A64 A65 A66 A67 ++ col a p (i+1) A68 A69 A70 A71 A72

def forkAt (i : Nat) := if i=4 then A29 else if i=6 then A40 else if i=8 then A51 else A62
def pageAt (i : Nat) := if i=4 then P29 else if i=6 then P40 else if i=8 then P51 else P62

def rest (a p i : Nat) : Nat → List Tile
  | 0 => [⟨forkAt i,branch,0⟩,⟨A73,tagO,p⟩]
  | n+1 => ⟨forkAt i,branch,1⟩ :: (block a p i ++ rest a p (i+2) n)

def word (a p n : Nat) := first a p ++ rest a p 4 n

end
end Current.Fan
