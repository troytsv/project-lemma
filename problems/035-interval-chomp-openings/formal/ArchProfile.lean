import ArchGame
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Profile
structure Slot where
  q : Bool
  d : Bool
deriving DecidableEq
structure Joint where
  q : Bool
  d : Bool
  h : Bool
  u : Bool
deriving DecidableEq
structure Tip where
  x : Bool
  o : Bool
  z : Bool
deriving DecidableEq

def slot (a : Nat) (P : Pos) (j : Nat) : Slot :=
  ⟨ink P (3*a+j),ink P (2*a+j)⟩
def joint (a k : Nat) (P : Pos) (j : Nat) : Joint :=
  ⟨ink P (3*a+j),ink P (2*a+j),ink P (3*a+k+j),ink P (2*a+k+j)⟩
def tip (a : Nat) (P : Pos) : Tip :=
  ⟨ink P (2*a),ink P (3*a),ink P (4*a)⟩

def lit : Slot := ⟨false,true⟩
def dark : Slot := ⟨false,false⟩
def both : Slot := ⟨true,true⟩

def pair : Joint := ⟨false,true,false,true⟩
def first : Joint := ⟨true,true,false,true⟩
def cross : Joint := ⟨false,false,false,false⟩
def dropD : Joint := ⟨false,false,false,true⟩
def behindH : Joint := ⟨false,true,true,true⟩
def solid : Joint := ⟨true,true,true,true⟩
def lastN : Joint := ⟨false,true,false,false⟩

def neither : Tip := ⟨false,false,false⟩
def right : Tip := ⟨true,true,false⟩
def noQ : Tip := ⟨true,false,false⟩

theorem onB : ink P x=true ↔ P x := inkOn
theorem offB : ink P x=false ↔ ¬P x := by simp [ink]

theorem slotLit : slot a P i=lit ↔ ¬P (3*a+i) ∧ P (2*a+i) := by
  simp [slot,lit,onB,offB]
theorem slotDark : slot a P i=dark ↔ ¬P (3*a+i) ∧ ¬P (2*a+i) := by
  simp [slot,dark,offB]
theorem slotBoth : slot a P i=both ↔ P (3*a+i) ∧ P (2*a+i) := by
  simp [slot,both,onB]
end Profile
end
end Current.Wide.Arch

