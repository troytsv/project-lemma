import EightHeadNextFilter
namespace Interval.Eight.Next
open Rim
noncomputable section
variable {a b i j l n u x y z e m r t : Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 120000

open Cube
def topBit (i:Nat) := plane i 19
def upperBit (i:Nat) := plane (13+i) 19
def farBit (i:Nat) := plane (6+i) 19
def inv (w:Nat) := sky 19 ^^^ w
def flag (b:Bool) := if b then sky 19 else 0

def invalid := either (fun i=> upperBit i &&& either (fun j=>inv (topBit j)) (i+1)) 6
def shape (i:Nat) := if i<7 then lowKeep i else highKeep (i-2)
def act (e i:Nat) : Nat :=
  if i<7 ∧ 0<e then sky 19 else either (fun j=>if shape i j then 0 else topBit j) 19
def base (e n:Nat) := flag (n%2==0) &&& inv (flip topBit 6 ^^^ flag (e%2==1)) &&& inv (flip upperBit 6)
def live := either farBit 7
def terminal (e n:Nat) := flag (n%2==1) &&&
    (inv (flip topBit 6) ||| inv (flip topBit 6 ^^^ flag (e%2==1) ^^^ farBit 0))
def change (e n i:Nat) := sieve (shape i) (ledger (if i<7 then 0 else e) (n+1)) 19
def changeIf (e n i:Nat) := act e i &&& change e n i
def absence (e n:Nat) := (flip (act e) 9 ^^^ flag (n%2==1)) ||| inv (ledger e (n+1))
def predicted (e n:Nat) : Nat :=
  inv (terminal e n ||| exits 19 (ledger e n) 19 |||
    (if e=0 then 0 else ledger (e-1) n) ||| either (changeIf e n) 9)
    &&& absence e n

def claim (e n:Nat) :=
  ((inv invalid &&& ((ledger e n ^^^ (live &&& predicted e n ||| inv live &&& base e n)) |||
    (live &&& ledger e n &&& either (change e n) 9))) == 0)

theorem fixed : ∀ e : Fin 3,∀ n : Fin 2,claim e.val n.val = true := by decide +kernel
#print axioms fixed
end
end Interval.Eight.Next
