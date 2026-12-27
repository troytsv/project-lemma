import EightHeadFrostBits
namespace Interval.Eight.Frost
open Cube Rim
noncomputable section
variable {a b d e g h i j l m n p r t u w x y z : Nat} {P Q : Board}
set_option maxHeartbeats 2100000
set_option maxRecDepth 80000


def tail (y i w:Nat) :=
  if i<y then w%2^(7+i-y)
  else if i<5 then (w >>> (i+1-y)) <<< (i+1-y)
  else if i<11 then w%2^(i-4)
  else (w >>> (i-5-y)) <<< (i-5-y)

def copy (p:Nat) : Nat → Nat
  | 0 => p
  | r+1 => let q:=copy p r; q ||| (q <<< 2^(11+r))

def odd (y:Nat) := sky (12+y) ^^^ Cube.flip (fun j=>plane (11+j) (12+y)) (y+1)
def choose (y u v:Nat) :=
  let p:=copy u (1+y)
  p ^^^ ((p ^^^ copy v (1+y)) &&& odd y)

def finish (g y:Nat) := choose y (zero g y) (one g y)
def clash (g y:Nat) := copy (spark g y) (1+y) ||| choose y (one g y) (zero g y) |||
  choose y (pick0 g y) (pick1 g y)

def thin (y i p:Nat) : Nat → Nat
  | 0 => p
  | j+1 => duplicate (12+y) (11-y+i+j) (thin y i p j)

def trial (y w:Nat) (A:Nat→Nat) (i:Nat) :=
  lift (12+y) i (thin y i (A (tail y i w)) (y-i))

def rule (g y w:Nat) (A:Nat→Nat) :=
  if w=0 then finish g y else
    sky (12+y) ^^^ (clash g y |||
      either (fun j=>if w.testBit j then A (w-2^j) else 0) 7 ||| either (trial y w A) (12+y))

def accepted (g y:Nat) (A:Nat→Nat) (w:Nat) :=
  (A w == rule g y w A) && ((A w).testBit (2^(12+y)-1) == (mask g y).testBit w)
end
end Interval.Eight.Frost
