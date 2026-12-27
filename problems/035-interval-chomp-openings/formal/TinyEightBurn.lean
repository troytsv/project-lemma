import TinyEightCube

namespace Interval.Eight.Cube.Head

def T (j : Nat) := plane j 19
def H (j : Nat) := plane (6+j) 19
def U (j : Nat) := plane (13+j) 19
def inv (t : Nat) := sky 19 ^^^ t
def left (x : Nat) := either (fun j => if j%2=1 then T j &&& inv (either T j) else 0) x
def right (x : Nat) := H 6 &&& inv (either (fun j => H (x+j)) (6-x))
def hit (x : Nat) :=
  flip T x &&& flip (fun j => H (x+j)) (7-x) &&&
   ((inv (either U x) &&& left x) ||| (U 0 &&& flip U x &&& right x))
def low := either hit 7
def single (r : Nat → Nat) (n b : Nat) :=
  r b &&& inv (either (fun j => if j=b then 0 else r j) n)
def high := either (fun b => if b%2=1 then single T 6 b &&& single H 7 b else 0) 6

def rule (p edge : Nat) := inv (edge ||| low ||| exits 19 p 19)
end Interval.Eight.Cube.Head
