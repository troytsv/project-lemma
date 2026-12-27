import TinyEightTowerData
namespace Interval.Eight.Tower
open Cube
set_option maxRecDepth 180000
set_option maxHeartbeats 2400000

def gate (g:Nat) := if g=3 then Cube.Head.low else Interval.Eight.Next.lowGate
def term (g i:Nat) := if g=3 then (if i=6 then Cube.Head.p3 else Cube.Head.p2)
  else (if i=6 then Cube.Next.p4 else Cube.Next.p5)

def inv (p:Nat) := sky 20 ^^^ p
def below (i:Nat) := (1 <<< 2^(13+i))-1
def early (g i:Nat) :=
  (below i &&& Packed.up 20 (see i) (term g i) 20) |||
  (inv (below i) &&& Packed.down 20 (seek i) (Rock.answer g i) 20)

def leave (p:Nat) : Nat → Nat
  | 0=>0
  | r+1=>leave p r ||| lift 20 (19-r) (if r<13 then p else jam 20 p (r-12))

def plain (g:Nat) := Packed.up 20 (see 6) (gate g) 20 ||| either (early g) 7
def active := inv (below 0 ||| either (fun i=>plane (13+i) 20 &&& either (fun j=> inv (plane j 20)) (i+1)) 7)
def union (f:Nat→Nat) : List Nat → Nat
  | []=>0
  | i::is=>f i ||| union f is
def terms (g s:Nat) := plain g ||| leave (table g s) 20
def low (g s:Nat) :=
  terms g s ||| jam 20 (union (chainMask g 1) (mustT s)) 7 |||
    (if s=0 then 0 else inv (union (fun t=>inv (table g t)) (mustU s)))
def high (g s:Nat) :=
  terms g s ||| jam 20 (union (chainMask g 1) (mayT s)) 7 ||| union (table g) (mayU s)
def toChain (s:Nat) := if s=0 ∨ s=4 ∨ s=5 then 0 else if s=2 ∨ s=7 then 1 else 2
def test (g s:Nat) :=
  ((active &&& inv (low g s)) == (active &&& table g s)) &&
  ((active &&& inv (high g s)) == (active &&& table g s)) &&
  ((table g s &&& below 0) == chainMask g 0 (toChain s))

theorem checked : ∀ i:Fin 2,∀ j:Fin 8,test (3+i.val) j.val=true := by decide +kernel
end Interval.Eight.Tower
