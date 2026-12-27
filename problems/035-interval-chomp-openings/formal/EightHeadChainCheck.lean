import EightHeadChainFold
namespace Interval.Eight.Chain
open Cube
noncomputable section
variable {a b d e f g h i j k l m n p r t u w x y z : Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 100000

def low (g:Nat) := if g=3 then Cube.Head.low else Interval.Eight.Next.lowGate
def danger (g e f:Nat) :=
  slim (low g ||| either (fun i=>lift 19 i (jam 19 (terminal g e f) (6-i))) 6)
def quiet (p:Nat) := either (fun i=>lift 13 i p) 13
def missing (g e f:Nat) := slim (terminal g (e-1) f)
def turn (g e f u:Nat) :=
  if u+1<e then table g (e-1) f 1 u else table g e (f+1) 1 u
def price (g e f k u:Nat) :=
  if k=1 ∧ (e+f)%2=u then turn g e f u else 0
def prior (g e f k:Nat) := if k=1 then table g e f 0 0 else 0
def law (g e f k u:Nat) :=
  sky 13 ^^^ (danger g e f ||| missing g e f ||| prior g e f k ||| price g e f k u |||
    quiet (table g e f k u))

def test (g e f u:Nat) :=
  let a:=table g e f 0 0
  let b:=table g e f 1 u
  (slim (terminal g e f) == a) &&
  (a == law g e f 0 u) && (b == law g e f 1 u) &&
  ((a &&& b) == 0) &&
  (((a ||| b) &&& (slim (terminal g e (f+1)) ||| table g e (f+1) 1 u |||
     (if u+1<e then table g (e-1) f 1 u else 0))) == 0) &&
  (if u+1<e ∧ 4≤e then table g (e-1) f 1 u == table g e (f+1) 1 u else true)

theorem small : ∀ g:Fin 2,∀ e:Fin 5,∀ f:Fin 2,∀ u:Fin 2,
    u.val<e.val+1 → test (g.val+3) (e.val+1) f.val u.val=true := by decide +kernel

#print axioms small
end
end Interval.Eight.Chain
