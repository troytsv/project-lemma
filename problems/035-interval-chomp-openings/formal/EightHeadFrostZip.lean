import EightHeadFrostBits
namespace Interval.Eight.Frost
open Cube Rim
noncomputable section
variable {a b d e g h i j l m n p r t u w x y z : Nat} {P Q : Board}
set_option maxHeartbeats 2100000
set_option maxRecDepth 80000

def pack (y z:Nat) :=
  (z%2^y) ||| (((z >>> y)%2^(5-y)) <<< (y+1)) |||
  ((2^(y+1)-1) <<< 6) ||| ((z >>> 5) <<< (7+y))

def early (g:Nat) := if g=3 then Cube.Head.low else Interval.Eight.Next.lowGate
def last (g d:Nat) :=
  if g=3 then (if d=0 then Cube.Head.p2 else Cube.Head.p3)
  else (if d=0 then Cube.Next.p5 else Cube.Next.p4)

def probe (g y z:Nat) :=
  let m:=pack y z
  ((early g).testBit m == (spark g y).testBit z) &&
  ((last g 0).testBit m == (zero g y).testBit z) &&
  ((last g 1).testBit m == (one g y).testBit z) &&
  ((either (fun i=>lift 19 (6+i) (last g 0)) (y+1)).testBit m == (pick0 g y).testBit z) &&
  ((either (fun i=>lift 19 (6+i) (last g 1)) (y+1)).testBit m == (pick1 g y).testBit z)

theorem c34 : ∀ z:Fin 2048, probe 3 4 z.val=true := by decide +kernel
theorem c32 : ∀ z:Fin 2048, probe 3 2 z.val=true := by decide +kernel
theorem c44 : ∀ z:Fin 2048, probe 4 4 z.val=true := by decide +kernel
theorem c42 : ∀ z:Fin 2048, probe 4 2 z.val=true := by decide +kernel

theorem read (hg:g=3 ∨ g=4) (hy:y=2 ∨ y=4) (hz:z<2^11) : probe g y z=true := by
  let i:Fin 2048:=⟨z,hz⟩
  rcases hg with rfl|rfl <;> rcases hy with rfl|rfl
  · exact c32 i
  · exact c34 i
  · exact c42 i
  · exact c44 i
#print axioms read
end
end Interval.Eight.Frost
