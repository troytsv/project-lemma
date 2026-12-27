import TinyEightRoofJoin
import TinyEightLowLateSpec
import TinyEightCounts
import TinyEightPortSpec
import EightQuietLast
import EightQuietRear
import EightHeadFrost

namespace Interval.Eight.Shelf
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 95000
variable {a g m n i j k l z x y t u v r e b s : Nat} {P Q:Board}

def depth (g:Nat) := 10-2*g
def cap (a g:Nat) := a-(2*g-3)
def base (a g:Nat) := 2*a-g
def rest (a g:Nat) := a-(g-3)
def field (a g:Nat) := hole (g+7) (rest a g)
def fill (k n:Nat) := 2^k*n+(2^k-1)

def first (g t y:Nat) := (Frost.mask g y).testBit (t/2^y%128)
def next (t y:Nat) := (rearMask y).testBit (t/64%256)
def last (g t u:Nat) :=
  g==4 && ((t%64==23 && 2*(u%64)+1==15) ||
    (t%64==15 && (2*(u%64)+1==23 || 2*(u%64)+1==15)))

def early (g t u y:Nat) :=
  Roof.low g y (2^y*(u%128/2^y) + t/128%2^y) ((t%128)/2^(7-g)+u/128%2^y)

def endKey (t u r b:Nat) :=
  t/4 + 4096*(if b≤6 then (u/2^(6-b))%2 else 1) + 8192*(r/2^(10-b)%128)
def late (g t u r b:Nat) := (Sunset.table g b).testBit (endKey t u r b)

def pressure (g t u r:Nat) :=
  (List.range 6).any (first g t) || (List.range 8).any (fun i=>next t (i+6)) ||
  last g t u || [1,3,5].any (early g t u) ||
  [4,6,8,10].any (fun d=>decide (g<d) && late g t u r d)

def scan (g t u r:Nat) := pressure g (fill (7-g) t) (fill (depth g) u) r
def trigger (a g:Nat) (P:Board) :=
  scan g (Jet.digits P 0 (g+7)) (Jet.digits P (rest a g) (2*g+2))
    (Jet.digits P (2*a+g-17) 13) = true

structure BoardAt (a g:Nat) (P:Board) : Prop where
  lo:31≤a
  odd:a%2=1
  mode:g=3 ∨ g=4
  front:Front a 8 allPts 0 P
  full:∀ x,x<2*a-g→P x
  high:∀ i,7≤i→i<a-(2*g-3)→P (2*a+i)

structure Final (a g:Nat) : Prop where
  mid: ∀ {P i},BoardAt a g P → (i=0 ∨ i=2 ∨ i=4 ∨ 6≤i ∧ i<a-g-7) →
    ¬goodAt a 8 (Regular.mark a g) P (a+i)
  last: ∀ {P i},BoardAt a g P → a-g-7≤i → i<a-g →
    (goodAt a 8 (Regular.mark a g) P (a+i) ↔
      i%2=1 ∧ (Sunset.table g (a-i)).testBit (Sunset.word a i P))

end
end Interval.Eight.Shelf
