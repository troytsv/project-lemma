import EightQuietVData
namespace Interval.Eight.Little
open Cube
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 2200000
variable {a g w t j d y i n v u h s x e r b : Nat} {P Q:Board}

def run (v:Nat) := if v=0 then 0 else v.log2+1
def width (v:Nat) := run v+7
def span (u v:Nat) := Rear.tally u 6 (width v-6)
def label (u k:Nat) := if k=0 then 0 else if k=1 then (if u.testBit 6 then 1 else 2) else 4+2*(k%2)
def sheet (g u s:Nat) := ((if g=3 then stop3 else stop4) s >>> (128*(u%64))) % 2^128
def tail (g u s:Nat) := ((if g=3 then rear3 else rear4) s >>> (128*(u%64))) % 2^128
def page (e:Nat) := if e<2 then e else 2+e%2
def code (g v u e:Nat) :=
  if v=0 then sheet g u (label u (span u v+e)) else
    ((if g=3 then pages3 else pages4) v >>> (128*(4*(u/2^(run v))+page e))) % 2^128

def read (g v u e n:Nat) := (code g v u e).testBit n = true
def center (g u j:Nat) := (Chain.stable g 1 (j%2) 0).testBit (127+128*(u%64))
def first (g y v u n:Nat) : Bool :=
  let r := v%2^y
  if r=0 then
    let w := 8192*n+(127+128*(u%64))
    if w<2^(13+y) then (Tower.term g y).testBit (Tower.viewKey y w)
    else (Rock.answer g y).testBit (Rock.addr y (Tower.viewKey y w) (Tower.hiKey y w))
  else
    (Rock.V.answer g r.log2).testBit (Rock.V.addr (4095-2^y) (u%2^y) (n/2^y*2^y) r)
def second (g y v u:Nat) : Bool :=
  (River.launchMask g y).testBit (u%2^y + 2^y*(v/2^(y-7)))
def target (g y v u n:Nat) :=
  (if y<7 then first g y v u n else if y<width v then second g y v u else
    center g u (Rear.tally u 6 (y-6))) = true

end
end Interval.Eight.Little
