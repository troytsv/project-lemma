import EightQuietVMap
namespace Interval.Eight.Little
open Cube
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 2200000
variable {a g w t j d y i n v u h s x e r b : Nat} {P Q:Board}

def stripe (test:Nat→Bool) (k:Nat) : Nat → Nat
  | 0 => 0
  | j+1 => stripe test k j ||| (if test (k*j) then (2^k-1) <<< (k*j) else 0)
def line (g y v u:Nat) :=
  if v%2^y=0 then (take (Tower.early g y) >>> (128*(u%64))) % 2^128
  else stripe (first g y v u) (2^y) (2^(7-y))
def firsts (g v u:Nat) := either (fun i=>line g i v u) 7
def fixed (g v u:Nat) :=
  if center g u (span u v) then sky 7 else
  if Jet.every (fun i=> !second g (i+7) v u) (run v) then firsts g v u else sky 7
def trim (g v u e w:Nat) := code g w (u%2^(width w))
  (e+Rear.tally u (width w) (width v-width w))
def less (g v u e:Nat) :=
  either (fun j=>if v.testBit j then trim g v u e (v-2^j) else 0) 5 |||
  either (fun i=>if u.testBit i then trim g v (u-2^i) e (v%2^i) else 0) (width v)
def acts (g v u e p:Nat) :=
  if e>0 && center g u (span u v+1) then sky 7 else
  p ||| tail g u (label u (span u v+e)) ||| (if e>0 then code g v u (e-1) else 0) |||
    less g v u e ||| either (fun i=>lift 7 i (code g v u e)) 7
def check (g v u:Nat) :=
  let p := fixed g v u
  Jet.every (fun e=> if p=sky 7 then code g v u e == 0 else
    (code g v u e == (sky 7 ^^^ acts g v u e p))) 5
def usual (v b:Nat) := 2^(run v)*(b+1)-1
def spanCheck (g v:Nat) := Jet.every (fun b=>check g v (usual v b)) 128

theorem sample1 : spanCheck 3 1 := by decide +kernel

end
end Interval.Eight.Little
