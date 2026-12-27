import EightQuietNextStep
import CBulk
import EightQuietRearSpec
namespace Interval.Eight.Rear
noncomputable section
open Quiet
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000
variable {a m n i j b d h l t w x y z r K : Nat} {P Q:Board} {B:Data} {J:Mark}

def masks : Nat := 0x10003fffffffffefffffffffffffefffffffffffffefffffffffffffefffffffffffffefffffffffffffefffffffffffffefffffffffffffefffffffffffffefffffffffffffefffffffffffffefffffffffffffefffffffffffffefffffffffffffeffffffffffbffeffffffffff3ffefffffffffe3ffefffffffffc3ffefffffffff83ffefffffffff03ffeffffffffe03ffeffffffffe000feffffffffe001feffffffffe003feffffffffe007feffffffffe00ffeffffffffe01ffeffffffffe03ffeffffffefe03ffeffffffcfe03ffeffffff8fe03ffeffffff0fe03ffefffffe0fe03ffefffffc0fe03ffefffff80fe03ffefffff00ffffffeffffe00ffffffeffffc00ffffffeffff800ffffffeffff000ffffffefffe000ffffffefffc000ffffffefff8001ffffffefff0003ffffffeffe0007ffffffeffc000fffffffeff8001fffffffeff0003fffffffefe01f80fffdffefc01f01fff9ffef801e03fff1ffef001c07ffe1ffee00180fffc1ffec00101fff81ffe
def keep (i:Nat) := (masks >>> (55*i))%2^55
def strike (m i:Nat) := (m &&& keep i) ^^^ (if i=54 then 2^54 else 0)
def beginAt (y h:Nat) := strike ((2^40-1) ||| (h<<<40) ||| ((2^6-1)<<<48)) (13+y)

def key (K i:Nat) := (K >>> (55*i))%2^55
def trigger (B:Data) (m:Nat) := B.gate.testBit (m%2^19)
def fare (m:Nat) := (tally m 19 14 + if m.testBit 54 then 1 else 0)%2
def floor (B:Data) (m:Nat) :=
  decide (m%2^54 < 2^33) && decide (3≤tally m 19 9) && won B (fare m) (m%2^19)

def atKey (B:Data) (K n m w:Nat) :=
  if w=1023 then floor B m else decide (w<n) && key K w == m
def answered (B:Data) (K n m w:Nat) :=
  let j:=w%64
  trigger B m || (decide (j<55) && m.testBit j && atKey B K n (strike m j) (w/64))
def checks (B:Data) (K n m w:Nat) :=
  !trigger B m && decide (4≤tally m 19 9) && Jet.every (fun i =>
    (i != 54 && !m.testBit i) || answered B K n (strike m i) ((w>>>(16*i))%65536)) 55
def verdict (B:Data) (K n y h w:Nat) :=
  let m:=beginAt y h
  if (rearMask y).testBit h then atKey B K n m w else answered B K n m w
def batch (B:Data) (K n b w d:Nat) :=
  Jet.every (fun i=>checks B K n (key K (b+i)) (w >>> (880*i))) d

def Range (B:Data) (K n b d:Nat) : Prop :=
  ∀ i,i<d → ∃ w,checks B K n (key K (b+i)) w=true

def Root (B:Data) (K n y:Nat) : Prop :=
  ∀ h,h<256 → ∃ w, verdict B K n y h w=true

def Table (B:Data) (K n:Nat) := Range B K n 0 n ∧ ∀ y,6≤y→y<14→Root B K n y
theorem accept (w) (ok:batch B K n b w d) : Range B K n b d :=
  by intro i v;have t:=Jet.get ok v;exact ⟨_,t⟩
theorem join (s:Range B K n b d) (t:Range B K n (b+d) r) : Range B K n b (d+r) := by
  intro i h;by_cases v:i<d
  · exact s i v
  have := t (i-d) (by omega)
  rwa [show b+d+(i-d)=b+i by omega] at this

theorem origin (w:Nat) (ok:Jet.every (fun i=>verdict B K n y i ((w>>>(16*i))%65536)) 256) :
    Root B K n y := by intro i v;have t:=Jet.get ok v;exact ⟨_,t⟩

#print axioms accept
end
end Interval.Eight.Rear

