import EightQuietNextStep
import EightJetDigits
import CBulk
namespace Interval.Eight
noncomputable section

def lastGate (a:Nat) (P:Board) :=
  let u:=Jet.digits P (2*a-7) 6
  let v:=Jet.digits P (3*a-8) 7
  u=23 ∧ v=15 ∨ u=15 ∧ (v=23 ∨ v=15)

end
end Interval.Eight
namespace Interval.Eight.Last
noncomputable section
open Quiet Cube
set_option maxHeartbeats 2900000
set_option maxRecDepth 18000
variable {a m n i j b d h l t w x y z r K W g u v : Nat} {P Q:Board} {B:Data} {J:Mark}

def masks : Nat := 0x80fffbffffdffffefffff7ffffbffffdffffefffbf7ff9fbff8fdff87eff83f7f81fbfc0fdfe0feff0ff7f8ffbfcffdfeffe
def keep (i:Nat) := (masks >>> (20*i))%2^20
def strike (m i:Nat) := (m &&& keep i) ^^^ (if i=19 then 2^19 else 0)
def face (m:Nat) := 4095 + 8192*(m%64)
def banner (B:Data) (m:Nat) := B.gate.testBit (face m)
def aim (m y:Nat) := m%2^y + (((m>>>6)%64)/2^y)*2^y
def hot (W m y:Nat) := W.testBit (64*y+aim m y)
def paint (y t:Nat) := 4095-2^y+8192*(t%2^y)
def spare (y t:Nat) := t-t%2^y

def Thin (a:Nat) (J:Mark) (W:Nat) : Prop :=
  ∀ {P:Board} {y t:Nat}, y<6 → t<64 →
    Front a 8 allPts 0 P → (∀ i,P i → i<a+6 ∨ 2*a-7≤i ∧ i<2*a) →
    ¬P y → View a P (paint y t) → Jet.digits P (2*a-7) 7 = spare y t →
    (∀ i,6≤i → i<a-7 → P i) → (Loss a 8 J P ↔ W.testBit (64*y+t))

def shade (m d:Nat) := if d<2 then face m else child (face m) (d+4)
def route (B:Data) (m d:Nat) :=
  let f := shade m d
  B.gate.testBit f ||
    (List.range 8).any fun z =>
      decide ((z≤6 ∨ d=0) ∧ (d≠0 ∨ z≠6) ∧ d≤z+2) &&
      won B (((if d<2 then 1 else 0)+(if z<6 then 0 else 1))%2)
        (if z<6 then child f z else f)

def key (K i:Nat) := (K >>> (20*i))%2^20
def Known (K n m:Nat) := ∃ i,i<n ∧ key K i=m
def find (K n m w:Nat) := decide (w<n) && key K w == m
def response (B:Data) (W K n m w:Nat) (start:Bool) :=
  let i:=w%32
  banner B m || (if i<20 then
    (m.testBit i || (start && i==19)) && find K n (strike m i) (w/32)
    else decide (i<26) && hot W m (i-20))

def verified (B:Data) (W K n m w:Nat) :=
  !banner B m && Jet.every (fun i=> !hot W m i) 6 &&
   Jet.every (route B m) 8 && Jet.every (fun i=>
    (i != 19 && !m.testBit i) || response B W K n (strike m i) ((w>>>(14*i))%16384) false) 20

def allowed (g u v:Nat) :=
  (if g=3 then (u%16=15 ∧ v%32=31) else (u%8=7 ∧ v%8=7)) ∧
  (∀ i:Fin 7,v.testBit i.val → u%2^i.val=2^i.val-1)

def strikeWin (g u v:Nat) := g=4 ∧ (u=23 ∧ v=15 ∨ u=15 ∧ (v=23 ∨ v=15))
def init (u v:Nat):=63+64*u+4096*v
structure Table (B:Data) (g W K n:Nat) : Prop where
  work : ∀ i,i<n → ∃ w,verified B W K n (key K i) w
  first : ∀ u v,u<64 → v<128 → allowed g u v →
    (strikeWin g u v ∧ Known K n (init u v)) ∨
    (¬strikeWin g u v ∧ ∃ w,response B W K n (init u v) w true)
end
end Interval.Eight.Last

