import EightHeadPortEnd
import EightQuietRearSpec
import EightHeadNextSpec
namespace Interval.Eight.Port
open Cube
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
variable {a i j k m n p q r t x y z u v : Nat} {P Q:Board}

def slot (a i:Nat) :=
  if i<15 then i else if i<25 then a-16+i else 2*a-32+i

def act (a i x:Nat) := if i=40 then 15≤x ∧ x<a-8 else x=slot a i

def snap (m:Nat) := m%512+512*((m>>>15)%1024)
def phase (m:Nat) := (Rear.tally m 9 6+(if m.testBit 40 then 1 else 0))%2
def clear (m:Nat) := decide ((m>>>25)%32768=0) && (pick (phase m)).testBit (snap m)
def base (m:Nat) := gate.testBit (snap m)
def initialWord (h:Nat) := (2^25-1) ||| ((127 ||| (h<<<7))<<<26)
def goal (h:Nat) := decide (Rear.tally h 0 6%2=1) &&
  (h.testBit 2 || (h.testBit 0 ^^ h.testBit 1))

def masks : Nat := 0x10001ffffffbfffffffffeffffffffffbfffffffffeffffffffffbfffffffffeffffffffffbfffffffffeffffffffffbfffffffffeffffffffffbfffffffffeffffffffffbfffffffffeffffffffffbfffffffffeffffffbfffbfffffcfffefffffe3fffbfffff0fffefffff83fffbffffc0fffeffffe03fffbffff00fffeffff803fffbfffe0007feffff8003ffbfffe001ffeffff800fffbfffe007ffeffff803fffbfffe00fffeffbf803fffbfcfe00fffefe3f803fffbf0fe00fffef83f803fffbc0fe00fffee03f803fffb00fe00fffe
def keep (i:Nat) := (masks >>> (41*i))%2^41
def strike (m i:Nat) := (m &&& keep i) ^^^ (if i=40 then 2^40 else 0)

variable {B N w : Nat}
def key (B i:Nat) := (B>>>(41*i))%2^41
def member (B N m w:Nat) :=
  if w=1023 then clear m else decide (w<N) && key B w == m
def answer (B N m w:Nat) :=
  let j:=w%64
  base m || (decide (j<41) && m.testBit j && member B N (strike m j) (w/64))
def ok (B N m w:Nat) :=
  !base m && Jet.every (fun i=>
    (i !=40 && !m.testBit i) || answer B N (strike m i) ((w>>>(16*i))%65536)) 41

def check7 (B N h w:Nat) :=
  let m:=strike (initialWord h) 7
  if goal h then member B N m w else answer B N m w

def Claim (B N:Nat) := ∀ i,i<N→∃ w,ok B N (key B i) w=true
def Seven (B N:Nat) := ∀ h,h<128→∃ w,check7 B N h w=true
theorem certified (w) (cert:Jet.every (fun i=>ok B N (key B i) (w>>>(656*i))) N) :
    Claim B N := by intro i l;have t:=Jet.get cert l;exact ⟨_,t⟩
theorem cert7 (w) (cert:Jet.every (fun h=>check7 B N h ((w>>>(16*h))%65536)) 128) :
    Seven B N := by intro h l;have t:=Jet.get cert l;exact ⟨_,t⟩

theorem maskOk : ∀ i:Fin 41,(keep i.val).testBit 40 ∧
    ∀ j:Fin 40, ((keep i.val).testBit j.val ↔
      ¬D 31 8 (if i.val=40 then 15 else slot 31 i.val) (slot 31 j.val)) := by
  unfold D;decide +kernel

#print axioms maskOk
end
end Interval.Eight.Port

