import EightQuietPlay
namespace Interval.Eight.Quiet
noncomputable section
open Cube
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000
variable {a j t x y z i n b r d m w : Nat} {P Q : Board} {J : Mark}

def start (y d : Nat) (p q u v : Bool) : State :=
  ⟨8191 - 2^y - (if d<5 then 2^(10-d) else 0) +
     (if p then 16384 else 0) + (if q then 32768 else 0),u,v⟩

def reply (p q u v : Bool) := if !u && !v then 1 else if p==q then 4 else if u&&v then 1 else 12

def Pass (B : Data) (w : Nat) := ∀ (y : Fin 2) (d : Fin 6) (p q u v : Bool),
  let Y:=y.val+2
  let s:=start Y d p q u v
  let i:=reply p q u v
  let z:=s.del i
  w≤d.val → (q → Y=3) → (u → Y=2 ∧ d.val≤1) → (v → d.val=0) → (q → v → p) →
  i<19 ∧ s.seen i ∧ (if d.val=5 then z.u=false ∧ z.v=false ∧ won B 1 z.m else goal B z = true)

theorem passHead : Pass head 0 := by unfold Pass;decide +kernel

theorem calcBits : ∀ (y:Fin 2) (d:Fin 6) (p q : Bool),
    let m:=(start (y.val+2) d p q false false).m
    m<2^19 ∧ ∀ i:Fin 19, (m.testBit i.val ↔
      i.val<13 ∧ i.val≠y.val+2 ∧ (d.val=5 ∨ i.val+d.val≠10) ∨ i.val=14 ∧ p ∨ i.val=15 ∧ q) := by
  decide +kernel

theorem startBits (t:y=2 ∨ y=3) (h:d<6) (p q u v:Bool) :
    let m:=(start y d p q u v).m
    m<2^19 ∧ ∀ i,i<19 → (m.testBit i ↔
      i<13 ∧ i≠y ∧ (d=5 ∨ i+d≠10) ∨ i=14 ∧ p ∨ i=15 ∧ q) := by
  have e:=calcBits ⟨y-2,by omega⟩ ⟨d,h⟩ p q
  simp only [show y-2+2=y by omega] at e
  exact ⟨e.1,fun i l=>e.2 ⟨i,l⟩⟩
#print axioms passHead
#print axioms startBits

end
end Interval.Eight.Quiet

