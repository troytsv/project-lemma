import TinyEightLowLateSpec
import TinyEightTowerRule
namespace Interval.Eight.Sunset
open Cube
noncomputable section
variable {a g y b i j k t m n z x u w p q r l c:Nat} {P Q:Board}
set_option maxRecDepth 130000
set_option maxHeartbeats 2400000

def Cases (g b:Nat):Prop := (g=3 ∨ g=4) ∧ 2*g-2≤b ∧ b≤10 ∧ b%2=0

def enabled (g b i:Nat) := (decide (2≤i) || g==4) && (i != 12 || b==2*g-2)
def hits (b i k:Nat) := if i<12 then decide (k+6≤b+i ∨ b+i+2≤k) else (i==12 && k==6)
def force (g b z:Nat) :=
  (g==4 || z%4==(if b=4 then 1 else 3)) && (b==2*g-2 || z.testBit 12)

def bad (g b:Nat) :=
  (if g=4 then 0 else Tower.inv (plane 0 20) ||| (if b=4 then plane 1 20 else Tower.inv (plane 1 20))) |||
  (if b=2*g-2 then 0 else Tower.inv (plane 12 20)) |||
  either (fun i=>Tower.inv (plane i 20) &&&
    either (fun j=>if hits b i j then plane (13+j) 20 else 0) 7) 13

def copies (p b i:Nat) : Nat → Nat
  | 0 => p
  | k+1 => if hits b i k then duplicate 20 (13+k) (copies p b i k) else copies p b i k

def attacks (g b:Nat) := either (fun i => if enabled g b i then
    lift 20 i (if i<13 then copies (recorded g b) b i 7 else recorded g b) else 0) 20

def test (g b:Nat) := (recorded g b ||| bad g b) ==
   (Tower.inv (jam 20 (hot g b) 7 ||| attacks g b) ||| bad g b)
def sample (g b:Nat) := test g b = true
instance (g b:Nat) : Decidable (sample g b) := by unfold sample;infer_instance
theorem check (cg:Cases g b) : sample g b := by
  rcases cg with ⟨rfl|rfl,l,r,q⟩
  · rcases (by omega : b=4 ∨ b=6 ∨ b=8 ∨ b=10) with rfl|rfl|rfl|rfl <;> decide +kernel
  rcases (by omega : b=6 ∨ b=8 ∨ b=10) with rfl|rfl|rfl <;> decide +kernel

#print axioms check

end
end Interval.Eight.Sunset

