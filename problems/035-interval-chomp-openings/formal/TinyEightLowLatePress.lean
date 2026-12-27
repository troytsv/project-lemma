import TinyEightLowLateRule
import EightHeadFrostSpec
import EightQuietRearSpec
namespace Interval.Eight.Sunset
open Cube
noncomputable section
variable {a g y b i j k t m n z x u w p q r l c:Nat} {P Q:Board}
set_option maxRecDepth 130000
set_option maxHeartbeats 2400000

def warm (g b j m : Nat) : Bool :=
  if b=4 ∧ j=1 then
    decide (m/32%2=0 ∧ ((m/4%8=1 ∧ m.testBit 12) ∨ (m/4%8=3 ∧ ¬m.testBit 12)))
  else
    let v:=m/32%2^j
    let w:=Little.width v
    let n:=(if b=6 then 1 else 3)+4*(m%32)
    let u:=2^w-1-2^j
    (Little.code g v u (24-w-(if 8≤b then 1 else 0))).testBit n

def finalT (g b m:Nat) : Bool :=
  if b<8 then
    let u:=1+4*(m%16)
    decide (g=4 ∧ (u=9 ∨ u=17 ∨ u=29) ∧ m.testBit 12)
  else
    (Tower.table g 6).testBit (8127+8192*(3+4*(m%16)))

def firstT (g z j:Nat) : Bool :=
  if j<6 then (Frost.mask g j).testBit (z/2^(j-2)%128)
  else (rearMask j).testBit (z/16%256)
def rush (g b m:Nat) : Bool :=
  decide (g=4 ∧ b=6 ∧ ¬m.testBit 12 ∧ m.testBit 0)
def pressure (g b m:Nat) : Bool :=
  Rock.V.has (firstT g m) 14 ||
    (rush g b m || (finalT g b m || (warm g b 1 m || (warm g b 3 m || warm g b 5 m))))

def testLow (g b m:Nat) : Bool :=
  !force g b m || ((hot g b).testBit m == pressure g b m)
def Tests (g b i:Nat) := ∀ m:Fin 1024, testLow g b (1024*i+m.val)=true
instance (g b i:Nat) : Decidable (Tests g b i) := by unfold Tests;infer_instance
def Audit (g b:Nat) := ∀ i:Fin 8, Tests g b i.val
theorem test46_0 : Tests 4 6 0 := by decide +kernel
theorem test46_1 : Tests 4 6 1 := by decide +kernel
theorem test46_2 : Tests 4 6 2 := by decide +kernel
theorem test46_3 : Tests 4 6 3 := by decide +kernel
theorem test46_4 : Tests 4 6 4 := by decide +kernel
theorem test46_5 : Tests 4 6 5 := by decide +kernel
theorem test46_6 : Tests 4 6 6 := by decide +kernel
theorem test46_7 : Tests 4 6 7 := by decide +kernel
theorem audit46 : Audit 4 6 := by
  rintro ⟨i,l⟩
  rcases (by omega : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exact test46_0
  exact test46_1
  exact test46_2
  exact test46_3
  exact test46_4
  exact test46_5
  exact test46_6
  exact test46_7

end
end Interval.Eight.Sunset

