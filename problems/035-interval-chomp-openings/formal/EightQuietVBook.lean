import EightQuietVScan3A
import EightQuietVScan3B
import EightQuietVScan3C
import EightQuietVScan3D
import EightQuietVScan4A
import EightQuietVScan4B
import EightQuietVScan4C
import EightQuietVScan4D
namespace Interval.Eight.Little
open Cube
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 2200000
variable {a g w t j d y i n v u h s x e r b : Nat} {P Q:Board}

theorem checked (hg:g=3∨g=4) (p:0<v) (h:v<32) : spanCheck g v := by
  have hv:v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=6 ∨ v=7 ∨ v=8 ∨ v=9 ∨ v=10 ∨ v=11 ∨ v=12 ∨ v=13 ∨ v=14 ∨ v=15 ∨ v=16 ∨ v=17 ∨ v=18 ∨ v=19 ∨ v=20 ∨ v=21 ∨ v=22 ∨ v=23 ∨ v=24 ∨ v=25 ∨ v=26 ∨ v=27 ∨ v=28 ∨ v=29 ∨ v=30 ∨ v=31:=by omega
  rcases hg with rfl|rfl <;> rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sample1
  · exact scan3_2
  · exact scan3_3
  · exact scan3_4
  · exact scan3_5
  · exact scan3_6
  · exact scan3_7
  · exact scan3_8
  · exact scan3_9
  · exact scan3_10
  · exact scan3_11
  · exact scan3_12
  · exact scan3_13
  · exact scan3_14
  · exact scan3_15
  · exact scan3_16
  · exact scan3_17
  · exact scan3_18
  · exact scan3_19
  · exact scan3_20
  · exact scan3_21
  · exact scan3_22
  · exact scan3_23
  · exact scan3_24
  · exact scan3_25
  · exact scan3_26
  · exact scan3_27
  · exact scan3_28
  · exact scan3_29
  · exact scan3_30
  · exact scan3_31
  · exact scan4_1
  · exact scan4_2
  · exact scan4_3
  · exact scan4_4
  · exact scan4_5
  · exact scan4_6
  · exact scan4_7
  · exact scan4_8
  · exact scan4_9
  · exact scan4_10
  · exact scan4_11
  · exact scan4_12
  · exact scan4_13
  · exact scan4_14
  · exact scan4_15
  · exact scan4_16
  · exact scan4_17
  · exact scan4_18
  · exact scan4_19
  · exact scan4_20
  · exact scan4_21
  · exact scan4_22
  · exact scan4_23
  · exact scan4_24
  · exact scan4_25
  · exact scan4_26
  · exact scan4_27
  · exact scan4_28
  · exact scan4_29
  · exact scan4_30
  · exact scan4_31

def same (d e:Nat):Prop := d=e ∨ (3≤d ∧ 3≤e ∧ d%2=e%2)

theorem codeCopy (g v u d e:Nat) (s:d=e ∨ (2≤d ∧ 2≤e ∧ d%2=e%2)) :
    code g v u d = code g v u e := by
  have t:label u (span u v+d) = label u (span u v+e) := by
    rcases s with rfl|s
    · rfl
    unfold label;repeat' first |omega|split
  have b:page d=page e:=by unfold page;split <;>split <;>omega
  rw [code,code,b,t]

theorem lessCopy (g v u:Nat) (s:same d e) :
    less g v u d=less g v u e := by
  have c:∀ p w,trim g v p d w=trim g v p e w:=by
    intro p w;apply codeCopy;unfold same at s;omega
  simp only [less,c]

theorem actCopy (g v u p:Nat) (s:same d e) : acts g v u d p=acts g v u e p := by
  have r:=lessCopy g v u s
  unfold same at s
  have a:label u (span u v+d)=label u (span u v+e):=by
    rcases s with rfl|s
    · rfl
    unfold label;repeat' first|omega|split
  have h : (d>0)=(e>0) := propext (by omega)
  simp only [acts,h,a,r,codeCopy g v u d e (by omega),codeCopy g v u (d-1) (e-1) (by omega)]

theorem formula (z:check g v u) (h:n<128) (e:Nat) :
    read g v u e n ↔ ¬ (acts g v u e (fixed g v u)).testBit n := by
  obtain ⟨d,q,s⟩:∃d,d<5 ∧ same d e:=by
    unfold same; by_cases l:e<5
    · exact ⟨_,l,.inl rfl⟩
    exact ⟨if e%2=1 then 3 else 4,by split <;>omega,by split <;>omega⟩
  unfold read
  rw [←actCopy g v u (fixed g v u) s,
    ←codeCopy g v u d e (by unfold same at s;omega)]
  unfold check at z
  dsimp only at z
  have c:=Jet.get z q
  split at c
  · rename_i p
    rw [beq_iff_eq] at c
    rw [c,acts,p]
    split <;>simp only [Nat.testBit_or,sky_ok (n:=7) h,Nat.zero_testBit] <;> simp
  rw [beq_iff_eq] at c
  rw [c,Nat.testBit_xor,sky_ok (n:=7) h]
  cases (acts g v u d (fixed g v u)).testBit n <;>decide

end
end Interval.Eight.Little
