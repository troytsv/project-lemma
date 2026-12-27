import EightHeadFrostBoard
import EightHeadFrostZip
namespace Interval.Eight.Frost
open Cube Rim
noncomputable section
variable {a b d e g h i j l m n p r t u w x y z : Nat} {P Q : Board}
set_option maxHeartbeats 2100000
set_option maxRecDepth 80000


theorem pack_le : ∀ z:Fin 2048,pack 2 z.val <2^19 ∧ pack 4 z.val <2^19 := by decide +kernel

variable (lo:31≤a) (hy:y=2∨y=4) (f:Fibre a y P m w)
include lo hy f

theorem viewPack : View a P (pack y (m%2^11)) := by
  have b:=pack_le ⟨m%2^11,Nat.mod_lt _ (by decide)⟩
  refine ⟨hy.elim (fun e=>e.symm ▸ b.1) (fun e=>e.symm ▸ b.2),?_⟩
  intro i h
  have s (j) (t:j<11): (m%2^11).testBit j ↔ P (slot a y j):=by
    rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,and_iff_right t,f.read _ (by omega)]
  generalize eq:m%2^11=z at s ⊢
  unfold pack
  simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_two_pow_sub_one]
  by_cases l:i<y
  · rw [s i (by omega),slot,ite_eq_left (by omega),ite_eq_left l,cell,ite_eq_left (by omega)]
    simp only [l,true_and,show ¬i≥y+1 by omega,show ¬i≥6 by omega,show ¬i≥7+y by omega,false_and,or_false]
  by_cases t:i≤y
  · have :=f.hole
    rw [show i=y by omega,cell,ite_eq_left (by omega)]
    simp [this,show ¬y+1≤y by omega,show ¬y≥6 by omega,show ¬y≥7+y by omega]
  by_cases t:i<6
  · rw [s (y+(i-(y+1))) (by omega),slot,ite_eq_left (by omega),ite_eq_right (by omega),
      show y+(i-(y+1))+1=i by omega,cell,ite_eq_left t]
    simp [show i-(y+1)<5-y by omega,show ¬i≥7+y by omega,show ¬i≥6 by omega,l,show i≥y+1 by omega]
  rw [cell,ite_eq_right t]
  by_cases t:i<7+y
  · have p:=f.core (a-13+i) (by omega) (by omega)
    simp [p,show i≥6 by omega,show i-6<y+1 by omega]
  by_cases u:i<13+y
  · rw [s (5+(i-(7+y))) (by omega),slot,ite_eq_right (by omega),ite_eq_left (by omega),
      show a-11+y+(5+(i-(7+y)))=a-13+i by omega]
    simp [l,show ¬i-(y+1)<5-y by omega,show ¬i-6<y+1 by omega,show i≥7+y by omega]
  have no:¬ P (a-13+i):=fun p=>by have:=f.cap _ p;omega
  have b:¬z.testBit (5+(i-(7+y))) := by
    rw [←eq,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq];omega
  simp [l,no,b,show ¬i-(y+1)<5-y by omega,show ¬i-6<y+1 by omega]

end
end Interval.Eight.Frost
