import EightHeadPortTable
namespace Interval.Eight.Port
open Cube
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
variable {a i j k m n p q r t x y z u v : Nat} {P Q:Board}


def cell (a i:Nat) := if i<9 then i else a-10+i
structure Index (a:Nat) (P:Board) (m:Nat) : Prop where
  small:m<2^19
  read:∀ i,i<19 → (m.testBit i ↔ P (cell a i))

set_option exponentiation.threshold 550
theorem section_ok (p r:Nat) (b:i<512) :
    (sectionAt p r).testBit i = p.testBit (i+512*r) := by
  rw [sectionAt,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.add_comm i,
    show decide (i<512)=true by simp [b],Bool.true_and]

theorem gate_read (b:u<512) (d:v<1024) :
    gate.testBit (u+512*v)=fire u v := by
  have tmp:=Jet.get check d
  have c:=beq_iff_eq.mp tmp
  rw [←section_ok _ _ b,c,mix,Nat.testBit_or,Nat.testBit_or,
    jam_ok (by decide) b,jam_ok (by decide) b,section_ok _ _ b,fire]
  have a : ∀ h:Fin 512,∀ k:Fin 4,
      ((0x4>>>(2*k.val))%4:Nat).testBit (h.val%2^(9-8))=(0x4:Nat).testBit (h.val%2+2*k.val) := by
    decide +kernel
  have t : ∀ h:Fin 8,∀ k:Fin 16,
      ((0x2900>>>(8*k.val))%256:Nat).testBit h.val=(0x2900:Nat).testBit (h.val+8*k.val) := by
    decide +kernel
  rw [a ⟨u,b⟩ ⟨v%4,by omega⟩,t ⟨u%8,by omega⟩ ⟨v%16,by omega⟩]

theorem Index.triggered (lo:31≤a) (s:Index a P m) :
    trigger a P ↔ gate.testBit m := by
  have M:=s.small
  have l:Jet.digits P 0 9=m%2^9:=by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases b:i<9
    · rw [Nat.testBit_mod_two_pow,show decide (i<9)=true by simp [b],Bool.true_and]
      apply Bool.eq_iff_iff.mpr
      rw [Jet.digBit _ _ b,s.read _ (by omega),cell,ite_eq_left b,Nat.zero_add]
    have k:=Jet.width P 0 9
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le k (Nat.pow_le_pow_right (by decide) (by omega:i≥9))),
      Nat.testBit_mod_two_pow,show decide (i<9)=false by simp [b],Bool.false_and]
  have r:Jet.digits P (a-1) 10=m>>>9:=by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_shiftRight]
    by_cases b:i<10
    · apply Bool.eq_iff_iff.mpr
      rw [Jet.digBit _ _ b,s.read _ (by omega),cell,ite_eq_right (by omega),
        show a-1+i=a-10+(9+i) by omega]
    have h:=Jet.width P (a-1) 10
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (by omega:i≥10))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le M (Nat.pow_le_pow_right (by decide) (by omega:9+i≥19)))]
  rw [trigger,←gate_read (Jet.width _ _ _) (Jet.width _ _ _),l,r,Nat.shiftRight_eq_div_pow,
    show 2^9=512 by rfl,Nat.mod_add_div]
#print axioms Index.triggered
end
end Interval.Eight.Port

