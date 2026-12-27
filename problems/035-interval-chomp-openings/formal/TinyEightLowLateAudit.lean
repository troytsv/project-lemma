import TinyEightLowLateP3
import TinyEightLowLateP4
namespace Interval.Eight.Sunset
open Cube
noncomputable section
variable {a g y b i j k t m n z x u w p q r l c:Nat} {P Q:Board}
set_option maxRecDepth 130000
set_option maxHeartbeats 2400000

theorem tested (cg:Cases g b) : Audit g b := by
  rcases cg with ⟨rfl|rfl,l,r,q⟩
  · rcases (by omega:b=4 ∨ b=6 ∨ b=8 ∨ b=10) with rfl|rfl|rfl|rfl
    exact audit34
    exact audit36
    exact audit38
    exact audit310
  rcases (by omega:b=6 ∨ b=8 ∨ b=10) with rfl|rfl|rfl
  exact audit46
  exact audit48
  exact audit410

theorem paint (cg:Cases g b) (z:Nat) (f:force g b (z%8192)) :
    (hot g b).testBit (z%8192)=pressure g b (z%8192) := by
  have e:=tested cg ⟨z%8192/1024,by omega⟩ ⟨z%1024,by omega⟩
  simp only [testLow,show 1024*(z%8192/1024)+z%1024=z%8192 by omega,f,Bool.not_true,Bool.false_or,beq_iff_eq] at e
  exact e

def trim (b i m:Nat) : Nat→Nat
  | 0 => m
  | k+1 => trim b i (if hits b i k && m.testBit (13+k) then m-2^(13+k) else m) k

def child (b i z:Nat) := if i<13 then trim b i (z-2^i) 7 else z-2^i
theorem trim_ok (v:m<2^20) (h:k≤7) :
    (copies p b i k).testBit m=p.testBit (trim b i m k) ∧ trim b i m k<2^20 ∧
    ∀ j,(trim b i m k).testBit j ↔ m.testBit j ∧ ¬(13≤j ∧ j<13+k ∧ hits b i (j-13)) := by
  induction k generalizing m with
  | zero =>
    refine ⟨rfl,v,fun j=>?_⟩
    rw [trim,and_iff_left (by omega)]
  | succ k ih =>
    by_cases t:hits b i k=true
    · let u:=if m.testBit (13+k) then m-2^(13+k) else m
      have w:u<2^20:=by unfold u;split;exact Nat.lt_of_le_of_lt (Nat.sub_le ..) v;exact v
      obtain ⟨r,s,f⟩:=ih w (by omega)
      rw [copies,ite_eq_left t,dup_ok (by omega) v,trim,t,Bool.true_and]
      refine ⟨r,s,fun j=>?_⟩
      rw [f,show u.testBit j ↔ m.testBit j ∧ j≠13+k from swap ..]
      by_cases e:j=13+k
      · simp [e,t,show 13+k-13=k by omega]
      have d:j<13+k ↔ j<13+(k+1):=by omega
      simp [e,d]
    obtain ⟨r,s,f⟩:=ih v (by omega)
    rw [copies,ite_eq_right t,trim,Bool.eq_false_iff.mpr t,Bool.false_and,ite_eq_right (by decide:¬false=true)]
    refine ⟨r,s,fun j=>?_⟩
    rw [f]
    by_cases e:j=13+k
    · simp [e,t,show 13+k-13=k by omega]
    rw [show (j<13+k)=(j<13+(k+1)) from propext (by omega)]

theorem child_ok (v:z<2^20) (p:z.testBit i) :
    child b i z<2^20 ∧ ∀ j,(child b i z).testBit j ↔
      z.testBit j ∧ j≠i ∧ ¬(i<13 ∧ 13≤j ∧ j<20 ∧ hits b i (j-13)) := by
  have w:z-2^i<2^20:=Nat.lt_of_le_of_lt (Nat.sub_le ..) v
  unfold child
  split
  · next e =>
      have q:=trim_ok (b:=b) (i:=i) (p:=0) w (Nat.le_refl 7)
      refine ⟨q.2.1,fun j=>?_⟩
      rw [q.2.2,erase p,and_assoc,and_iff_right e]
  next e =>
    refine ⟨w,fun j=>?_⟩
    rw [erase p]
    simp [e]

theorem attacks_ok (v:z<2^20) :
    (attacks g b).testBit z ↔
      ∃ i,i<20 ∧ enabled g b i ∧ z.testBit i ∧ (recorded g b).testBit (child b i z) := by
  rw [attacks,some_eq]
  apply exists_congr
  intro i
  apply and_congr_right
  intro h
  by_cases l:enabled g b i=true
  · rw [ite_eq_left l,lift_ok h v,Bool.and_eq_true,and_iff_right l,child]
    split
    · rw [(trim_ok (Nat.lt_of_le_of_lt (Nat.sub_le z (2^i)) v) (Nat.le_refl 7)).1]
    rfl
  simp [l]

theorem rule (cg:Cases g b) (v:z<2^20) (f:force g b (z%8192)) (r:¬(bad g b).testBit z) :
    (recorded g b).testBit z ↔ ¬pressure g b (z%8192) ∧
    ¬∃ i,i<20 ∧ enabled g b i ∧ z.testBit i ∧ (recorded g b).testBit (child b i z) := by
  have t:=check cg
  unfold sample test at t
  have e:=congrArg (fun m:Nat=>m.testBit z) (beq_iff_eq.mp t)
  rw [Nat.testBit_or,Nat.testBit_or,Bool.eq_false_iff.mpr r,Bool.or_false,Bool.or_false] at e
  rw [e,Tower.inv_ok v,Nat.testBit_or,Bool.or_eq_true,jam_ok (by decide) v,attacks_ok v,
    show 2^(20-7)=8192 by decide,paint cg z f,not_or]
#print axioms rule

end
end Interval.Eight.Sunset

