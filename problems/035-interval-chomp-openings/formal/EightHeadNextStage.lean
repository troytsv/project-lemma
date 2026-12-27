import EightHeadNextPoint
namespace Interval.Eight.Next
open Rim
noncomputable section
variable {a b i j l n u x y z e m r t : Nat} {P Q : Board}
set_option maxHeartbeats 1600000

open Cube

theorem Stage.quiet (lo:31≤a) (s:Stage a P) : ¬ Fedge a P := by
  rintro ⟨e,_⟩
  rw [popfull s.full] at e
  omega

theorem Stage.cut (lo:31≤a) (s:Stage a P) (h:x<a-8 ∨ a-2≤x) :
    Stage a (Interval.cut a 8 P x) :=
  ⟨s.f.cutAt (Nat.zero_le x),fun z p=>s.cap z p.1,fun z l t p=>s.gap z l t p.1,
    fun z l t=>⟨s.full z l t,by unfold D;omega⟩⟩

variable (lo:31≤a) (v:View a (slide a allPts P) m)
include v

theorem bit_iff (j) (l:j<19) : (topBit j).testBit m ↔ P (a+cell a j) := by
  rw [topBit,plane_ok _ _ _ l,Bool.and_eq_true,decide_eq_true_eq,and_iff_right v.small,v.read j l,
    slide,and_iff_right (by trivial:allPts _)]

theorem near_iff (j) (l:j<6) : (topBit j).testBit m ↔ P (a+j) := by rw [bit_iff v j (by omega),cell,ite_eq_left l]

include lo

theorem far_iff (j) (l:j<7) : (farBit j).testBit m ↔ P (a+(a-7)+j) := by
  rw [show farBit j=topBit (6+j) from rfl,bit_iff v _ (by omega),cell,ite_eq_right (by omega),
    show a+(a-13+(6+j))=a+(a-7)+j by omega]

theorem upper_iff (j) (l:j<6) : (upperBit j).testBit m ↔ P (2*a+j) := by
  rw [show upperBit j=topBit (13+j) from rfl,bit_iff v _ (by omega),cell,ite_eq_right (by omega),
    show a+(a-13+(13+j))=2*a+j by omega]

theorem live_iff : live.testBit m ↔ ∃ z,a+(a-7)≤z ∧ z<2*a ∧ P z := by
  rw [live,some_eq]
  constructor
  · rintro ⟨j,t,p⟩;exact ⟨a+(a-7)+j,by omega,by omega,(far_iff lo v _ t).mp p⟩
  rintro ⟨z,i,t,p⟩
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le i
  exact ⟨j,by omega,(far_iff lo v _ (by omega)).mpr p⟩

theorem valid (s:Stage a P) : ¬invalid.testBit m := by
  rw [invalid,some_eq]
  rintro ⟨i,b,p⟩
  rw [Nat.testBit_and,Bool.and_eq_true,upper_iff lo v i b,some_eq] at p
  obtain ⟨q,j,l,h⟩:=p
  rw [neg v.small,near_iff v j (by omega)] at h
  exact h (s.f.2.2 _ q _ (.inr (by omega)) (by unfold D;omega))

omit lo in
theorem near_odd (e:Nat) :
    ((Cube.flip topBit 6 ^^^ flag (e%2==1))).testBit m ↔ (pop P a (a+6)+e)%2=1 := by
  have k:=flip_eq (n:=6) (near_iff v)
  have g:=flag_read v.small (e%2==1)
  rw [Nat.testBit_xor]
  cases b:(Cube.flip topBit 6).testBit m <;> cases d:(flag (e%2==1)).testBit m <;>
    simp [b,d] at k g ⊢ <;> omega

theorem terminal_iff :
    (terminal (east a P) (pop P 0 a)).testBit m ↔ pop P 0 a%2=1 ∧
    (pop P a (a+6)%2=0 ∨ (pop P a (a+6)+east a P+bit P (a+(a-7)))%2=0) := by
  rw [terminal,Nat.testBit_and,Bool.and_eq_true,flag_read v.small,beq_iff_eq,
    Nat.testBit_or,Bool.or_eq_true,neg v.small,neg v.small,flip_eq (n:=6) (near_iff v),Nat.testBit_xor]
  have n:=near_odd v (east a P)
  have p:=far_iff lo v 0 (by omega);rw [Nat.add_zero] at p
  rcases digit P (a+(a-7)) with ⟨r,t⟩|⟨r,t⟩
  · rw [r,p.mpr t];cases d:(Cube.flip topBit 6 ^^^ flag (east a P%2==1)).testBit m <;>
      simp [d] at n ⊢ <;> omega
  rw [r,Bool.eq_false_iff.mpr (mt p.mp t)];simp only [Bool.xor_false,n];omega

#print axioms terminal_iff
end
end Interval.Eight.Next
