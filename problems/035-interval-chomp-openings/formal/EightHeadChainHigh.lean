import EightHeadChainRows
namespace Interval.Eight.Chain
open Cube
noncomputable section
variable {a b d e f g h i j k l m n p r t u w x y z : Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 100000

variable (s:Row a g P m) (lead:First a P t)
include s lead

theorem highSame (l:a-7≤x) (u:x<a+6) :
    west a g (cut a 8 P x)=west a g P ∧ east a g (cut a 8 P x)=east a g P ∧
    stock a (cut a 8 P x)=stock a P ∧ First a (cut a 8 P x) t:=by
  have b:=limits s
  have d:stock a (cut a 8 P x)=stock a P:=Rim.cPop (by omega) (by omega)
  refine ⟨Rim.cPop (by omega) (by omega),Rim.cPop (by omega) (by omega),d,?_⟩
  unfold First at lead
  rcases lead with b|⟨v,w,p,z⟩
  · exact .inl (d.trans b)
  exact .inr ⟨v,w,⟨p,by unfold D;omega⟩,fun y i j q=>z y i j q.1⟩

theorem high_ok (step:Step a g P) :
    (quiet (pair g (west a g P) (east a g P) (stock a P) (t-a))).testBit (m/64) ↔
      ∃ x,a-7≤x ∧ x<a+6 ∧ goodAt a 8 (Regular.mark a g) P x := by
  have lo:=s.lo
  have sm:=s.v.small
  have hit (j) (h:j<13):
      (lift 13 j (pair g (west a g P) (east a g P) (stock a P) (t-a))).testBit (m/64) ↔
      goodAt a 8 (Regular.mark a g) P (a-7+j):=by
    have eq:cell a (j+6)=a-7+j:=by rw [cell,ite_eq_right (by omega)];omega
    have see:=s.v.sees (by omega) eq
    rw [lift_ok h (by omega),Bool.and_eq_true,
      show (m/64).testBit j=m.testBit (j+6) from Nat.testBit_div_two_pow (n:=6) m j,
      goodAt,←see]
    apply and_congr_right;intro p
    obtain ⟨w,e,v,z⟩:=highSame s lead (x:=a-7+j) (by omega) (by omega)
    have q:=s.v.hit s.lo (by omega) p
    rw [eq,child,ite_eq_right (by omega)] at q
    rw [step _ (see.mp p) (by omega) q z,pos,w,e,v,Nat.pow_add]
    rw [show 2^6=64 by decide,show (m-2^j*64)/64=m/64-2^j by omega]
  rw [quiet,some_eq]
  constructor
  · rintro ⟨j,h,b⟩;exact ⟨_,by omega,by omega,(hit j h).mp b⟩
  rintro ⟨x,l,u,w⟩
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le l
  exact ⟨j,by omega,(hit j (by omega)).mpr w⟩
end
end Interval.Eight.Chain
